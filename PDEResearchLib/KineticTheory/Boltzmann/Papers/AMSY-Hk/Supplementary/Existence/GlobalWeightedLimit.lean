import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.InviscidUniformBounds
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedCutoffDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.CollisionProfiles
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.VelocityDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointCollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointTestModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spaces.RealStructure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.FormOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.SpatialCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.SpatialCollisionJetExtension

/-! # Preserving the time weight in the weak limits of (E1) -/

open MeasureTheory Set PDEResLib WeakConv
open scoped NNReal ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The square root of the energy weight on a finite time interval is bounded. -/
theorem memLp_splitting_time_weight {T lam : ℝ} (hlam : 0 ≤ lam) :
    MemLp (fun t : ℝ => Real.exp (lam * t)) ⊤ (volume.restrict (Ioo 0 T)) := by
  refine memLp_top_of_bound (Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).aestronglyMeasurable (Real.exp (lam * T)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo 0 T))]
    with t ht
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hlam)

/-- Multiplication by the time weight preserves weak convergence in the
square-integrable trial space, for either approximation in (E1). -/
theorem weakTendsto_time_weight {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ν : Measure ℝ} {w : ℝ → ℝ} (hw : MemLp w ⊤ ν)
    {u : ℕ → Lp H 2 ν} {U : Lp H 2 ν} (hU : WeakTendsto u U) :
    ∃ (v : ℕ → Lp H 2 ν) (V : Lp H 2 ν), WeakTendsto v V ∧
      (∀ n, (v n : ℝ → H) =ᵐ[ν] fun t => w t • u n t) ∧
      (V : ℝ → H) =ᵐ[ν] fun t => w t • U t := by
  let B : ℝ →L[ℝ] H →L[ℝ] H := ContinuousLinearMap.lsmul ℝ ℝ
  let M := B.holderL ν ⊤ 2 2 (hw.toLp w)
  have hM (f : Lp H 2 ν) : (M f : ℝ → H) =ᵐ[ν] fun t => w t • f t := by
    filter_upwards [B.coeFn_holder (r := 2) (hw.toLp w) f, hw.coeFn_toLp] with t ht hwt
    change M f t = B (hw.toLp w t) (f t) at ht
    rw [ht, hwt]
    rfl
  exact ⟨fun n => M (u n), M U, hU.map M, fun n => hM (u n), hM U⟩

/-- The real weighted jet space `WeightedJet.realSubmodule s m k`. -/
local notation "Y[" s "," m "," k "]" => WeightedJet.realSubmodule s m k

set_option synthInstance.maxHeartbeats 150000 in
/-- The normed additive group structure on `[s, m₀, k]`. -/
local instance instWeightedLimitNorm (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    NormedAddCommGroup Y[s, m₀, k] := (WeightedJet.realSubmodule s m₀ k).normedAddCommGroup

set_option synthInstance.maxHeartbeats 650000 in
set_option maxHeartbeats 1700000 in
/-- `(q • u).energy` equals `‖q‖ ^ 2 * u.energy`. -/
private theorem phase_energy_smul {s k : ℝ} {m₀ : ℝ≥0} (q : ℂ)
    (u : WeightedJet s m₀ k) : (q • u).energy = ‖q‖ ^ 2 * u.energy := by
  simp only [WeightedJet.energy, map_smul, norm_smul, mul_pow, mul_add, Finset.mul_sum]

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 650000 in
/-- If `s ≤ t` and `k ≤ l`, then `(WeightedJet.inclusion hst hkl ((q : ℂ) • v)).energy` equals `q
^ 2 * (WeightedJet.inclusion hst hkl v).energy`. -/
private theorem time_weighted_energy_profile {s t : ℝ} {m₀ : ℝ≥0} {k l : ℝ}
    (hst : s ≤ t) (hkl : k ≤ l) (q : ℝ) (v : WeightedJet t m₀ l) :
    (WeightedJet.inclusion hst hkl ((q : ℂ) • v)).energy =
      q ^ 2 * (WeightedJet.inclusion hst hkl v).energy := by
  rw [map_smul, phase_energy_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

set_option maxHeartbeats 450000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Real scalar multiplication scales the combined weighted dissipation by the square of the
scalar. -/
private theorem weighted_dissipation_at {s k a b q : ℝ} {m₀ : ℝ≥0} (hs : 0 ≤ s)
    (u : WeightedJet s m₀ k) :
    let I := WeightedJet.inclusion (m₀ := m₀) (k := k) hs le_rfl
    a * (I ((q : ℂ) • u)).energy + b * (((q : ℂ) • u : WeightedJet s m₀ k).energy) =
      q ^ 2 * (a * (I u).energy + b * u.energy) := by
  intro I
  have hI : (I ((q : ℂ) • u)).energy = q ^ 2 * (I u).energy :=
    time_weighted_energy_profile hs le_rfl q u
  rw [hI, phase_energy_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two dissipations in (E1) keep their original joint bound in the weak
limit after multiplication by the square root of the time weight. -/
theorem inviscid_weighted_dissipations_le {s k a b R : ℝ} {m₀ : ℝ≥0} (hs : 0 ≤ s)
    {ν : Measure ℝ} {w : ℝ → ℝ} (hw : MemLp w ⊤ ν)
    {u : ℕ → Lp Y[s, m₀, k] 2 ν} {U : Lp Y[s, m₀, k] 2 ν}
    (hU : WeakTendsto u U) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let I := WeightedJet.inclusion (m₀ := m₀) (k := k) hs le_rfl
    (∀ j, (∫ t, w t ^ 2 * (a * (I (u j t).val).energy + b * (u j t).val.energy) ∂ν) ≤ R) →
    (∫ t, w t ^ 2 * (a * (I (U t).val).energy + b * (U t).val.energy) ∂ν) ≤ R := by
  intro I h
  obtain ⟨v, V, hV, hv, hVeq⟩ := weakTendsto_time_weight hw hU
  have heq {f z : Lp Y[s, m₀, k] 2 ν}
      (hf : (z : ℝ → Y[s, m₀, k]) =ᵐ[ν] fun t => w t • f t) :
      (∫ t, a * (I (z t).val).energy + b * (z t).val.energy ∂ν) =
        ∫ t, w t ^ 2 * (a * (I (f t).val).energy + b * (f t).val.energy) ∂ν := by
    apply integral_congr_ae
    filter_upwards [hf] with t ht
    have ht' : z t = w t • f t := ht
    exact (congrArg (fun u : Y[s, m₀, k] => a * (I u.val).energy + b * u.val.energy) ht').trans
      (weighted_dissipation_at (a := a) (b := b) (q := w t) hs (f t).val)
  have hL := inviscid_two_dissipations_le hs hV ha hb fun j => (heq (hv j)).trans_le (h j)
  exact (heq hVeq).symm.trans_le hL

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The weighted energy bound in (E1) is preserved almost everywhere in
time under the same weak convergence as the dissipation. -/
theorem ae_weighted_energy_le_of_weakTendsto {s k l R : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hkl : k ≤ l) {ν : Measure ℝ} {w : ℝ → ℝ} (hw : MemLp w ⊤ ν)
    {u : ℕ → Lp Y[s, m₀, l] 2 ν} {U : Lp Y[s, m₀, l] 2 ν}
    (hU : WeakTendsto u U) (hR : 0 ≤ R) :
    let I := WeightedJet.inclusion (m₀ := m₀) hs hkl
    (∀ n, ∀ᵐ t ∂ν, w t ^ 2 * (I (u n t).val).energy / 2 ≤ R) →
    ∀ᵐ t ∂ν, w t ^ 2 * (I (U t).val).energy / 2 ≤ R := by
  intro I h
  obtain ⟨v, V, hV, hv, hVeq⟩ := weakTendsto_time_weight hw hU
  have heq {f z : Lp Y[s, m₀, l] 2 ν}
      (hf : (z : ℝ → Y[s, m₀, l]) =ᵐ[ν] fun t => w t • f t) :
      (fun t => (I (z t).val).energy) =ᵐ[ν] fun t => w t ^ 2 * (I (f t).val).energy := by
    filter_upwards [hf] with t ht
    have ht' : z t = w t • f t := ht
    exact (congrArg (fun u : Y[s, m₀, l] => (I u.val).energy) ht').trans
      (time_weighted_energy_profile hs hkl (w t) (f t).val)
  have hv' (j : ℕ) : ∀ᵐ t ∂ν, (I (v j t).val).energy / 2 ≤ R := by
    filter_upwards [h j, heq (hv j)] with t ht hval
    rwa [hval]
  have hm := ae_energy_le_of_weakTendsto hs hkl hV hR hv'
  filter_upwards [hm, heq hVeq] with t ht hval
  rwa [hval] at ht

end KineticTheory.Boltzmann.AMSY
