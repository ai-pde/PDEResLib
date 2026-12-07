import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.InviscidCompactness
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.EnergyPivot
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.RealJet
import PDEResearchLib.Toolkit.MeasureTheory.L2NormSqIntegral

/-! # Retaining the energy and both dissipations in the weak limit -/

open MeasureTheory Set PDEResLib WeakConv
open scoped NNReal ENNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The real weighted jet space `WeightedJet.realSubmodule s m k`. -/
local notation "Y[" s "," m "," k "]" => WeightedJet.realSubmodule s m k

set_option synthInstance.maxHeartbeats 150000 in
/-- The normed additive group structure on `[s, m₀, k]`. -/
local instance instInviscidEnergyNorm (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : NormedAddCommGroup Y[s, m₀, k] :=
  (WeightedJet.realSubmodule s m₀ k).normedAddCommGroup

set_option synthInstance.maxHeartbeats 150000 in
/-- The inner product space structure over `ℝ` on `[s, m₀, k]`. -/
local instance instInviscidEnergyInner (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    InnerProductSpace ℝ Y[s, m₀, k] :=
  WeightedJet.realSubmoduleInnerProductSpace s m₀ k

set_option synthInstance.maxHeartbeats 150000 in
/-- `[s, m₀, k]` is complete. -/
local instance instInviscidEnergyComplete (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : CompleteSpace Y[s, m₀, k] :=
  WeightedJet.realSubmoduleCompleteSpace s m₀ k

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The energy map (6.3) following inclusion from the dissipative space. -/
def realPhaseEnergy {s t k l : ℝ} (m₀ : ℝ≥0) (hst : s ≤ t) (hkl : k ≤ l) :
    Y[t, m₀, l] →L[ℝ] weightedEnergyRange s m₀ k := by
  let A := (weightedEnergyGelfand m₀ hst hkl).ι
  exact
    { toFun := fun u => A u.val
      map_add' := fun u v => A.map_add u.val v.val
      map_smul' := fun c u => A.map_smul c u.val
      cont := A.continuous.comp continuous_subtype_val }

set_option synthInstance.maxHeartbeats 150000 in
/-- If `s ≤ t` and `k ≤ l`, then the squared norm of `realPhaseEnergy m₀ hst hkl u` equals
`(WeightedJet.inclusion hst hkl u.val).energy`. -/
theorem norm_sq_realPhaseEnergy {s t k l : ℝ} (m₀ : ℝ≥0) (hst : s ≤ t) (hkl : k ≤ l)
    (u : Y[t, m₀, l]) :
    ‖realPhaseEnergy m₀ hst hkl u‖ ^ 2 = (WeightedJet.inclusion hst hkl u.val).energy :=
  norm_sq_weightedEnergyGelfand_ι m₀ hst hkl u.val

/-- If `∀ v, ‖A v‖ ^ 2 = B v`, then `fun t => B (u t)` is integrable with respect to `ν` and the
squared norm of `A.compLpL 2 ν u` is the integral `∫ t, B (u t) ∂ν`. -/
private theorem integrable_and_integral_of_norm_sq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) {ν : Measure ℝ} (u : Lp E 2 ν) (B : E → ℝ)
    (h : ∀ v, ‖A v‖ ^ 2 = B v) :
    Integrable (fun t => B (u t)) ν ∧ ‖A.compLpL 2 ν u‖ ^ 2 = ∫ t, B (u t) ∂ν := by
  let v := A.compLpL 2 ν u
  have hv : (fun t => ‖v t‖ ^ 2) =ᵐ[ν] fun t => B (u t) :=
    (A.coeFn_compLpL u).mono fun t ht => (congrArg (fun x => ‖x‖ ^ 2) ht).trans (h _)
  have hi : Integrable (fun t => ‖v t‖ ^ 2) ν := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      (Lp.memLp v).integrable_norm_rpow (by norm_num) (by norm_num)
  exact ⟨hi.congr hv, (L2NormSq.norm_sq_eq_integral v).trans (integral_congr_ae hv)⟩

set_option synthInstance.maxHeartbeats 150000 in
/-- `WeightedJet.inclusion (m₀ := m₀) (le_refl s) (le_refl k) v` equals `v`. -/
private theorem inclusion_refl_apply {s k : ℝ} {m₀ : ℝ≥0} (v : WeightedJet s m₀ k) :
    WeightedJet.inclusion (m₀ := m₀) (le_refl s) (le_refl k) v = v := by
  apply WeightedJet.component_none_injective s m₀ k
  apply Lp.ext
  exact (v.toDistribution_component_inclusion le_rfl le_rfl none).mono fun x hx =>
    WeightedBesselPotentialSpace.toDistribution_injective hx

/-- Assume `∀ v, ‖A v‖ ^ 2 = r v`, `∀ v, ‖B v‖ ^ 2 = s v`, `0 ≤ a`, `0 ≤ b`, `∀ n, (∫ t, a * r (u
n t) + b * s (u n t) ∂ν) ≤ R`, and `WeakTendsto u U`. Then `(∫ t, a * r (U t) + b * s (U t) ∂ν)`
is bounded above by `R`. -/
private theorem weakTendsto_integral_two_energy_le
    {H E F : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ν : Measure ℝ} {u : ℕ → Lp H 2 ν} {U : Lp H 2 ν} (hU : WeakTendsto u U)
    (A : H →L[ℝ] E) (B : H →L[ℝ] F) (r s : H → ℝ)
    (hA : ∀ v, ‖A v‖ ^ 2 = r v) (hB : ∀ v, ‖B v‖ ^ 2 = s v)
    {a b R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ n, (∫ t, a * r (u n t) + b * s (u n t) ∂ν) ≤ R) :
    (∫ t, a * r (U t) + b * s (U t) ∂ν) ≤ R := by
  have hEq (v : Lp H 2 ν) :
      a * ‖A.compLpL 2 ν v‖ ^ 2 + b * ‖B.compLpL 2 ν v‖ ^ 2 =
        ∫ t, a * r (v t) + b * s (v t) ∂ν := by
    obtain ⟨hiA, hAi⟩ := integrable_and_integral_of_norm_sq A v r hA
    obtain ⟨hiB, hBi⟩ := integrable_and_integral_of_norm_sq B v s hB
    rw [integral_add (hiA.const_mul a) (hiB.const_mul b),
      integral_const_mul, integral_const_mul, hAi, hBi]
  rw [← hEq]
  exact weakTendsto_two_norm_sq_le hU (A.compLpL 2 ν) (B.compLpL 2 ν)
    ha hb (fun n => (hEq (u n)).trans_le (h n))

set_option maxHeartbeats 550000 in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
/-- The weighted-L² and fractional dissipation terms of (7.14) retain
their joint bound in the weak limit. -/
theorem inviscid_two_dissipations_le {s k a b R : ℝ} {m₀ : ℝ≥0} (hs : 0 ≤ s)
    {ν : Measure ℝ} {u : ℕ → Lp Y[s, m₀, k] 2 ν} {U : Lp Y[s, m₀, k] 2 ν}
    (hU : WeakTendsto u U) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let I := WeightedJet.inclusion (m₀ := m₀) (k := k) hs le_rfl
    (∀ j, (∫ t, a * (I (u j t).val).energy + b * (u j t).val.energy ∂ν) ≤ R) →
    (∫ t, a * (I (U t).val).energy + b * (U t).val.energy ∂ν) ≤ R := by
  intro I h
  let A : Y[s, m₀, k] →L[ℝ] weightedEnergyRange 0 m₀ k := realPhaseEnergy m₀ hs le_rfl
  let B : Y[s, m₀, k] →L[ℝ] weightedEnergyRange s m₀ k := realPhaseEnergy m₀ le_rfl le_rfl
  let r (v : Y[s, m₀, k]) := (I v.val).energy
  let q (v : Y[s, m₀, k]) := v.val.energy
  have hA (v : Y[s, m₀, k]) : ‖A v‖ ^ 2 = r v :=
    norm_sq_realPhaseEnergy m₀ hs (le_refl k) v
  have hB (v : Y[s, m₀, k]) : ‖B v‖ ^ 2 = q v :=
    (norm_sq_realPhaseEnergy m₀ (le_refl s) (le_refl k) v).trans
      (congrArg (fun F : WeightedJet s m₀ k => F.energy) (inclusion_refl_apply v.val))
  exact weakTendsto_integral_two_energy_le hU A B r q hA hB ha hb h

end KineticTheory.Boltzmann.AMSY
