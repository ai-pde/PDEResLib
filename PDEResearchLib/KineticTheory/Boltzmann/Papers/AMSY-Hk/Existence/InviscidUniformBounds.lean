import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointResidualSum
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.InviscidExistence
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.InviscidEnergy

/-! # Uniform energy in the projected limit of Lemma 7.1 -/

open MeasureTheory Filter Set PDEResLib
open scoped NNReal ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff WeakConv

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)
/-- The real weighted jet space `WeightedJet.realSubmodule s m k`. -/
local notation "Y[" s "," m "," k "]" => WeightedJet.realSubmodule s m k

set_option synthInstance.maxHeartbeats 150000 in
/-- The normed additive group structure on `[s, m₀, k]`. -/
local instance instUniformRealNorm (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    NormedAddCommGroup Y[s, m₀, k] := (WeightedJet.realSubmodule s m₀ k).normedAddCommGroup

set_option synthInstance.maxHeartbeats 150000 in
/-- The inner product space structure over `ℝ` on `[s, m₀, k]`. -/
local instance instUniformRealInner (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    InnerProductSpace ℝ Y[s, m₀, k] := WeightedJet.realSubmoduleInnerProductSpace s m₀ k

/-- Assume `0 ≤ R`, `∀ n, ∀ᵐ t ∂ν, ‖A (u n t)‖ ^ 2 / 2 ≤ R`, and `WeakTendsto u U`. Then for
almost every `t` with respect to `ν`, `‖A (U t)‖ ^ 2 / 2` is bounded above by `R`. -/
private theorem ae_sq_norm_le_of_mapped_weakTendsto {H E : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    {ν : Measure ℝ} {u : ℕ → Lp H 2 ν} {U : Lp H 2 ν} (hU : WeakTendsto u U)
    (A : H →L[ℝ] E) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ n, ∀ᵐ t ∂ν, ‖A (u n t)‖ ^ 2 / 2 ≤ R) :
    ∀ᵐ t ∂ν, ‖A (U t)‖ ^ 2 / 2 ≤ R := by
  let A₂ := A.compLpL 2 ν
  let r := Real.sqrt (2 * R)
  have hr : r ^ 2 = 2 * R := Real.sq_sqrt (by positivity)
  have hN (n : ℕ) : ∀ᵐ t ∂ν, ‖A₂ (u n) t‖ ≤ r := by
    filter_upwards [h n, A.coeFn_compLpL (u n)] with t ht hAt
    change A₂ (u n) t = A (u n t) at hAt
    rw [hAt]
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [hr]
    linarith
  have hM := ae_norm_le_of_weakTendsto (hU.map A₂) hN
  filter_upwards [hM, A.coeFn_compLpL U] with t ht hAt
  change A₂ U t = A (U t) at hAt
  rw [hAt] at ht
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
  rw [hr] at hsq
  linarith

set_option maxHeartbeats 430000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The order-zero energy bound of each approximate solution passes
to the inviscid representative with its original constant. -/
theorem ae_energy_le_of_weakTendsto {s k l R : ℝ} {m₀ : ℝ≥0} (hs : 0 ≤ s) (hkl : k ≤ l)
    {ν : Measure ℝ} {u : ℕ → Lp Y[s, m₀, l] 2 ν} {U : Lp Y[s, m₀, l] 2 ν}
    (hU : WeakTendsto u U) (hR : 0 ≤ R) :
    let I := WeightedJet.inclusion (m₀ := m₀) hs hkl
    (∀ n, ∀ᵐ t ∂ν, (I (u n t).val).energy / 2 ≤ R) →
    (∀ᵐ t ∂ν, (I (U t).val).energy / 2 ≤ R) := by
  intro I h
  let A : Y[s, m₀, l] →L[ℝ] weightedEnergyRange 0 m₀ k := realPhaseEnergy m₀ hs hkl
  have hA (v : Y[s, m₀, l]) : ‖A v‖ ^ 2 = (I v.val).energy := norm_sq_realPhaseEnergy m₀ hs hkl v
  have h' (n : ℕ) : ∀ᵐ t ∂ν, ‖A (u n t)‖ ^ 2 / 2 ≤ R :=
    (h n).mono fun t ht => by rwa [hA]
  exact (ae_sq_norm_le_of_mapped_weakTendsto hU A hR h').mono fun t ht => by
    rwa [hA] at ht

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A bound on the sum of two nonnegative dissipations controls the integrated squared norm
through the coefficient of the second dissipation. -/
theorem integral_norm_sq_le_of_two_dissipations {s k a b R C : ℝ} {m₀ : ℝ≥0}
    {ν : Measure ℝ} (hs : 0 ≤ s) {f : ℝ → WeightedJet s m₀ k}
    (hf : MemLp f 2 ν) (ha : 0 ≤ a) (hb : 0 < b) (hC : 0 ≤ C)
    (hn : ∀ t, ‖f t‖ ^ 2 ≤ C * (f t).energy) :
    let E := WeightedJet.inclusion (m₀ := m₀) (k := k) hs le_rfl
    (∫ t, a * (E (f t)).energy + b * (f t).energy ∂ν) ≤ R →
    (∫ t, ‖f t‖ ^ 2 ∂ν) ≤ C * (R / b) := by
  intro E h
  have hE : Integrable (fun t => (E (f t)).energy) ν :=
    WeightedJet.integrable_energy (E.comp_memLp' hf)
  have hF := WeightedJet.integrable_energy hf
  rw [integral_add (hE.const_mul a) (hF.const_mul b), integral_const_mul,
    integral_const_mul] at h
  have hF' : (∫ t, (f t).energy ∂ν) ≤ R / b := by
    apply (le_div_iff₀ hb).mpr
    have h0 : 0 ≤ ∫ t, a * (E (f t)).energy ∂ν :=
      integral_nonneg fun t => mul_nonneg ha (adjoint_energy_nonneg _)
    rw [integral_const_mul] at h0
    linarith only [h, h0]
  have hfSq : Integrable (fun t => ‖f t‖ ^ 2) ν := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      hf.integrable_norm_rpow (by norm_num) (by norm_num)
  calc
    _ ≤ ∫ t, C * (f t).energy ∂ν := integral_mono hfSq (hF.const_mul C) hn
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hF' hC

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The frozen limit retains the pointwise-in-time bound and the coupled
weighted and fractional dissipation bound from (7.14). -/
theorem frozen_weak_limit_with_energy {K : CollisionKernel 3}
    {s γ k T lam R a b : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (ha : 0 ≤ a) (hb : 0 < b) (hR : 0 ≤ R)
    (g : ℝ → WeightedJet 0 m₀ k) (f₀ : WeightedJet 0 m₀ k)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0)) :
    let ν := volume.restrict (Ioo 0 T)
    let I := realPhaseInclusion m₀ hs₀ (show k ≤ k + γ / 2 by linarith)
    let E := WeightedJet.inclusion (m₀ := m₀) (k := k + γ / 2) hs₀ le_rfl
    ∀ (u : ℕ → Lp Y[s, m₀, k + γ / 2] 2 ν),
      (∀ j, ∀ᵐ t ∂ν, (I (u j t)).val.energy / 2 ≤ R) →
      (∀ j, (∫ t, a * (E (u j t).val).energy + b * (u j t).val.energy ∂ν) ≤ R) →
      (∀ n : Λ, ∀ᶠ j in atTop, ∀ (φ : S) (η : 𝓢(ℝ, ℝ)),
        HasCompactSupport η → tsupport η ⊆ Iio T →
          (∫ t in Ioo 0 T, separatedAdjointResidual K (κ j) lam (g t)
            ((timeL2Value (E := Y[0, m₀, k]) (I.compLpL 2 ν (u j)) t).val)
            n φ (η t) (deriv η t)) =
              η 0 * (f₀.moment n φ).re + ∫ t in Ioo 0 T, η t *
                (collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)).re) →
      ∃ (f : ℝ → WeightedJet 0 m₀ k) (F : ℝ → WeightedJet s m₀ (k + γ / 2)),
        FrozenWeakEquation K T g f f₀ ∧ MemLp f ⊤ ν ∧ MemLp F 2 ν ∧ (∀ t, (f t).IsReal) ∧
        (∀ᵐ t ∂ν, (f t).SameTopCoeffs (F t) ∧ (f t).energy / 2 ≤ R) ∧
        (∫ t, a * (E (F t)).energy + b * (F t).energy ∂ν) ≤ R := by
  intro ν I E u hM hD heq
  obtain ⟨C, hC, hC₁⟩ := exists_norm_sq_le_energy (s := s) (m₀ := m₀) (k := k + γ / 2)
  obtain ⟨C₀, hC₀, hC₂⟩ := exists_norm_sq_le_energy (s := 0) (m₀ := m₀) (k := k)
  let D := Real.sqrt (C * (R / b))
  let M := Real.sqrt (C₀ * (2 * R))
  have hD₀ : 0 ≤ D := Real.sqrt_nonneg _
  have hDs : D ^ 2 = C * (R / b) := Real.sq_sqrt (by positivity)
  have hMs : M ^ 2 = C₀ * (2 * R) := Real.sq_sqrt (by positivity)
  have hν (j : ℕ) : MemLp (fun t => (u j t).val) 2 ν := (Lp.memLp (u j)).of_le
    (continuous_subtype_val.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (u j)))
    (ae_of_all _ (fun _ => le_rfl))
  have htr (j : ℕ) : ∀ᵐ t ∂ν, I.compLpL 2 ν (u j) t = I (u j t) :=
    I.coeFn_compLpL (u j)
  have hM' (j : ℕ) : ∀ᵐ t ∂ν, ‖(I.compLpL 2 ν (u j) t).val‖ ≤ M := by
    filter_upwards [hM j, htr j] with t ht hIt
    rw [hIt]
    refine le_of_sq_le_sq ((hC₂ _).2.trans ?_) (Real.sqrt_nonneg _)
    rw [hMs]
    exact mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hC₀)
  have hD' (j : ℕ) : (∫ t, ‖(u j t).val‖ ^ 2 ∂ν) ≤ D ^ 2 := by
    exact (integral_norm_sq_le_of_two_dissipations (ν := ν) (f := fun t => (u j t).val)
      hs₀ (hν j) ha hb (zero_le_one.trans hC) (fun t => (hC₁ (u j t).val).2)
      (hD j)).trans_eq hDs.symm
  obtain ⟨f, ns, U, hfEq, hf, hr, _, _, hmono, hWeak, hfU⟩ :=
    exists_frozen_weak_of_uniform_projections hK hk hkin hs₀ hs hγ hγ₁ hw hD₀
      (show D ^ 2 < D ^ 2 + 1 by linarith) g f₀ hg hκ u hD' hM' heq
  let F (t : ℝ) := (U t).val
  have hF : MemLp F 2 ν := (Lp.memLp U).of_le
    (continuous_subtype_val.comp_aestronglyMeasurable (Lp.aestronglyMeasurable U))
    (ae_of_all _ fun _ => le_rfl)
  have hEU := ae_energy_le_of_weakTendsto hs₀ (show k ≤ k + γ / 2 by linarith)
    hWeak hR (fun n => hM (ns n))
  have hDU := inviscid_two_dissipations_le hs₀ hWeak ha hb.le (fun n => hD (ns n))
  refine ⟨f, F, hfEq, hf, hF, hr, ?_, hDU⟩
  filter_upwards [hEU, I.coeFn_compLpL U] with t ht htI
  have htF : f t = (I (U t)).val := by
    rw [hfU t]
    exact congrArg Subtype.val htI
  rw [htF]
  refine ⟨fun n => ?_, ht⟩
  exact (F t).toDistribution_coeff_inclusion hs₀ (by linarith) none n

end KineticTheory.Boltzmann.AMSY
