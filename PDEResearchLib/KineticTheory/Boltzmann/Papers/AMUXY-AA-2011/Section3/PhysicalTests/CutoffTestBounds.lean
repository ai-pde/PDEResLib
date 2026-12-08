import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Regularity.FixedCutoffFields
/-! # Uniform test bounds for the cutoff approximation in the hard range -/
open Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff ENNReal NNReal SchwartzMap
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "SV" => 𝓢(V, ℝ)
local notation "S" => smoothCollisionCore
local notation "D" => smoothPhaseDerivatives
local notation "G" => backgroundGaussian
local notation "ν" => (volume : Measure V)
/-- Velocity Schwartz multipliers preserve phase collision dissipation. -/
private theorem exists_sliceDissipation_mul_schwartz_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (q : SV) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, Measurable f →
      sliceDissipation K (fun z => q z.2 * f z) ≤ C * sliceDissipation K f := by
  obtain ⟨J, hJ, hk, hkin, hmeasure⟩ := hK.exists_measurable_kinetic_representative
  obtain ⟨b, hb, hAsymp⟩ := hJ.grazing_asymptotic
  obtain ⟨A, hA, a, ha, haπ, d, hd, hlo⟩ := exists_hasAngularTailBound_and_local_lower_of_tendsto J
    hJ.s_pos hb hJ.measurable_angular hJ.angular_mass_finite hAsymp
  have hγs : -(3 : ℝ) < γ + 2 * s := by linarith [hK.neg_three_lt_gamma, hK.s_pos]
  obtain ⟨C, hC, h⟩ := hA.exists_nonIsotropicEnergy_mul_schwartz_le (by decide) hJ.s_pos.le
    hJ.s_lt_one hγs hk hkin ha haπ hd hlo q
  refine ⟨C, hC, fun {f} hf => ?_⟩
  unfold sliceDissipation
  rw [← lintegral_const_mul _ (measurable_sliceEnergy K hf)]
  apply lintegral_mono
  intro x
  simpa only [nonIsotropicEnergy, hmeasure] using
    h (fun v => f (x, v)) (hf.comp (measurable_const.prodMk measurable_id))
/-- The absolute weighted test estimate, retaining the full hard-range
collision dissipation. The two fixed inputs carry a common Gaussian. -/
private theorem exists_lintegral_weightedCutoffTest_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {a : ℝ} (ha : 0 < a) (E : List V) (r : ℝ)
    {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B : ℝ≥0∞} {A : ℝ} {L : ℝ≥0} (hA : 0 ≤ A)
    (hAf : ∀ z, |f z| ≤ A) (hLf : ∀ x : V, LipschitzWith L (fun v => f (x, v)))
    (hB : B ≠ ⊤) (hBg : ∀ x : V, nonIsotropicEnergy K (fun v => g (x, v)) ≤ B)
    {X : Set V} (hX : IsCompact X)
    (hZero : ∀ x ∉ X, (∀ v, f (x, v) = 0) ∨ (∀ v, g (x, v) = 0)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : S,
      (∫⁻ z : V × Z, ‖phaseBackgroundIntegrand (maxwellianDerivative E)
        (fun z => G a z.2 * f z) (fun z => G a z.2 * g z) (phaseBracketMul r h) z‖ₑ
        ∂(Measure.prod ν K.collisionMeasure)) ≤ C * sliceDissipation K h ^ (1 / 2 : ℝ) := by
  obtain ⟨m, M, hM, hm, hm₀, hm₁⟩ := exists_cutoffGaussianBackground_bounds ha E
  obtain ⟨C, hC, h⟩ := hK.exists_lintegral_phaseBackgroundIntegrand_le_slice m hM hm₀ hm₁
    hf hg hA hAf hLf hB hBg hX hZero
  let q := weightedSchwartzCLM r (cutoffGaussianSchwartz a ha)
  obtain ⟨A', hA', hMul⟩ := exists_sliceDissipation_mul_schwartz_le hK q
  have hp : 0 ≤ (1 / 2 : ℝ) := by norm_num
  refine ⟨C * A' ^ (1 / 2 : ℝ), ENNReal.mul_ne_top hC
    (ENNReal.rpow_ne_top_of_nonneg hp hA'), fun u => ?_⟩
  let H (z : Phase) := q z.2 * (u : Phase → ℝ) z
  have hH : ContDiff ℝ ∞ H := (q.smooth'.comp contDiff_snd).mul u.property.1
  have hHc : HasCompactSupport H := u.property.2.mul_left
  have he : H = fun z : Phase => G a z.2 * phaseBracketMul r u z := by
    funext z
    simp only [H, q, weightedSchwartzCLM_apply, cutoffGaussianSchwartz_apply, phaseBracketMul]
    ring
  obtain ⟨_, Q, hQ, hHQ⟩ := hK.exists_smoothSliceEnergy_le (hH.of_le (by simp)) hHc
  simp_rw [phaseBackgroundIntegrand_gaussian_transfer]
  rw [show (fun v => G a v * maxwellianDerivative E v) = (m : V → ℝ) from (funext hm).symm, ← he]
  refine (h hH.continuous.measurable (fun x => ne_top_of_le_ne_top hQ (hHQ x))).trans ?_
  have hb := ENNReal.rpow_le_rpow (hMul u.property.1.continuous.measurable) hp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp] at hb
  exact (mul_le_mul' (le_refl C) hb).trans_eq (mul_assoc ..).symm
private theorem exists_fixedProfile_sliceBounds {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f ∨ ∃ q : SV, f = fun z => q z.2) :
    ∃ (A : ℝ) (L : ℝ≥0) (B : ℝ≥0∞), 0 ≤ A ∧ B ≠ ⊤ ∧
      (∀ z, |f z| ≤ A) ∧ (∀ x : V, LipschitzWith L (fun v => f (x, v))) ∧
      (∀ x : V, nonIsotropicEnergy K (fun v => f (x, v)) ≤ B) := by
  rcases hc with hfC | ⟨q, rfl⟩
  · obtain ⟨A, hA, L, hAbs, hL⟩ := exists_phaseSlice_lipschitz (hf.of_le (by simp)) hfC
    obtain ⟨_, B, hB, hBound⟩ := hK.exists_smoothSliceEnergy_le (hf.of_le (by simp)) hfC
    exact ⟨A, L, B, hA, hB, hAbs, hL, hBound⟩
  · obtain ⟨C, hC, hBound⟩ := hK.exists_schwartz_energy_le_weightedSobolev
    exact ⟨SchwartzMap.seminorm ℝ 0 0 q, (SchwartzMap.seminorm ℝ 0 1 q).toNNReal,
      nonIsotropicEnergy K q, apply_nonneg _ _,
      ne_top_of_le_ne_top (by finiteness) (hBound q),
      fun z => SchwartzMap.norm_le_seminorm ℝ q z.2,
      fun _ => schwartz_lipschitzWith q, fun _ => le_rfl⟩
/-- The compact phase core and the fixed Maxwellian admit uniform absolute
pairing estimates when at least one of the inputs is compactly supported. -/
private theorem fixedCutoffField_factor (f : FixedCutoffField) (a : PhaseMultiIndex 3 3) :
    ∃ F : Phase → ℝ, ContDiff ℝ ∞ F ∧
      (HasCompactSupport F ∨ ∃ q : SV, F = fun z => q z.2) ∧
      D f.field a = (fun z => G (1 / 16) z.2 * F z) := by
  cases f with
  | compact f =>
    obtain ⟨F, hF⟩ := exists_cutoffFactor_of_core f a
    exact ⟨F, F.property.1, Or.inl F.property.2, hF⟩
  | maxwellian =>
    obtain ⟨F, hF⟩ := exists_cutoffFactor_of_maxwellian a
    exact ⟨fun z => F z.2, F.smooth'.comp contDiff_snd, Or.inr ⟨F, rfl⟩, hF⟩
private theorem compactSupport_gaussianFactor {g F : Phase → ℝ} (hg : HasCompactSupport g)
    (hF : g = fun z => G (1 / 16) z.2 * F z) : HasCompactSupport F := by
  apply hg.of_isClosed_subset (isClosed_tsupport F) (closure_mono ?_)
  intro z hz
  change g z ≠ 0
  rw [hF]
  exact mul_ne_zero (Real.exp_ne_zero _) hz
/-- A compact input and the Gaussian background give a finite bound for the cutoff
pairing against a weighted Schwartz test. -/
theorem exists_hardFixedCutoffField_weightedTest
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (f g : FixedCutoffField)
    (hc : HasCompactSupport f.field ∨ HasCompactSupport g.field)
    (a b : PhaseMultiIndex 3 3) (E : List V) (r : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : S,
      Integrable (phaseBackgroundIntegrand (maxwellianDerivative E) (D f.field a) (D g.field b)
        (phaseBracketMul r h)) (Measure.prod ν K.collisionMeasure) ∧
      ∀ J : CollisionKernel 3, J.collisionMeasure ≤ K.collisionMeasure →
        ‖phaseBackgroundPairing J (maxwellianDerivative E) (D f.field a) (D g.field b)
          (phaseBracketMul r h)‖ₑ ≤ C * sliceDissipation K h ^ (1 / 2 : ℝ) := by
  obtain ⟨F, hF, hFc, hFe⟩ := fixedCutoffField_factor f a
  obtain ⟨Q, hQ, hQc, hQe⟩ := fixedCutoffField_factor g b
  obtain ⟨A, L, _, hA, _, hAbs, hL, _⟩ := exists_fixedProfile_sliceBounds hK hF hFc
  obtain ⟨_, _, B, _, hB, _, _, hBg⟩ := exists_fixedProfile_sliceBounds hK hQ hQc
  have hX : ∃ X : Set V, IsCompact X ∧
      ∀ x ∉ X, (∀ v, F (x, v) = 0) ∨ (∀ v, Q (x, v) = 0) := by
    rcases hc with hc | hc
    · obtain ⟨R, _, hR⟩ := exists_phase_support_radius
        (compactSupport_gaussianFactor (hasCompactSupport_smoothPhaseDerivatives hc a) hFe)
      refine ⟨closedBall 0 R, isCompact_closedBall _ _, fun x hx => Or.inl fun v => ?_⟩
      by_contra h
      exact hx (mem_closedBall_zero_iff.mpr (hR (x, v) h).1)
    · obtain ⟨R, _, hR⟩ := exists_phase_support_radius
        (compactSupport_gaussianFactor (hasCompactSupport_smoothPhaseDerivatives hc b) hQe)
      refine ⟨closedBall 0 R, isCompact_closedBall _ _, fun x hx => Or.inr fun v => ?_⟩
      by_contra h
      exact hx (mem_closedBall_zero_iff.mpr (hR (x, v) h).1)
  obtain ⟨X, hX, hZero⟩ := hX
  obtain ⟨C, hC, h⟩ := exists_lintegral_weightedCutoffTest_le hK
    (by norm_num : (0 : ℝ) < 1 / 16) E r hF.continuous.measurable hQ.continuous.measurable
    hA hAbs hL hB hBg hX hZero
  refine ⟨ENNReal.ofReal (1 / 2) * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, fun u => ?_⟩
  let U := phaseBackgroundIntegrand (maxwellianDerivative E) (D f.field a) (D g.field b)
    (phaseBracketMul r u)
  have hU : Measurable U := by
    have h₁ := (contDiff_smoothPhaseDerivatives f.smooth a).continuous.measurable
    have h₂ := (contDiff_smoothPhaseDerivatives g.smooth b).continuous.measurable
    have h₃ := (contDiff_phaseBracketMul r u.property.1).continuous.measurable
    have h₄ := (maxwellianDerivative E).continuous.measurable
    unfold U phaseBackgroundIntegrand backgroundCollisionIntegrand perturbationInputDifference
      backgroundTestDifference
    fun_prop
  have hBound := h u
  rw [← hFe, ← hQe] at hBound
  have hD := (hK.exists_smoothSliceEnergy_le (u.property.1.of_le (by simp)) u.property.2).1
  have hInt : Integrable U (Measure.prod ν K.collisionMeasure) :=
    ⟨hU.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2
      (hBound.trans_lt (by finiteness))⟩
  refine ⟨hInt, fun J hJ => ?_⟩
  have hSub := Measure.prod_mono (μ := ν) le_rfl hJ
  rw [phaseBackgroundPairing_eq_integral_of_integrable (hInt.mono_measure hSub),
    enorm_mul, ← ofReal_norm, Real.norm_of_nonneg (by norm_num), mul_assoc]
  exact mul_le_mul' le_rfl ((enorm_integral_le_lintegral_enorm U).trans
    ((lintegral_mono' hSub le_rfl).trans hBound))
end KineticTheory.Boltzmann.AMUXY.AA
