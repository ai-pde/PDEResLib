import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».VelocityEstimates
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.SliceEnergy

/-!
# Spatial integrals of the two linearized velocity forms

The velocity estimates of Section 2 concern a single velocity slice. Lemma 4.1 of the paper (p. 974)
integrates them over position. This file defines the integrated quadratic forms
`∫ (L g(x, ·), g(x, ·)) dx` and `∫ (L₁ g(x, ·), g(x, ·)) dx`, proves that their slices are
measurable in `x`, and integrates the two upper bounds in (4.2):
`(L g, g) ≤ 2 (L₁ g, g) ≲ ‖g‖²_{X⁰}`.

## Main results

* `phaseLinearizedEnergy`, `phaseParticleEnergy`: the integrated linearized and single-particle
  forms.
* `IsPowerLawNonCutoff.phaseLinearizedEnergy_le_two_mul_phaseParticleEnergy`: the upper bounds in
  (4.2).
* `phaseMacroProjection`: the projection `P` applied to each velocity slice.
* `IsPowerLawNonCutoff.exists_phaseMicroscopicEnergy_le`: the integrated lower bound
  `η₀ ‖(I − P) g‖²_{X⁰} ≲ (L g, g)` from Theorem 1.1.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

/-- The squared linearized form integrated in position, in the normalization of (4.2). -/
def AMUXY.JFA.phaseLinearizedEnergy (K : CollisionKernel 3) (f : Phase → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : Vel 3, linearizedDirichletForm K (fun v => f (x, v))

/-- The single-particle form for the first part of the linearized collision operator. -/
def AMUXY.JFA.phaseParticleEnergy (K : CollisionKernel 3) (f : Phase → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : Vel 3, particleDirichletForm K (fun v => f (x, v))

/-- Measurability of the linearized quadratic form at each position. -/
theorem AMUXY.JFA.measurable_phaseLinearizedSlice (K : CollisionKernel 3)
    {f : Phase → ℝ} (hf : Measurable f) :
    Measurable (fun x : Vel 3 => linearizedDirichletForm K (fun v => f (x, v))) := by
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    infer_instance
  unfold linearizedDirichletForm
  apply Measurable.const_mul
  apply Measurable.lintegral_prod_right
  simp only [linearizedDifference, perturbationTest, stdMaxwellian_def]
  fun_prop

/-- Measurability of the particle quadratic form at each position. -/
theorem AMUXY.JFA.measurable_phaseParticleSlice (K : CollisionKernel 3)
    {f : Phase → ℝ} (hf : Measurable f) :
    Measurable (fun x : Vel 3 => particleDirichletForm K (fun v => f (x, v))) := by
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    infer_instance
  unfold particleDirichletForm
  apply Measurable.const_mul
  apply Measurable.lintegral_prod_right
  simp only [particleTestDifference, perturbationTest, stdMaxwellian_def]
  fun_prop

/-- The two upper bounds in (4.2) (p. 974), with the usual single-particle normalization:
`(L g, g)_{L²(ℝ⁶)} ≤ 2 (L₁ g, g)_{L²(ℝ⁶)}` and `(L₁ g, g)_{L²(ℝ⁶)} ≤ ‖g‖²_{X⁰}`. Both are obtained
by integrating the corresponding velocity inequality (Lemma 2.14 and Proposition 2.16) over
position. -/
theorem NonCutoff.IsPowerLawNonCutoff.phaseLinearizedEnergy_le_two_mul_phaseParticleEnergy
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {f : Phase → ℝ} (hf : Measurable f) :
    phaseLinearizedEnergy K f ≤ 2 * phaseParticleEnergy K f ∧
      phaseParticleEnergy K f ≤ sliceDissipation K f := by
  let J : CollisionKernel 3 := ⟨fun r => |r| ^ γ, K.ang,
    fun r => Real.rpow_nonneg (abs_nonneg r) _, K.ang_nonneg⟩
  have hkJ : Measurable J.kin := by unfold J; fun_prop
  have he := collisionMeasure_congr_kin_of_pos (J := J)
    (fun r hr => (hK.kinetic_power r hr).trans (by simp [J, abs_of_nonneg hr.le])) rfl
  constructor
  · rw [phaseLinearizedEnergy, phaseParticleEnergy,
      ← lintegral_const_mul 2 (measurable_phaseParticleSlice K hf)]
    refine lintegral_mono fun x => ?_
    have hx : Measurable (fun v => f (x, v)) := hf.comp (by fun_prop)
    simpa only [linearizedDirichletForm, particleDirichletForm, ← he] using
      linearizedDirichletForm_le_two_mul_particleDirichletForm J hkJ hK.measurable_angular hx
  · unfold phaseParticleEnergy sliceDissipation
    refine lintegral_mono fun x => ?_
    have hx : Measurable (fun v => f (x, v)) := hf.comp (by fun_prop)
    simpa only [particleDirichletForm, nonIsotropicEnergy, ← he] using
      particleDirichletForm_le_nonIsotropicEnergy J hkJ hK.measurable_angular hx

/-- The macroscopic projection of each velocity slice. -/
def AMUXY.JFA.phaseMacroProjection (f : Phase → ℝ) (z : Phase) : ℝ :=
  macroProj 0 1 (fun v => f (z.1, v)) z.2

/-- The macroscopic projection is jointly measurable. -/
theorem AMUXY.JFA.measurable_phaseMacroProjection {f : Phase → ℝ} (hf : Measurable f) :
    Measurable (phaseMacroProjection f) := by
  unfold phaseMacroProjection macroProj
  apply Finset.measurable_sum
  intro i _
  apply Measurable.mul _ ((continuous_macroBasis i).measurable.comp measurable_snd)
  have hm : Measurable (fun z : Phase => f z * macroBasis 0 1 i z.2) :=
    hf.mul ((continuous_macroBasis i).measurable.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.comp measurable_fst

/-- The integrated microscopic estimate before bounding the macroscopic term.
The domain is the ordinary phase-space (L^2) and collision graph. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_phaseMicroscopicEnergy_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, Measurable f →
      MemLp f 2 volume → sliceDissipation K f ≠ ⊤ →
      sliceDissipation K (f - phaseMacroProjection f) ≤ A * phaseLinearizedEnergy K f := by
  obtain ⟨A, hA, hA', hb⟩ := exists_microscopic_energy_bounds_on_formDomain hK
  refine ⟨A, hA, hA', fun {f} hf h₂ hE => ?_⟩
  have hE' : ∀ᵐ x : Vel 3, nonIsotropicEnergy K (fun v => f (x, v)) ≠ ⊤ :=
    ae_lt_top (measurable_sliceEnergy K hf) hE |>.mono fun x hx => hx.ne
  have h₂' : ∀ᵐ x : Vel 3, MemLp (fun v => f (x, v)) 2 volume := by
    rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable] at h₂
    change Integrable (fun z : Phase => f z ^ 2) (volume.prod volume) at h₂
    filter_upwards [h₂.prod_right_ae] with x hx
    have hm : Measurable (fun v : Vel 3 => f (x, v)) := hf.comp (by fun_prop)
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hx
  rw [sliceDissipation, phaseLinearizedEnergy,
    ← lintegral_const_mul A (measurable_phaseLinearizedSlice K hf)]
  refine lintegral_mono_ae ?_
  filter_upwards [hE', h₂'] with x hx hx₂
  exact (hb _ (hf.comp (by fun_prop)) hx₂ hx).1

end KineticTheory.Boltzmann
