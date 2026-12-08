import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Spatial.LinearizedForms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.MacroProjectionEnergy

/-!
# The linearized microscopic dissipation in (6.10)

The proof of Lemma 6.4 (p. 996) uses, for all `γ > −3`,
`∑_{|α|≤N} (L ∂^α_x g, ∂^α_x g)_{L²(ℝ⁶)} ≥ η₀ ‖g₂‖²_{X^N}` (Theorem 1.1 integrated in `x`, with
`g₂ = (I − P) g`). This file proves the undifferentiated inequality on the compact smooth phase
core, and identifies the linearized Dirichlet form with the sum of the two fixed-background
collision forms (with the linearized signs) that appear in the energy identity.

## Main results

* `IsPowerLawNonCutoff.phaseLinearizedEnergy_toReal_eq_fixedPairings`: the Dirichlet form is
  `−(Γ(μ^{1/2}, g), g) − (Γ(g, μ^{1/2}), g)`.
* `IsPowerLawNonCutoff.exists_microscopicCoercivity_core`: the microscopic coercivity on the core.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff
local notation "V" => Vel 3
local notation "S" => smoothCollisionCore

/-- Smooth compactly supported phase fields have finite integrated linearized energy. -/
private theorem AMUXY.JFA.phaseLinearizedEnergy_finite {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (f : S) : phaseLinearizedEnergy K f ≠ ⊤ := by
  have hi := hK.phaseLinearizedEnergy_le_two_mul_phaseParticleEnergy
    f.property.1.continuous.measurable
  have hf := (hK.exists_smoothSliceEnergy_le (f.property.1.of_le (by simp)) f.property.2).1
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num)
    (ne_top_of_le_ne_top hf hi.2)) hi.1

/-- The diagonal linearized form used in (6.10) is the sum of the two
fixed-background collision forms with their linearized signs. -/
theorem NonCutoff.IsPowerLawNonCutoff.phaseLinearizedEnergy_toReal_eq_fixedPairings
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (f : S) :
    (phaseLinearizedEnergy K f).toReal =
      -(FixedCollisionInput.first.pairing K [] [] f f +
        FixedCollisionInput.second.pairing K [] [] f f) := by
  let q := maxwellianDerivative []
  let A (x : V) := backgroundCollisionPairing K q q (fun v => (f : Phase → ℝ) (x, v))
    (fun v => (f : Phase → ℝ) (x, v))
  let B (x : V) := backgroundCollisionPairing K q (fun v => (f : Phase → ℝ) (x, v))
    q (fun v => (f : Phase → ℝ) (x, v))
  let E (x : V) := linearizedDirichletForm K (fun v => (f : Phase → ℝ) (x, v))
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    infer_instance
  have hA' := hK.integrable_phaseParticleBackground [] [] f.property.1 f.property.1
    f.property.2 f.property.2
  have hB' := hK.integrable_phaseMixedBackground [] [] f.property.1 f.property.1
    f.property.2 f.property.2
  have hA : Integrable A volume := by
    unfold A backgroundCollisionPairing phaseBackgroundIntegrand at *
    exact hA'.integral_prod_left.const_mul _
  have hB : Integrable B volume := by
    unfold B backgroundCollisionPairing phaseBackgroundIntegrand at *
    exact hB'.integral_prod_left.const_mul _
  have hEm := measurable_phaseLinearizedSlice K f.property.1.continuous.measurable
  have hi := hK.phaseLinearizedEnergy_le_two_mul_phaseParticleEnergy
    f.property.1.continuous.measurable
  have hf := (hK.exists_smoothSliceEnergy_le (f.property.1.of_le (by simp)) f.property.2).1
  have hParticle : phaseParticleEnergy K f ≠ ⊤ := ne_top_of_le_ne_top hf hi.2
  have hP := ae_lt_top (measurable_phaseParticleSlice K f.property.1.continuous.measurable)
    hParticle
  have hEq : ∀ᵐ x ∂(volume : Measure V), (E x).toReal = -(A x + B x) := by
    obtain ⟨J, hJ, hk, _, hμ⟩ := hK.exists_measurable_kinetic_representative
    filter_upwards [hP] with x hx
    let g := smoothVelocitySlice f f.property.1 f.property.2 x
    have hg : (g : V → ℝ) = fun v => (f : Phase → ℝ) (x, v) := rfl
    have hQ : (q : V → ℝ) = fun v => Real.sqrt (stdMaxwellian 3 v) := by
      funext v
      simp [q, maxwellianDerivative, Real.sqrt_eq_rpow]
    have hJf : particleDirichletForm J g ≠ ⊤ := by
      rw [particleDirichletForm, ← hμ, ← particleDirichletForm, hg]
      exact hx.ne
    have h := linearizedDirichletForm_toReal_eq_neg_symmetricPerturbationPairings
      J hk hJ.measurable_angular g.continuous.measurable hJf
    simp only [linearizedDirichletForm, symmetricPerturbationPairing, ← hμ] at h
    change (linearizedDirichletForm K g).toReal =
      -(symmetricPerturbationPairing K (fun v => Real.sqrt (stdMaxwellian 3 v)) g g +
        symmetricPerturbationPairing K g (fun v => Real.sqrt (stdMaxwellian 3 v)) g) at h
    rw [← hQ, ← hK.collisionForm_eq_symmetricPairing q g g,
      ← hK.collisionForm_eq_symmetricPairing g q g,
      ← hK.backgroundCollisionPairing_nil_eq_collisionForm,
      ← hK.backgroundCollisionPairing_nil_eq_collisionForm] at h
    exact h
  change (∫⁻ x : V, E x).toReal = -((∫ x : V, A x) + ∫ x : V, B x)
  rw [← integral_toReal hEm.aemeasurable
    (ae_lt_top hEm (phaseLinearizedEnergy_finite hK f)), integral_congr_ae hEq,
    integral_neg, integral_add hA hB]

/-- The microscopic coercivity used in (6.10) for the compact smooth
phase core, including the exact collision pairing on the right. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_microscopicCoercivity_core
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : S,
      c * (sliceDissipation K (f - phaseMacroProjection f)).toReal ≤
        -(FixedCollisionInput.first.pairing K [] [] f f +
          FixedCollisionInput.second.pairing K [] [] f f) := by
  obtain ⟨A, hA, hAt, hBound⟩ := hK.exists_phaseMicroscopicEnergy_le
  have hAr : 0 < A.toReal := ENNReal.toReal_pos hA.ne' hAt
  refine ⟨A.toReal⁻¹, by positivity, fun f => ?_⟩
  have hf₂ := f.property.1.continuous.memLp_of_hasCompactSupport (p := 2)
    (μ := volume) f.property.2
  have hfD := (hK.exists_smoothSliceEnergy_le (f.property.1.of_le (by simp)) f.property.2).1
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hAt (phaseLinearizedEnergy_finite hK f))
    (hBound f.property.1.continuous.measurable hf₂ hfD)
  rw [ENNReal.toReal_mul, hK.phaseLinearizedEnergy_toReal_eq_fixedPairings f] at h
  have hh := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hAr.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hAr.ne', one_mul] at hh

end KineticTheory.Boltzmann
