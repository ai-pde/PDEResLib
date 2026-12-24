import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.ParticleLower
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.PowerLaw
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Carleman.CompactSupportEnergy
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.TrilinearRange

/-! # Comparisons of the velocity energies in AMUXY JFA (2012), §2 -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3

/-- The convention for the squared weight in Proposition 2.2. -/
theorem _root_.KineticTheory.Boltzmann.weightedVelocityEnergy_eq_eLpNorm_sq (p : ℝ) (g : V → ℝ) :
    weightedVelocityEnergy p g = eLpNormWithoutMeasurability (fun v => bracket v ^ (p / 2) * g v) 2 volume ^ 2 := by
  rw [eLpNorm_two_sq, weightedVelocityEnergy]
  refine lintegral_congr fun v => ?_
  rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
    mul_pow, ← Real.rpow_two (bracket v ^ (p / 2)), ← Real.rpow_mul (bracket_pos v).le,
    show p / 2 * 2 = p by ring]

/-- The squared weighted norm for an a.e. strongly measurable velocity profile. -/
theorem _root_.KineticTheory.Boltzmann.weightedVelocityEnergy_eq_eLpNorm_sq_of_aestronglyMeasurable
    (p : ℝ) {g : V → ℝ} (hg : AEStronglyMeasurable g volume) :
    weightedVelocityEnergy p g = eLpNorm (fun v => bracket v ^ (p / 2) * g v) 2 volume ^ 2 := by
  have hm : AEStronglyMeasurable (fun v => bracket v ^ (p / 2) * g v) volume :=
    (continuous_bracket_rpow (p / 2)).aestronglyMeasurable.mul hg
  rw [KineticTheory.Boltzmann.weightedVelocityEnergy_eq_eLpNorm_sq, eLpNormWithoutMeasurability_eq hm]

/-- The weighted velocity term in Proposition 2.2 is controlled on the full
measurable energy domain, including inputs in no unweighted (L^2) space. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_weightedVelocityEnergy_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {g : V → ℝ}, Measurable g →
      weightedVelocityEnergy (γ + 2 * s) g ≤ C * nonIsotropicEnergy K g := by
  obtain ⟨J, hJ, _, hkin, hmeasure⟩ := hK.exists_measurable_kinetic_representative
  obtain ⟨b, hb, hb'⟩ := hJ.grazing_asymptotic
  obtain ⟨_, _, a, ha, haπ, c, hc, hlo⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto J hJ.s_pos hb hJ.measurable_angular
      hJ.angular_mass_finite hb'
  obtain ⟨C, hC, h⟩ := exists_lintegral_weighted_sq_le_nonIsotropicEnergy
    hJ.measurable_angular (by decide) hJ.s_pos.le ha haπ hc hlo hkin
  refine ⟨C, hC, fun {g} hg => ?_⟩
  simpa only [nonIsotropicEnergy, hmeasure, weightedVelocityEnergy] using h g hg

end KineticTheory.Boltzmann.AMUXY.JFA
