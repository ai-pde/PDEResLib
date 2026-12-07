import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Kernel
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.ParticleLower

/-! # Comparisons of the velocity energies in AMUXY JFA (2012), §2 -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- Proposition 2.3 in the kernel hypotheses of (1.2). -/
theorem JFAKernel.exists_regularized_energy_comparison
    {K : CollisionKernel 3} {s γ : ℝ} (hK : JFAKernel K s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {g : V → ℝ}, Measurable g →
      nonIsotropicEnergy K g ≤ C * nonIsotropicEnergy (K.regularizedPower γ) g ∧
      nonIsotropicEnergy (K.regularizedPower γ) g ≤ C * nonIsotropicEnergy K g := by
  obtain ⟨b, hb, hb'⟩ := hK.grazing_asymptotic
  obtain ⟨C, hC, h⟩ := exists_nonIsotropicEnergy_regularized_comparable K hK.s_pos hK.s_lt_one
    hK.neg_three_lt_gamma hb hK.forward_supported hK.measurable_angular hK.angular_mass_finite
    hK.kinetic_power hb'
  exact ⟨C, hC, fun hg => h _ hg⟩

/-- Proposition 2.10 for the first collision increment. -/
theorem JFAKernel.exists_regularized_difference_comparison
    {K : CollisionKernel 3} {s γ : ℝ} (hK : JFAKernel K s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {g : V → ℝ}, Measurable g →
      let W := weightedVelocityEnergy (γ + 2 * s) g
      collisionDifferenceEnergy K g + W ≤
        C * (collisionDifferenceEnergy (K.regularizedPower γ) g + W) ∧
      collisionDifferenceEnergy (K.regularizedPower γ) g + W ≤
        C * (collisionDifferenceEnergy K g + W) := by
  obtain ⟨b, hb, hb'⟩ := hK.grazing_asymptotic
  obtain ⟨C, hC, h⟩ := exists_collisionDifferenceEnergy_add_weighted_regularized_comparable K
    hK.s_pos hK.neg_three_lt_gamma hb hK.forward_supported hK.measurable_angular
    hK.angular_mass_finite hK.kinetic_power hb'
  exact ⟨C, hC, fun hg => h _ hg⟩

/-- The weighted velocity term in Proposition 2.2 is controlled on the full
measurable energy domain, including inputs in no unweighted (L^2) space. -/
theorem JFAKernel.exists_weightedVelocityEnergy_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : JFAKernel K s γ) :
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
