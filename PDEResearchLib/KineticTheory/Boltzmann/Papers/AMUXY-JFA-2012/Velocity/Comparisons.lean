import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightedEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Kernel
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.ParticleLower

/-! # Comparisons of the velocity energies in AMUXY JFA (2012), §2 -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- Proposition 2.3 in the kernel hypotheses of (1.2). -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_regularized_energy_comparison
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {g : V → ℝ}, Measurable g →
      nonIsotropicEnergy K g ≤ C * nonIsotropicEnergy (K.regularizedPower γ) g ∧
      nonIsotropicEnergy (K.regularizedPower γ) g ≤ C * nonIsotropicEnergy K g := by
  obtain ⟨b, hb, hb'⟩ := hK.grazing_asymptotic
  obtain ⟨C, hC, h⟩ := exists_nonIsotropicEnergy_regularized_comparable K hK.s_pos hK.s_lt_one
    hK.neg_three_lt_gamma hb hK.forward_supported hK.measurable_angular hK.angular_mass_finite
    hK.kinetic_power hb'
  exact ⟨C, hC, fun hg => h _ hg⟩

/-- Proposition 2.10 for the first collision increment. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_regularized_difference_comparison
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) :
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

end KineticTheory.Boltzmann
