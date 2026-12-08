import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.EnergyPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.BackgroundWidth
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.MixedExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.ParticleCoercivity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Kernel
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.KernelFormDomain
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.Main
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.PerturbativeExtension

/-! # Velocity estimates for AMUXY JFA (2012), §§2–3 -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- Theorem 1.1 on real Schwartz inputs, in its full kernel range. The
linearized Dirichlet form controls the non-isotropic energy of `(I - P)g`. -/
theorem exists_microscopic_energy_bounds_on_schwartz {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ ∀ g : 𝓢(Vel 3, ℝ),
      nonIsotropicEnergy K (subMacroProjSchwartz g) ≤ A * linearizedDirichletForm K g ∧
      linearizedDirichletForm K g ≤ 2 * nonIsotropicEnergy K g := by
  obtain ⟨b₀, hb₀, hb⟩ := hK.grazing_asymptotic
  obtain ⟨A, _, hA, hA', _, _, h⟩ :=
    exists_microscopic_nonIsotropicEnergy_and_weightedSobolev_bounds K
      hK.s_pos hK.s_lt_one hK.neg_three_lt_gamma hb₀ hK.forward_supported
      hK.measurable_angular hK.angular_mass_finite hK.kinetic_power hb
  exact ⟨A, hA, hA', fun g => ⟨(h g).1,
    linearizedDirichletForm_le_two_mul_nonIsotropicEnergy_of_kin_rpow
      hK.kinetic_power hK.measurable_angular g.continuous.measurable⟩⟩

/-- Theorem 1.1 on measurable square-integrable inputs in the soft range.
Here no additional polynomial moment of the microscopic datum is needed. -/
theorem exists_microscopic_energy_bounds_of_softPotential {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ ∀ g : Vel 3 → ℝ, Measurable g → MemLp g 2 volume →
      nonIsotropicEnergy K (fun v => g v - macroProj 0 1 g v) ≤ A * linearizedDirichletForm K g ∧
      linearizedDirichletForm K g ≤ 2 * nonIsotropicEnergy K g := by
  obtain ⟨b₀, hb₀, hb⟩ := hK.grazing_asymptotic
  obtain ⟨A, _, hA, hA', _, _, h⟩ :=
    exists_microscopic_nonIsotropicEnergy_and_velocityEnergy_bounds_of_nonpos K
      hK.s_pos hK.s_lt_one hK.neg_three_lt_gamma hsoft hb₀ hK.forward_supported
      hK.measurable_angular hK.angular_mass_finite hK.kinetic_power hb
  exact ⟨A, hA, hA', fun g hg hL => ⟨(h g hg hL).1,
    linearizedDirichletForm_le_two_mul_nonIsotropicEnergy_of_kin_rpow
      hK.kinetic_power hK.measurable_angular hg⟩⟩

/-- Theorem 1.1 for measurable, square-integrable inputs on the
non-isotropic form domain, for every exponent in (1.2). -/
theorem exists_microscopic_energy_bounds_on_formDomain {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ ∀ g : Vel 3 → ℝ, Measurable g → MemLp g 2 volume →
      nonIsotropicEnergy K g ≠ ⊤ →
      nonIsotropicEnergy K (fun v => g v - macroProj 0 1 g v) ≤ A * linearizedDirichletForm K g ∧
      linearizedDirichletForm K g ≤ 2 * nonIsotropicEnergy K g :=
  hK.exists_microscopic_energy_bounds_on_formDomain

end KineticTheory.Boltzmann.AMUXY.JFA
