import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.Profiles.Assembly
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.Profiles.Constants
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.Kernel
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Main.RealLocalSolution

/-! # The framework assembly of AMSY Theorem 1.2 -/

open MeasureTheory Set
open scoped NNReal

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- AMSY Theorem 1.2 from the physical mixed force, the concrete forward record and the
identification on the lifted tests, with common constants at all sufficiently large weights. -/
theorem globalStabilityDecay_of_framework_hypotheses
    {K : CollisionKernel 3} {s γ : ℝ} {m₀ : ℝ≥0}
    (hK : AMSYKernel K s γ)
    (hm₀ : max (4 * s) 1 < (m₀ : ℝ))
    (hFramework : AllLargeWeights fun k => ∃ P : FrameworkProfileConstants,
      FrameworkMixedSource K (k := k) (m₀ := m₀) hK.s_pos.le hK.γ_pos.le P ∧
      FrameworkForwardRecord K (k := k) (m₀ := m₀) hK.s_pos.le hK.γ_pos.le P ∧
      FrameworkProfileIdentification K (k := k) (m₀ := m₀) hK.s_pos.le hK.γ_pos.le P) :
    ComplexGlobalStabilityDecay K s γ m₀ := by
  obtain ⟨⟨_, _⟩, _, hk, _, hs₀, _, hγ, _, ⟨_, _, _, _, _, _, _⟩⟩ := id hK
  apply globalStabilityDecay_of_framework_profiles hK hm₀
  obtain ⟨k₀, hk₀⟩ := hFramework
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨P, hMixed, hRecord, hIdentification⟩ := hk₀ k hk
  exact ⟨P.radius, P.rate, P.small, P.gaussianEnergy, P.coercivity, P.datum,
    1, P.gaussianDissipation, P.gaussianSup, P.radius_pos, P.rate_pos, P.small_nonneg,
    P.gaussianEnergy_nonneg, P.coercivity_pos, P.datum_pos, zero_le_one,
    P.gaussianDissipation_nonneg, P.gaussianSup_nonneg, P.absorb_sup, P.absorb_diss,
    frameworkSplittingProfiles_of_hypotheses hs₀.le hγ.le P hMixed hRecord hIdentification⟩

/-- **AMSY Theorem 1.2.** Global existence and exponential decay near the Maxwellian under the
hypotheses of Theorem 1.1, with zero mass, momentum and energy of the initial perturbation. -/
theorem globalStabilityDecay
    {K : CollisionKernel 3} {s γ : ℝ} {m₀ : ℝ≥0}
    (hK : AMSYKernel K s γ)
    (hm₀ : max (4 * s) 1 < (m₀ : ℝ)) :
    GlobalStabilityDecay K s γ m₀ :=
  globalStabilityDecay_of_complex hK <| globalStabilityDecay_of_framework_hypotheses hK hm₀
    (exists_framework_hypotheses hK hm₀)

end KineticTheory.Boltzmann.AMSY
