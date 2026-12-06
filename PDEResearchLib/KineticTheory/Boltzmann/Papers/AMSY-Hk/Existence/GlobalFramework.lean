import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.ProfileAssembly
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.ProfileConstants

/-! # The framework assembly of AMSY Theorem 1.2 -/

open MeasureTheory Set
open scoped NNReal

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- AMSY Theorem 1.2 from the physical mixed force, the concrete forward record and the
identification on the lifted tests, with common constants at all sufficiently large weights. -/
theorem globalStabilityDecay_of_framework_hypotheses
    {K : CollisionKernel 3} {s γ a c C : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hm₀ : max (4 * s) 1 < (m₀ : ℝ))
    (hFramework : AllLargeWeights fun k => ∃ P : FrameworkProfileConstants,
      FrameworkMixedSource K (k := k) (m₀ := m₀) hs₀.le hγ.le P ∧
      FrameworkForwardRecord K (k := k) (m₀ := m₀) hs₀.le hγ.le P ∧
      FrameworkProfileIdentification K (k := k) (m₀ := m₀) hs₀.le hγ.le P) :
    GlobalStabilityDecay K s γ m₀ := by
  apply globalStabilityDecay_of_framework_profiles hK hfwd hk hkin hs₀ hs hγ hγ₁ ha hc hC hang hm₀
  obtain ⟨k₀, hk₀⟩ := hFramework
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨P, hMixed, hRecord, hIdentification⟩ := hk₀ k hk
  exact ⟨P.radius, P.rate, P.small, P.gaussianEnergy, P.coercivity, P.datum,
    1, P.gaussianDissipation, P.gaussianSup, P.radius_pos, P.rate_pos, P.small_nonneg,
    P.gaussianEnergy_nonneg, P.coercivity_pos, P.datum_pos, zero_le_one,
    P.gaussianDissipation_nonneg, P.gaussianSup_nonneg, P.absorb_sup, P.absorb_diss,
    frameworkSplittingProfiles_of_hypotheses hs₀.le hγ.le P hMixed hRecord hIdentification⟩

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- **AMSY Theorem 1.2.** Global existence and exponential decay near the Maxwellian under the
hypotheses of Theorem 1.1, with zero mass, momentum and energy of the initial perturbation. -/
theorem globalStabilityDecay
    {K : CollisionKernel 3} {s γ a c C : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hm₀ : max (4 * s) 1 < (m₀ : ℝ)) :
    GlobalStabilityDecay K s γ m₀ :=
  globalStabilityDecay_of_framework_hypotheses hK hfwd hk hkin hs₀ hs hγ hγ₁ ha hc hC hang hm₀
    (exists_framework_hypotheses hK hfwd hk hkin hs₀ hs hγ hγ₁ ha hc hC hang hm₀)

end KineticTheory.Boltzmann.AMSY
