import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.LocalStatement
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.WeightedMacroProjection

/-! # Global stability and exponential decay in AMSY Theorem 1.2 -/

open MeasureTheory Set
open scoped NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The perturbation has zero mass, momentum and energy, as required by the conservation
constraints of AMSY (1.7). The weight bound ensures these moments are absolutely integrable. -/
def WeightedJet.HasZeroHydroMoments {m₀ : ℝ≥0} {k : ℝ} (f : WeightedJet 0 m₀ k) : Prop :=
  ∃ hk : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none,
    ∀ i : HydroIdx 3, weightedPhaseMacroCoeff hk i (f.component none) = 0

set_option synthInstance.maxHeartbeats 150000 in
/-- AMSY Theorem 1.2 in the weak solution class of Theorem 1.1. -/
def GlobalStabilityDecay (K : CollisionKernel 3) (s γ : ℝ) (m₀ : ℝ≥0) : Prop :=
  ∃ k₀ : ℝ, ∀ k : ℝ, k₀ ≤ k →
    ∃ ε₀ > (0 : ℝ), ∃ rate > (0 : ℝ), ∃ c > (0 : ℝ), ∃ δ₁ > (0 : ℝ),
      ∀ f₀ : WeightedJet 0 m₀ k, f₀.IsReal → f₀.HasNonnegativeDensity →
        f₀.HasZeroHydroMoments → ‖f₀‖ ≤ ε₀ →
        ∃ f : ℝ → WeightedJet 0 m₀ k,
          (∀ T > (0 : ℝ), IsLocalSolution K s γ T δ₁ f₀ f) ∧
          (∀ᵐ t ∂volume.restrict (Ioi 0), ‖f t‖ ≤ c * Real.exp (-rate * t) * ‖f₀‖) ∧
          ∀ g : ℝ → WeightedJet 0 m₀ k, (∀ T > (0 : ℝ), IsLocalSolution K s γ T δ₁ f₀ g) →
            g =ᵐ[volume.restrict (Ioi 0)] f

end KineticTheory.Boltzmann.AMSY
