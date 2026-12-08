import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Iteration.Restriction
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.WeightedMacroProjection

/-! # Global stability and exponential decay in AMSY Theorem 1.2 -/

open MeasureTheory Set
open scoped NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The perturbation has zero mass, momentum and energy, as required by the conservation
constraints of AMSY (1.7). The weight bound ensures these moments are absolutely integrable. -/
def PhaseSobolev.HasZeroHydroMoments {m₀ : ℝ≥0} {k : ℝ} (f : PhaseSobolev 0 m₀ k) : Prop :=
  ∃ hk : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none,
    ∀ i : HydroIdx 3, weightedPhaseMacroCoeff hk i (f.derivative none) = 0

/-- AMSY Theorem 1.2 for complex fields with real initial datum, in the weak solution class
of Theorem 1.1. The proof works in this form; `GlobalStabilityDecay` is the real statement. -/
def ComplexGlobalStabilityDecay (K : CollisionKernel 3) (s γ : ℝ) (m₀ : ℝ≥0) : Prop :=
  ∃ k₀ : ℝ, ∀ k : ℝ, k₀ ≤ k →
    ∃ ε₀ > (0 : ℝ), ∃ rate > (0 : ℝ), ∃ c > (0 : ℝ), ∃ δ₁ > (0 : ℝ),
      ∀ f₀ : PhaseSobolev 0 m₀ k, f₀.IsReal → f₀.HasNonnegativeDensity →
        f₀.HasZeroHydroMoments → ‖f₀‖ ≤ ε₀ →
        ∃ f : ℝ → PhaseSobolev 0 m₀ k,
          (∀ T > (0 : ℝ), IsLocalSolution K s γ T δ₁ f₀ f) ∧
          (∀ᵐ t ∂volume.restrict (Ioi 0), ‖f t‖ ≤ c * Real.exp (-rate * t) * ‖f₀‖) ∧
          ∀ g : ℝ → PhaseSobolev 0 m₀ k, (∀ T > (0 : ℝ), IsLocalSolution K s γ T δ₁ f₀ g) →
            g =ᵐ[volume.restrict (Ioi 0)] f

/-- Zero mass, momentum and energy of a real perturbation, as in AMSY (1.7). -/
def RealPhaseSobolev.HasZeroHydroMoments {m₀ : ℝ≥0} {k : ℝ} (f : RealPhaseSobolev 0 m₀ k) : Prop :=
  (RealPhaseSobolev.toComplex f).HasZeroHydroMoments

/-- AMSY Theorem 1.2 in the weak solution class of Theorem 1.1. -/
def GlobalStabilityDecay (K : CollisionKernel 3) (s γ : ℝ) (m₀ : ℝ≥0) : Prop :=
  ∃ k₀ : ℝ, ∀ k : ℝ, k₀ ≤ k →
    ∃ ε₀ > (0 : ℝ), ∃ rate > (0 : ℝ), ∃ c > (0 : ℝ), ∃ δ₁ > (0 : ℝ),
      ∀ f₀ : RealPhaseSobolev 0 m₀ k, f₀.HasNonnegativeDensity →
        f₀.HasZeroHydroMoments → ‖f₀‖ ≤ ε₀ →
        ∃ f : ℝ → RealPhaseSobolev 0 m₀ k,
          (∀ T > (0 : ℝ), IsRealLocalSolution K s γ T δ₁ f₀ f) ∧
          (∀ᵐ t ∂volume.restrict (Ioi 0), ‖f t‖ ≤ c * Real.exp (-rate * t) * ‖f₀‖) ∧
          ∀ g : ℝ → RealPhaseSobolev 0 m₀ k,
            (∀ T > (0 : ℝ), IsRealLocalSolution K s γ T δ₁ f₀ g) →
            g =ᵐ[volume.restrict (Ioi 0)] f

end KineticTheory.Boltzmann.AMSY
