import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.SpatialCollisionComplex
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.SpatialDerivativeProduct

/-! # The spatial collision estimate on finite Fourier sums -/

open MeasureTheory PDEResLib
open scoped SchwartzMap NNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)

variable {m₀ : ℝ≥0}

/-- The zeroth-order Fourier coefficients of a phase Sobolev field, represented as
Schwartz velocity functions. -/
def HasSchwartzTopCoeffs {s k : ℝ} (f : PhaseSobolev s m₀ k) (φ : Λ → S) : Prop :=
  ∀ n, (phaseFourierCoeff s (derivativeWeight m₀ k none) n (f.derivative none)).toDistribution =
    SchwartzMap.toTemperedDistributionCLM V ℂ volume (φ n)

/-- The finite Fourier expression for the spatial commutator tested against
the second derivative. Each summand is one of the three Leibniz terms. -/
def finiteWeightedSpatialCommutator (K : CollisionKernel 3) (w : ℝ)
    (ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}) (S₁ S₂ S₃ : Finset Λ)
    (F G J : Λ → S) : ℂ := by
  classical
  let a : SpatialDerivative := some (.inr ij)
  let i : SpatialDerivative := some (.inl ij.val.1)
  let j : SpatialDerivative := some (.inl ij.val.2)
  exact ∑ n ∈ S₁, ∑ m ∈ S₂ with n + m ∈ S₃,
    (weightedCollisionFourierTest K w (a.symbol n • F n) (G m) (a.symbol (n + m) • J (n + m)) +
      weightedCollisionFourierTest K w (i.symbol n • F n) (j.symbol m • G m)
        (a.symbol (n + m) • J (n + m)) +
      weightedCollisionFourierTest K w (j.symbol n • F n) (i.symbol m • G m)
        (a.symbol (n + m) • J (n + m)))

end KineticTheory.Boltzmann.AMSY
