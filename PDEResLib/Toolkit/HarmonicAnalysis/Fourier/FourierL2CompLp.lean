import Mathlib.Analysis.Fourier.LpSpace
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Distribution.Tempered

/-!
# The `L²` Fourier transform commutes with pointwise continuous linear maps

Let `X` be a finite-dimensional real inner product space and `H`, `K` complex Hilbert spaces. A
continuous linear map `L : H →L[ℂ] K` acts pointwise on `L²(X; H)` by Mathlib's
`ContinuousLinearMap.compLp`. This file shows that this action commutes with Mathlib's Fourier
transform on `L²` (`MeasureTheory.Lp.fourierTransformₗᵢ`): `𝓕 (L ∘ f) = L ∘ 𝓕 f`.

## Main results

* `ContinuousLinearMap.toTemperedDistribution_compLp_apply`: as tempered distributions,
  `(L ∘ f)(ψ) = L (f(ψ))` for every Schwartz function `ψ`.
* `ContinuousLinearMap.fourier_compLp`: `𝓕 (L.compLp f) = L.compLp (𝓕 f)` in `L²(X; K)`.
* `ContinuousLinearMap.coeFn_fourier_compLp`: `𝓕 (L.compLp f) p = L (𝓕 f p)` for almost every
  `p`.

## Implementation notes

The identity is checked on tempered distributions, where the Fourier transform is the transpose
and `L` passes through the Bochner integral (`ContinuousLinearMap.integral_comp_comm`). The `L²`
and distributional Fourier transforms agree (`MeasureTheory.Lp.fourier_toTemperedDistribution_eq`)
and `L²` embeds injectively into tempered distributions
(`PDEResLib.injective_lp_toTemperedDistribution`).
-/

open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap

noncomputable section

namespace PDEResLib

variable {X H K : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [InnerProductSpace ℂ H] [InnerProductSpace ℂ K] in
/-- A continuous linear map applied pointwise to `f ∈ L²(X; H)` acts on the associated tempered
distribution by `(L ∘ f)(ψ) = L (f(ψ))`. -/
theorem _root_.ContinuousLinearMap.toTemperedDistribution_compLp_apply [NormedSpace ℂ K]
    [NormedSpace ℂ H]
    (L : H →L[ℂ] K)
    (f : Lp H 2 (volume : Measure X)) (ψ : 𝓢(X, ℂ)) :
    Lp.toTemperedDistribution (L.compLp f) ψ = L (Lp.toTemperedDistribution f ψ) := by
  rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  have hi : Integrable (fun x ↦ ψ x • f x) :=
    (memLp_one_iff_integrable.mp ((ψ.memLp 2 two_ne_zero volume).smul (Lp.memLp f)))
  change _ = (L.restrictScalars ℝ) (∫ x, ψ x • f x)
  rw [← (L.restrictScalars ℝ).integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLp f] with x hx
  rw [hx]
  exact (L.map_smul (ψ x) (f x)).symm

/-- The `L²` Fourier transform commutes with a continuous linear map applied pointwise:
`𝓕 (L ∘ f) = L ∘ 𝓕 f`. -/
theorem _root_.ContinuousLinearMap.fourier_compLp (L : H →L[ℂ] K)
    (f : Lp H 2 (volume : Measure X)) :
    (𝓕 (L.compLp f) : Lp K 2 (volume : Measure X)) = L.compLp (𝓕 f) := by
  apply injective_lp_toTemperedDistribution
  ext ψ
  change Lp.toTemperedDistribution (𝓕 (L.compLp f) : Lp K 2 (volume : Measure X)) ψ =
    Lp.toTemperedDistribution (L.compLp (𝓕 f : Lp H 2 (volume : Measure X))) ψ
  rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
    L.toTemperedDistribution_compLp_apply, L.toTemperedDistribution_compLp_apply,
    ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply]

/-- Pointwise form of `ContinuousLinearMap.fourier_compLp`: `𝓕 (L ∘ f) (p) = L (𝓕 f (p))` for
almost every `p`. -/
theorem _root_.ContinuousLinearMap.coeFn_fourier_compLp (L : H →L[ℂ] K)
    (f : Lp H 2 (volume : Measure X)) :
    ∀ᵐ p ∂(volume : Measure X), (𝓕 (L.compLp f) : Lp K 2 (volume : Measure X)) p =
      L ((𝓕 f : Lp H 2 (volume : Measure X)) p) := by
  rw [L.fourier_compLp]
  exact L.coeFn_compLp (𝓕 f : Lp H 2 (volume : Measure X))

end PDEResLib
