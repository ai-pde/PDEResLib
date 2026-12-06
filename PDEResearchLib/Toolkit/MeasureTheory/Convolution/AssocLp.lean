import PDEResearchLib.Toolkit.MeasureTheory.Convolution.YoungInterpolation
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities

/-!
# Associativity of the convolution `L¹ ⋆ L^{p'} ⋆ L^p`

Mathlib's `MeasureTheory.convolution_assoc` proves `(k₁ ⋆ k₂) ⋆ f = k₁ ⋆ (k₂ ⋆ f)` under
integrability side conditions. Here we discharge them in the situation that occurs when a
convolution operator with an integrable kernel is composed with a second convolution operator acting
on `L^p`: `k₁ ∈ L¹`, `k₂ ∈ L^{r}` and `f ∈ L^p` with `1/p + 1/r = 1` (Hölder-conjugate exponents,
`p, r ∈ [1, ∞]`). Then

* `k₁ ⋆ k₂` exists a.e. (Young, `L¹ ⋆ L^r ⊆ L^r`);
* `‖k₂‖ ⋆ ‖f‖` exists everywhere and is bounded (Hölder);
* `‖k₁‖ ⋆ (‖k₂‖ ⋆ ‖f‖)` exists everywhere (`L¹` times `L^∞`),

and `convolution_assoc_of_memLp` records the resulting identity at every point `x₀`, for
complex-valued functions and the pairings `mul ℝ ℂ` and `mul ℂ ℂ`.
-/

open MeasureTheory ENNReal Filter
open scoped Convolution

namespace YoungConvolution

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] (μ : Measure G) [μ.IsAddHaarMeasure]

/-- **Associativity of the convolution** for `k₁ ∈ L¹`, `k₂ ∈ L^r`, `f ∈ L^p` with
`1/p + 1/r = 1`, with Mathlib's `ℂ`-bilinear pairing `mul ℂ ℂ`. -/
theorem convolution_assoc_mulC_of_memLp {k₁ k₂ f : G → ℂ} {p r : ℝ≥0∞} (hpr : p⁻¹ + r⁻¹ = 1)
    (hk₁ : Integrable k₁ μ) (hk₂ : MemLp k₂ r μ) (hf : MemLp f p μ) :
    (k₁ ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] k₂) ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] f =
      k₁ ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] (k₂ ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] f) :=
  _root_.Library.YoungConvolution.convolution_assoc_mulC_of_memLp μ hpr hk₁ hk₂ hf

end YoungConvolution
