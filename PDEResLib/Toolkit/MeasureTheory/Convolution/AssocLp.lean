import PDEResLib.Toolkit.MeasureTheory.Convolution.YoungInterpolation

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

/-- For `k₂ ∈ L^r`, `f ∈ L^p` with `1/p + 1/r = 1`, the function `‖k₂‖ ⋆ ‖f‖` is essentially
bounded (Hölder's inequality). -/
theorem memLp_top_convolution_norm_of_conjugate {k₂ f : G → ℂ} {p r : ℝ≥0∞}
    (hpr : p⁻¹ + r⁻¹ = 1) (hk₂ : MemLp k₂ r μ) (hf : MemLp f p μ) :
    MemLp ((fun x => ‖k₂ x‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] fun x => ‖f x‖) ∞ μ := by
  have hp : 1 ≤ p := ENNReal.inv_le_one.mp (hpr ▸ le_self_add)
  have hr : 1 ≤ r := ENNReal.inv_le_one.mp (hpr ▸ le_add_self)
  exact memLp_convolution_bilin μ (ContinuousLinearMap.mul ℝ ℝ) hp hr
    (by rw [hpr, ENNReal.inv_top, add_zero]) hk₂.norm hf.norm

/-- The integrability condition of `convolution_assoc` for `k₁ ∈ L¹`, `k₂ ∈ L^r`, `f ∈ L^p`,
`1/p + 1/r = 1`: `‖k₁‖ ⋆ (‖k₂‖ ⋆ ‖f‖)` exists at every point. -/
theorem convolutionExistsAt_norm_convolution_norm {k₁ k₂ f : G → ℂ} {p r : ℝ≥0∞}
    (hpr : p⁻¹ + r⁻¹ = 1) (hk₁ : Integrable k₁ μ) (hk₂ : MemLp k₂ r μ) (hf : MemLp f p μ)
    (x₀ : G) :
    ConvolutionExistsAt (fun x => ‖k₁ x‖)
      ((fun x => ‖k₂ x‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] fun x => ‖f x‖) x₀
      (ContinuousLinearMap.mul ℝ ℝ) μ := by
  have hh := memLp_top_convolution_norm_of_conjugate μ hpr hk₂ hf
  have hh' := hh.comp_measurePreserving (Measure.measurePreserving_sub_left μ x₀)
  exact hk₁.norm.mul_of_top_left hh'

/-- **Associativity of the convolution** for `k₁ ∈ L¹`, `k₂ ∈ L^r`, `f ∈ L^p` with
`1/p + 1/r = 1` (`p, r ∈ [1, ∞]`): `((k₁ ⋆ k₂) ⋆ f)(x₀) = (k₁ ⋆ (k₂ ⋆ f))(x₀)` for every `x₀`,
with the `ℝ`-bilinear multiplication pairing. -/
theorem convolution_assoc_of_memLp {k₁ k₂ f : G → ℂ} {p r : ℝ≥0∞} (hpr : p⁻¹ + r⁻¹ = 1)
    (hk₁ : Integrable k₁ μ) (hk₂ : MemLp k₂ r μ) (hf : MemLp f p μ) (x₀ : G) :
    ((k₁ ⋆[ContinuousLinearMap.mul ℝ ℂ, μ] k₂) ⋆[ContinuousLinearMap.mul ℝ ℂ, μ] f) x₀ =
      (k₁ ⋆[ContinuousLinearMap.mul ℝ ℂ, μ]
        (k₂ ⋆[ContinuousLinearMap.mul ℝ ℂ, μ] f)) x₀ := by
  have hr : 1 ≤ r := ENNReal.inv_le_one.mp (hpr ▸ le_add_self)
  refine convolution_assoc (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.mul ℝ ℂ)
    (fun x y z => mul_assoc x y z) hk₁.1 hk₂.aestronglyMeasurable hf.aestronglyMeasurable ?_ ?_
    (convolutionExistsAt_norm_convolution_norm μ hpr hk₁ hk₂ hf x₀)
  · exact ae_convolutionExistsAt_bilin μ (ContinuousLinearMap.mul ℝ ℂ) (p := r) (r := 1) (q := r)
      hr le_rfl (by rw [inv_one, add_comm]) (memLp_one_iff_integrable.mpr hk₁) hk₂
  · exact Eventually.of_forall fun x =>
      convolutionExistsAt_bilin_of_conjugate μ (ContinuousLinearMap.mul ℝ ℝ) hpr hk₂.norm hf.norm x

/-- **Associativity of the convolution** for `k₁ ∈ L¹`, `k₂ ∈ L^r`, `f ∈ L^p` with
`1/p + 1/r = 1`, with Mathlib's `ℂ`-bilinear pairing `mul ℂ ℂ`. -/
theorem convolution_assoc_mulC_of_memLp {k₁ k₂ f : G → ℂ} {p r : ℝ≥0∞} (hpr : p⁻¹ + r⁻¹ = 1)
    (hk₁ : Integrable k₁ μ) (hk₂ : MemLp k₂ r μ) (hf : MemLp f p μ) :
    (k₁ ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] k₂) ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] f =
      k₁ ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] (k₂ ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] f) := by
  funext x₀
  rw [convolution_mulC_eq, convolution_mulC_eq, convolution_mulC_eq, convolution_mulC_eq]
  exact convolution_assoc_of_memLp μ hpr hk₁ hk₂ hf x₀

end YoungConvolution
