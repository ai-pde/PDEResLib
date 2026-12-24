import Mathlib.MeasureTheory.Integral.Prod

/-!
# Products of `Lᵖ` functions of separate variables

For `f ∈ Lᵖ(μ)` and `g ∈ Lᵖ(ν)` with values in a normed field and `p < ∞`, the function
`(x, y) ↦ f x * g y` lies in `Lᵖ(μ × ν)`: its `p`-th power is the product of the `p`-th powers,
which is integrable by Tonelli (`MeasureTheory.Integrable.mul_prod`).

## Main results

* `MeasureTheory.MemLp.mul_prod`: `f ⊗ g ∈ Lᵖ(μ × ν)` for `f ∈ Lᵖ(μ)`, `g ∈ Lᵖ(ν)`, `p ≠ ∞`.
-/

open MeasureTheory
open scoped ENNReal

namespace PDEResLib

variable {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [NormedField 𝕜]

/-- **Tensor products in `Lᵖ`**: `(x, y) ↦ f x * g y` lies in `Lᵖ(μ × ν)` when `f ∈ Lᵖ(μ)` and
`g ∈ Lᵖ(ν)`, for `p ≠ ∞`. -/
theorem _root_.MeasureTheory.MemLp.mul_prod {p : ℝ≥0∞} (hp : p ≠ ∞) {f : α → 𝕜} {g : β → 𝕜}
    (hf : MemLp f p μ) (hg : MemLp g p ν) :
    MemLp (fun z : α × β => f z.1 * g z.2) p (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun z : α × β => f z.1 * g z.2) (μ.prod ν) :=
    hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff_aestronglyMeasurable.2 hm
  rw [← integrable_norm_rpow_iff hm hp0 hp]
  simp_rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact (hf.integrable_norm_rpow hp0 hp).mul_prod (hg.integrable_norm_rpow hp0 hp)

end PDEResLib
