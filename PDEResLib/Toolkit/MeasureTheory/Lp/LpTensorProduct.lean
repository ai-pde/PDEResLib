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
    MemLp (fun z : α × β ↦ f z.1 * g z.2) p (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun z : α × β ↦ f z.1 * g z.2) (μ.prod ν) :=
    hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd
  rcases eq_or_ne p 0 with rfl | hp0
  · refine (memLp_exponent_zero hm).2 ?_
    have hsub : Function.support (fun z : α × β ↦ f z.1 * g z.2) ⊆
        Function.support f ×ˢ Function.support g := fun z hz ↦
      ⟨left_ne_zero_of_mul hz, right_ne_zero_of_mul hz⟩
    -- the product of the indicators of the supports is integrable
    set S := toMeasurable μ (Function.support f) with hS
    set T := toMeasurable ν (Function.support g) with hT
    have iS : Integrable (S.indicator fun _ ↦ (1 : ℝ)) μ :=
      (integrable_indicator_iff (measurableSet_toMeasurable _ _)).2 (integrableOn_const (by
        rw [measure_toMeasurable]
        exact ((memLp_exponent_zero hf.aestronglyMeasurable).1 hf).ne))
    have iT : Integrable (T.indicator fun _ ↦ (1 : ℝ)) ν :=
      (integrable_indicator_iff (measurableSet_toMeasurable _ _)).2 (integrableOn_const (by
        rw [measure_toMeasurable]
        exact ((memLp_exponent_zero hg.aestronglyMeasurable).1 hg).ne))
    refine (measure_mono fun z hz ↦ ?_).trans_lt
      ((iS.mul_prod iT).measure_norm_ge_lt_top one_pos)
    have h1 : z.1 ∈ S := subset_toMeasurable _ _ (hsub hz).1
    have h2 : z.2 ∈ T := subset_toMeasurable _ _ (hsub hz).2
    simp [h1, h2]
  rw [← integrable_norm_rpow_iff hm hp0 hp]
  simp_rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact (hf.integrable_norm_rpow hp0 hp).mul_prod (hg.integrable_norm_rpow hp0 hp)

end PDEResLib
