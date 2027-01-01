import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Mean.Basic

/-!
# The Poincaré–Wirtinger inequality on balls, with the scaling constant

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a
finite-dimensional real normed space and `1 ≤ p ≤ ∞`. There is `C ≥ 0` such that for every ball
`B = B(x₀, R)` of the norm of `E` and every `f ∈ W^{1,p}(B; F)`,
`‖f - ⨍_B f‖_{Lᵖ(B)} ≤ C R ‖Df‖_{Lᵖ(B)}`: the constant is independent of `x₀` and `R`.

## Main results

* `PDEResLib.exists_eLpNorm_sub_setAverage_le_ball`: the scaled Poincaré–Wirtinger inequality on
  balls.
* `PDEResLib.exists_eLpNorm_le_ball_of_setIntegral_eq_zero`: its mean-zero form
  `‖f‖_{Lᵖ(B)} ≤ C R ‖Df‖_{Lᵖ(B)}` for `∫_B f = 0`.

## Implementation notes

The inequality is the case of a ball, of diameter at most `2R`, of the inequality on bounded convex
sets with an explicit constant (`PDEResLib.exists_eLpNorm_sub_average_le`).
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Poincaré–Wirtinger inequality on balls, with the scaling constant**: for `1 ≤ p ≤ ∞` and `F`
finite-dimensional there is `C ≥ 0` such that for every ball `B = B(x₀, R)`, `R > 0`, and every
`f ∈ W^{1,p}(B; F)`, `‖f - ⨍_B f‖_{Lᵖ(B)} ≤ C R ‖Df‖_{Lᵖ(B)}`. -/
theorem exists_eLpNorm_sub_setAverage_le_ball :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x₀ : E) (R : ℝ), 0 < R → ∀ f : E → F,
      MemWkp μ ⟨ball x₀ R, isOpen_ball⟩ p 1 f →
      eLpNorm (fun x ↦ f x - ⨍ y in ball x₀ R, f y ∂μ) p (μ.restrict (ball x₀ R)) ≤
        ENNReal.ofReal (C * R) *
          eLpNorm (weakIteratedFDeriv μ ⟨ball x₀ R, isOpen_ball⟩ 1 f) p
            (μ.restrict (ball x₀ R)) := by
  rcases (finrank ℝ E).eq_zero_or_pos with hn | hn
  · have := finrank_zero_iff.1 hn
    refine ⟨0, le_rfl, fun x₀ R hR f _ ↦ ?_⟩
    have : IsFiniteMeasure (μ.restrict (ball x₀ R)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have h0 : μ.restrict (ball x₀ R) ≠ 0 := by simpa using (measure_ball_pos μ x₀ hR).ne'
    have : NeZero (μ.restrict (ball x₀ R)) := ⟨h0⟩
    have : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
    rw [this]
    simp
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_sub_average_le μ F hn
  have hn' : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set m := μ.real (ball (0 : E) 1)
  have hm : 0 < m := ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨C * 2 ^ finrank ℝ E * m ^ (-(1 - 1 / (finrank ℝ E : ℝ))), by positivity,
    fun x₀ R hR f hf ↦ ?_⟩
  have := h _ (convex_ball x₀ R) ⟨x₀, mem_ball_self hR⟩ (2 * R) (fun y hy z hz ↦ by
    rw [← dist_eq_norm]; linarith [dist_triangle_right y z x₀, mem_ball.1 hy, mem_ball.1 hz]) p
    Fact.out f hf
  rw [eLpNorm_weakFDeriv] at this
  refine this.trans_eq ?_
  congr 1
  change _ * μ (ball x₀ R) ^ _ = _
  rw [Measure.addHaar_ball_of_pos μ x₀ hR, ← ofReal_measureReal (measure_ball_lt_top (μ := μ)).ne,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) hm.le,
    ← Real.rpow_natCast R, ← Real.rpow_mul hR.le, mul_pow]
  congr 1
  have : (R : ℝ) ^ finrank ℝ E * R ^ ((finrank ℝ E : ℝ) * -(1 - 1 / (finrank ℝ E : ℝ))) = R := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR]
    convert Real.rpow_one R using 2
    field_simp
    ring
  linear_combination (C * 2 ^ finrank ℝ E * m ^ (-(1 - 1 / (finrank ℝ E : ℝ)))) * this

/-- **Poincaré inequality for mean-zero functions on balls**: for `1 ≤ p ≤ ∞` and `F`
finite-dimensional there is `C ≥ 0` such that for every ball `B = B(x₀, R)`, `R > 0`, and every
`f ∈ W^{1,p}(B; F)` with `∫_B f = 0`, `‖f‖_{Lᵖ(B)} ≤ C R ‖Df‖_{Lᵖ(B)}`. -/
theorem exists_eLpNorm_le_ball_of_setIntegral_eq_zero :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x₀ : E) (R : ℝ), 0 < R → ∀ f : E → F,
      MemWkp μ ⟨ball x₀ R, isOpen_ball⟩ p 1 f → ∫ x in ball x₀ R, f x ∂μ = 0 →
      eLpNorm f p (μ.restrict (ball x₀ R)) ≤
        ENNReal.ofReal (C * R) *
          eLpNorm (weakIteratedFDeriv μ ⟨ball x₀ R, isOpen_ball⟩ 1 f) p
            (μ.restrict (ball x₀ R)) := by
  obtain ⟨C, hC0, hC⟩ := exists_eLpNorm_sub_setAverage_le_ball (μ := μ) (F := F) (p := p)
  refine ⟨C, hC0, fun x₀ R hR f hf h0 ↦ ?_⟩
  have h := hC x₀ R hR f hf
  rw [setAverage_eq, h0, smul_zero] at h
  simpa using h

end PDEResLib
