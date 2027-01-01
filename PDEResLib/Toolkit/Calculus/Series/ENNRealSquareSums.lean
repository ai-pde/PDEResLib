import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Square sums in `ℝ≥0∞`

Three elementary facts about squares of sums of nonnegative extended reals, with no summability
hypotheses:

* `ENNReal.add_sq_le_two_mul` : `(a + b)² ≤ 2 (a² + b²)` (Mathlib's `add_sq_le` needs a strict
  ordered semiring, which `ℝ≥0∞` is not);
* `ENNReal.tsum_inv_two_pow_sq_le` : `∑_j (2^{-j})² ≤ 2`;
* `ENNReal.tsum_mul_sq_le` : **Cauchy–Schwarz for series**, `(∑ a_j b_j)² ≤ (∑ a_j²)(∑ b_j²)`,
  from Hölder's inequality for the counting measure.
-/

open MeasureTheory
open scoped ENNReal

namespace ENNReal

/-- `(a + b)² ≤ 2 (a² + b²)` in `ℝ≥0∞`. -/
theorem add_sq_le_two_mul (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) one_le_two
  norm_num at h
  exact h

/-- `∑_j (2^{-j})² ≤ 2`. -/
theorem tsum_inv_two_pow_sq_le : ∑' j : ℕ, (((2 : ℝ≥0∞) ^ j)⁻¹) ^ 2 ≤ 2 := by
  calc ∑' j : ℕ, (((2 : ℝ≥0∞) ^ j)⁻¹) ^ 2 ≤ ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j := by
        refine tsum_le_tsum fun j ↦ ?_
        rw [ENNReal.inv_pow, sq]
        exact mul_le_of_le_one_left' (pow_le_one₀ zero_le (ENNReal.inv_le_one.2 one_le_two))
    _ = 2 := ENNReal.tsum_geometric_two

/-- The square of `x ^ (1 / 2)` is `x`, for an extended nonnegative real `x`. -/
theorem rpow_half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  simpa using ENNReal.rpow_inv_natCast_pow two_ne_zero x

/-- **Cauchy–Schwarz for series** in `ℝ≥0∞`: `(∑ a_j b_j)² ≤ (∑ a_j²)(∑ b_j²)`. -/
theorem tsum_mul_sq_le (a b : ℕ → ℝ≥0∞) :
    (∑' j, a j * b j) ^ 2 ≤ (∑' j, a j ^ 2) * ∑' j, b j ^ 2 := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ℕ)
    Real.HolderConjugate.two_two
    (f := a) (g := b) (measurable_of_countable a).aemeasurable
    (measurable_of_countable b).aemeasurable
  simp only [lintegral_count, Pi.mul_apply, ENNReal.rpow_two] at h
  have h2 := pow_le_pow_left₀ zero_le h 2
  rwa [mul_pow, rpow_half_sq, rpow_half_sq] at h2

end ENNReal
