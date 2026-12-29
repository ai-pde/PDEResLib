import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# The square root as a power series

In a real Banach algebra the binomial series defines `√(1 − x)` for `‖x‖ < 1`. This square root is
a smooth function of `x`, and it is self-adjoint if `x` is self-adjoint.

## Main definitions

* `sqrtOneSub x`: the sum `∑ₙ (½ choose n) (−x)ⁿ`.

## Main results

* `sqrtOneSub_mul_self`: **the square of `√(1 − x)`** is `1 − x`.
* `contDiffOn_sqrtOneSub`: `√(1 − x)` is smooth on the unit ball.
* `IsSelfAdjoint.sqrtOneSub`: `√(1 − x)` is self-adjoint if `x` is self-adjoint.

## Implementation notes

The algebra need not be commutative. The value of `sqrtOneSub x` has no meaning if the series
diverges.
-/

open scoped ContDiff

noncomputable section

namespace PDEResLib

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The square root `√(1 − x) = ∑ₙ (½ choose n) (−x)ⁿ` in a normed algebra, for `‖x‖ < 1`. -/
def sqrtOneSub (x : A) : A := ∑' n : ℕ, Ring.choose (1 / 2 : ℝ) n • (-x) ^ n

/-- The binomial series converges absolutely for `‖x‖ < 1`. -/
theorem summable_norm_choose_half_smul_pow {x : A} (hx : ‖x‖ < 1) :
    Summable fun n : ℕ ↦ ‖Ring.choose (1 / 2 : ℝ) n • (-x) ^ n‖ := by
  have h1 : Summable fun n : ℕ ↦ ‖binomialSeries ℝ (1 / 2 : ℝ) n‖ * ‖x‖ ^ n := by
    refine FormalMultilinearSeries.summable_norm_mul_pow (r := ‖x‖₊) _ ?_
    refine lt_of_lt_of_le ?_ binomialSeries_radius_ge_one
    exact_mod_cast hx
  refine Summable.of_norm_bounded_eventually_nat h1 ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  rw [norm_norm, norm_smul, binomialSeries, FormalMultilinearSeries.ofScalars_norm]
  refine mul_le_mul_of_nonneg_left ((norm_pow_le' _ hn).trans_eq ?_) (norm_nonneg _)
  rw [norm_neg]

variable [CompleteSpace A]

/-- **The square of `√(1 − x)`** is `1 − x` for `‖x‖ < 1`. -/
theorem sqrtOneSub_mul_self {x : A} (hx : ‖x‖ < 1) : sqrtOneSub x * sqrtOneSub x = 1 - x := by
  have h := summable_norm_choose_half_smul_pow hx
  rw [sqrtOneSub, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h h]
  have h1 (n : ℕ) : ∑ k ∈ Finset.antidiagonal n, Ring.choose (1 / 2 : ℝ) k.1 • (-x) ^ k.1
      * Ring.choose (1 / 2 : ℝ) k.2 • (-x) ^ k.2 = (Nat.choose 1 n : ℝ) • (-x) ^ n := by
    have h2 := Ring.add_choose_eq (r := (1 / 2 : ℝ)) (s := 1 / 2) n (Commute.all _ _)
    rw [add_halves, ← Nat.cast_one, Ring.choose_natCast] at h2
    rw [h2, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.1 hk, Nat.cast_one]
  simp only [h1]
  rw [tsum_eq_sum (s := Finset.range 2) fun n hn ↦ ?_]
  · simp [Finset.sum_range_succ, sub_eq_add_neg]
  · rw [Nat.choose_eq_zero_of_lt (by simpa using hn), Nat.cast_zero, zero_smul]

/-- The function `√(1 − x)` is smooth on the unit ball. -/
theorem contDiffOn_sqrtOneSub : ContDiffOn ℝ ∞ (sqrtOneSub : A → A) (Metric.ball 0 1) := by
  let p := binomialSeries A (1 / 2 : ℝ)
  have hr : 1 ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ p.le_radius_of_summable_norm ?_
    have h1 : Summable fun n : ℕ ↦ ‖binomialSeries ℝ (1 / 2 : ℝ) n‖ * (r : ℝ) ^ n :=
      FormalMultilinearSeries.summable_norm_mul_pow _ (hr.trans_le binomialSeries_radius_ge_one)
    refine Summable.of_norm_bounded_eventually_nat h1 ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    rw [Real.norm_of_nonneg (by positivity), binomialSeries, FormalMultilinearSeries.ofScalars_norm]
    exact mul_le_mul_of_nonneg_right (FormalMultilinearSeries.ofScalars_norm_le A _ n hn)
      (by positivity)
  have h2 : ContDiffOn ℝ ∞ p.sum (Metric.eball 0 p.radius) :=
    (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)).analyticOnNhd.contDiffOn
      Metric.isOpen_eball.uniqueDiffOn
  have h3 : (sqrtOneSub : A → A) = p.sum ∘ fun x ↦ -x := by
    ext x
    exact (FormalMultilinearSeries.ofScalars_sum_eq _ _).symm
  rw [h3]
  refine h2.comp contDiff_neg.contDiffOn fun x hx ↦ ?_
  rw [mem_eball_zero_iff, eNorm_neg]
  refine lt_of_lt_of_le ?_ hr
  rw [mem_ball_zero_iff] at hx
  rw [eNorm_eq_nnNorm]
  exact_mod_cast hx

omit [CompleteSpace A] in
/-- The square root of a self-adjoint element is self-adjoint. -/
theorem _root_.IsSelfAdjoint.sqrtOneSub [StarRing A] [ContinuousStar A] [StarModule ℝ A] {x : A}
    (hx : IsSelfAdjoint x) : IsSelfAdjoint (sqrtOneSub x) := by
  rw [isSelfAdjoint_iff, PDEResLib.sqrtOneSub, tsum_star]
  exact tsum_congr fun n ↦ IsSelfAdjoint.star_eq <|
    (IsSelfAdjoint.all (Ring.choose (1 / 2 : ℝ) n)).smul (hx.neg.pow n)

end PDEResLib
