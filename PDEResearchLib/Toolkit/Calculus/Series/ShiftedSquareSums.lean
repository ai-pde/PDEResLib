import Mathlib.Analysis.MeanInequalities
import PDEResearchLib.Toolkit.Calculus.Series.ENNRealSquareSums

/-!
# Summing products of shifted square-summable sequences

The coefficients may be a finite window or a geometric gap factor.
-/

open scoped ENNReal

namespace ENNReal

/-- If `x ^ 2 ≤ A * y ^ 2`, then `x` is bounded above by `A ^ (1 / 2 : ℝ) * y`. -/
theorem le_rpow_half_mul_of_sq_le {x A y : ℝ≥0∞} (h : x ^ 2 ≤ A * y ^ 2) :
    x ≤ A ^ (1 / 2 : ℝ) * y := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h.trans_eq ?_)
  rw [mul_pow]
  have ha : (A ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = A := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [ha]


/-- A weighted sum of one-sided shifts is bounded by the mass of the weights
and the square sums of the two sequences. -/
theorem tsum_weighted_shift_mul_sq_le (a b c : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, c k * ∑' j : ℕ, a j * b (j + k)) ^ 2 ≤
      (∑' k, c k) ^ 2 * ((∑' j, a j ^ 2) * ∑' j, b j ^ 2) := by
  let P := (∑' j, a j ^ 2) * ∑' j, b j ^ 2
  have hshift (k : ℕ) : (∑' j, a j * b (j + k)) ≤ P ^ (1 / 2 : ℝ) := by
    have hb := tsum_comp_le_tsum_of_injective
      (f := fun j : ℕ => j + k) (fun _ _ h => Nat.add_right_cancel h) (fun j => b j ^ 2)
    have hd := (tsum_mul_sq_le a (fun j => b (j + k))).trans (mul_le_mul_right hb _)
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (hd.trans_eq ?_)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num [P]
  calc
    _ ≤ (∑' k, c k * P ^ (1 / 2 : ℝ)) ^ 2 :=
      ENNReal.pow_le_pow_left (ENNReal.tsum_le_tsum fun k => mul_le_mul_right (hshift k) _)
    _ = _ := by
      rw [ENNReal.tsum_mul_right, mul_pow]
      have hP : (P ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = P := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      rw [hP]

/-- The square sum of finite window sums is controlled by the maximum
window size and the maximum number of windows containing a fixed index. -/
theorem tsum_sum_finite_windows_sq_le (a : ℕ → ℝ≥0∞) (S T : ℕ → Finset ℕ)
    {M N : ℕ} (hS : ∀ i, (S i).card ≤ M) (hT : ∀ j, (T j).card ≤ N)
    (hmem : ∀ i j, j ∈ S i → i ∈ T j) :
    ∑' i, (∑ j ∈ S i, a j) ^ 2 ≤ (M : ℝ≥0∞) * N * ∑' j, a j ^ 2 := by
  classical
  have hrow (i : ℕ) : (∑ j ∈ S i, a j) ^ 2 ≤ (M : ℝ≥0∞) * ∑ j ∈ S i, a j ^ 2 := by
    have h := ENNReal.rpow_sum_le_const_mul_sum_rpow (S i) a (p := 2) one_le_two
    norm_num [ENNReal.rpow_two] at h
    exact h.trans (mul_le_mul_left (by exact_mod_cast hS i) _)
  have hcol (j : ℕ) :
      ∑' i, (if j ∈ S i then a j ^ 2 else 0) ≤ (N : ℝ≥0∞) * a j ^ 2 := by
    rw [tsum_eq_sum (s := T j) fun i hi => if_neg (fun hj => hi (hmem i j hj))]
    calc
      _ ≤ ∑ i ∈ T j, a j ^ 2 := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
      _ = ((T j).card : ℝ≥0∞) * a j ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_left (by exact_mod_cast hT j) _
  have he (i : ℕ) :
      (∑ j ∈ S i, a j ^ 2) = ∑' j, (if j ∈ S i then a j ^ 2 else 0) := by
    rw [tsum_eq_sum (s := S i) fun j hj => if_neg hj]
    exact Finset.sum_congr rfl fun j hj => (if_pos hj).symm
  calc
    _ ≤ ∑' i, (M : ℝ≥0∞) * ∑ j ∈ S i, a j ^ 2 := ENNReal.tsum_le_tsum hrow
    _ = (M : ℝ≥0∞) * ∑' j, ∑' i, (if j ∈ S i then a j ^ 2 else 0) := by
      simp_rw [he, ENNReal.tsum_mul_left]
      rw [← ENNReal.tsum_prod, ← ENNReal.tsum_prod]
      exact congrArg _ ((Equiv.prodComm ℕ ℕ).tsum_eq _).symm
    _ ≤ _ := by
      have hn : (∑' j, (N : ℝ≥0∞) * a j ^ 2) = (N : ℝ≥0∞) * ∑' j, a j ^ 2 :=
        ENNReal.tsum_mul_left
      rw [mul_assoc, ← hn]
      exact mul_le_mul_right (ENNReal.tsum_le_tsum hcol) _

end ENNReal
