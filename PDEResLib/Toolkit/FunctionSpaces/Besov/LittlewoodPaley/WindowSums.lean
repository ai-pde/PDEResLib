import PDEResLib.Toolkit.Calculus.Series.ShiftedSquareSums
import PDEResLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.Dyadic

/-!
# Weighted sums over dyadic windows

These bounds apply to finite subwindows, including windows intersected
with an independent truncation.
-/

open scoped ENNReal

namespace Besov.Cutoff

/-- Weighted square sums of short windows are controlled by weighted
square sums of the ordinary blocks. -/
theorem tsum_weight_mul_sum_window_sq_le (r : ℕ) (s : ℝ)
    (S : ℕ → Finset ℕ) (hS : ∀ i, S i ⊆ Finset.Icc (i - r) (i + r))
    (a : ℕ → ℝ≥0∞) :
    ∑' i, (weight s i * ∑ j ∈ S i, a j) ^ 2 ≤
      (ENNReal.ofReal ((2 : ℝ) ^ (|s| * r)) * ((2 * r + 1 : ℕ) : ℝ≥0∞)) ^ 2 *
        ∑' j, (weight s j * a j) ^ 2 := by
  let C := ENNReal.ofReal ((2 : ℝ) ^ (|s| * r))
  let b (j : ℕ) := weight s j * a j
  have hcard (i : ℕ) : (Finset.Icc (i - r) (i + r)).card ≤ 2 * r + 1 := by
    rw [Nat.card_Icc]
    omega
  have hb := ENNReal.tsum_sum_finite_windows_sq_le b S (fun j ↦ Finset.Icc (j - r) (j + r))
    (fun i ↦ (Finset.card_le_card (hS i)).trans (hcard i)) hcard fun i j h ↦ by
      have hh := Finset.mem_Icc.1 (hS i h)
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  calc
    _ ≤ ∑' i, (C * ∑ j ∈ S i, b j) ^ 2 := by
      refine tsum_le_tsum fun i ↦ pow_le_pow_left ?_ 2
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦
        (mul_le_mul_left (weight_le_of_mem_Icc (hS i hj)) _).trans_eq (mul_assoc _ _ _)
    _ = C ^ (2 : ℕ) * ∑' i, (∑ j ∈ S i, b j) ^ 2 := by
      simp_rw [mul_pow, ENNReal.tsum_mul_left]
    _ ≤ _ := by
      rw [mul_pow, pow_two (((2 * r + 1 : ℕ) : ℝ≥0∞)), mul_assoc]
      exact mul_le_mul_right hb _

end Besov.Cutoff
