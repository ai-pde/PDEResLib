import PDEResearchLib.Toolkit.Calculus.Series.ShiftedSquareSums
import PDEResearchLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.Dyadic

/-!
# Weighted sums over dyadic windows

These bounds apply to finite subwindows, including windows intersected
with an independent truncation.
-/

open scoped ENNReal

namespace Besov.Cutoff

/-- A weight at the center of a window differs from a weight in the window
by at most the dyadic scale of its radius. -/
theorem weight_le_of_mem_Icc {s : ℝ} {r i j : ℕ} (hj : j ∈ Finset.Icc (i - r) (i + r)) :
    weight s i ≤ ENNReal.ofReal ((2 : ℝ) ^ (|s| * r)) * weight s j := by
  have hj₁ : (i : ℝ) ≤ j + r := by
    exact_mod_cast (show i ≤ j + r by have := (Finset.mem_Icc.mp hj).1; omega)
  have hj₂ : (j : ℝ) ≤ i + r := by exact_mod_cast (Finset.mem_Icc.mp hj).2
  have habs : |(i : ℝ) - j| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff : s * i - s * j ≤ |s| * r := by
    calc
      _ = s * ((i : ℝ) - j) := by ring
      _ ≤ |s * ((i : ℝ) - j)| := le_abs_self _
      _ = |s| * |(i : ℝ) - j| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left habs (abs_nonneg s)
  rw [weight, weight, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))

/-- Weighted square sums of short windows are controlled by weighted
square sums of the ordinary blocks. -/
theorem tsum_weight_mul_sum_window_sq_le (r : ℕ) (s : ℝ)
    (S : ℕ → Finset ℕ) (hS : ∀ i, S i ⊆ Finset.Icc (i - r) (i + r))
    (a : ℕ → ℝ≥0∞) :
    ∑' i, (weight s i * ∑ j ∈ S i, a j) ^ 2 ≤
      (ENNReal.ofReal ((2 : ℝ) ^ (|s| * r)) * ((2 * r + 1 : ℕ) : ℝ≥0∞)) ^ 2 *
        ∑' j, (weight s j * a j) ^ 2 := by
  let W (i : ℕ) := Finset.Icc (i - r) (i + r)
  let C := ENNReal.ofReal ((2 : ℝ) ^ (|s| * r))
  let b (j : ℕ) := weight s j * a j
  have hcard (i : ℕ) : (W i).card ≤ 2 * r + 1 := by
    dsimp only [W]
    rw [Nat.card_Icc]
    omega
  have hsym (i j : ℕ) (h : j ∈ S i) : i ∈ W j := by
    have hh := Finset.mem_Icc.1 (hS i h)
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hb := ENNReal.tsum_sum_finite_windows_sq_le b S W
    (fun i => (Finset.card_le_card (hS i)).trans (hcard i)) hcard hsym
  calc
    _ ≤ ∑' i, (C * ∑ j ∈ S i, b j) ^ 2 := by
      refine ENNReal.tsum_le_tsum fun i => ENNReal.pow_le_pow_left ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by
        dsimp only [b]
        rw [← mul_assoc]
        exact mul_le_mul_left (weight_le_of_mem_Icc (hS i hj)) _
    _ = C ^ (2 : ℕ) * ∑' i, (∑ j ∈ S i, b j) ^ 2 := by
      simp_rw [mul_pow, ENNReal.tsum_mul_left]
    _ ≤ _ := by
      rw [mul_pow, pow_two (((2 * r + 1 : ℕ) : ℝ≥0∞)), mul_assoc]
      exact mul_le_mul_right hb _

end Besov.Cutoff
