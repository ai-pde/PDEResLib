import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Data.Int.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.Ref.FourierRef

/-!
# Two-sided dyadic geometric sums

Sums over `k ∈ ℤ` of terms decaying geometrically on both sides of a threshold `k₀`
(`tsum_int_le_of_le`), and the standard dyadic estimate behind Littlewood–Paley kernel bounds:
for `0 < m < N` and `ρ > 0`,

  `∑_{k ∈ ℤ} 2^{km} / (1 + 2^k ρ)^N ≤ 4 ρ^{−m}`   (`tsum_zpow_mul_div_one_add_pow_le`).

The threshold is `k₀ = ⌊log₂ ρ⁻¹⌋` (`Int.log 2 ρ⁻¹`): for `k ≤ k₀` the term is at most
`2^{km} ≤ ρ^{−m} 2^{−(k₀−k)m}`, for `k > k₀` at most
`2^{km} (2^k ρ)^{−N} ≤ ρ^{−m} 2^{−(k−k₀−1)(N−m)}`.
Everything is stated in `ℝ≥0∞`, where all sums converge.
-/

open scoped ENNReal

namespace DyadicSums

/-- The sum of the increasing powers of a dyadic scale, with real exponent. -/
theorem sum_range_pow_rpow_le {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((2 : ℝ) ^ j) ^ a ≤
      ((2 : ℝ) ^ n) ^ a / ((2 : ℝ) ^ a - 1) := by
  have h : 1 < (2 : ℝ) ^ a := Real.one_lt_rpow (by norm_num) ha
  have hpow (j : ℕ) : ((2 : ℝ) ^ j) ^ a = ((2 : ℝ) ^ a) ^ j := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (j : ℝ) a, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  simp_rw [hpow]
  rw [geom_sum_eq h.ne' n]
  exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_nonneg.mpr h.le)

/-- A finite dyadic telescoping estimate with a geometrically bounded remainder. -/
theorem norm_zero_le_dyadic_of_norm_sub_le {F : Type*} [SeminormedAddCommGroup F]
    (f : ℕ → F) (n : ℕ) {b m C D : ℝ} (hbm : b < m) (hC : 0 ≤ C)
    (hstep : ∀ j ∈ Finset.range n, ‖f j - f (j + 1)‖ ≤
      C * ((2 : ℝ) ^ n) ^ (-m) * ((2 : ℝ) ^ j) ^ (m - b))
    (hend : ‖f n‖ ≤ D * ((2 : ℝ) ^ n) ^ (-b)) :
    ‖f 0‖ ≤ (C / ((2 : ℝ) ^ (m - b) - 1) + D) * ((2 : ℝ) ^ n) ^ (-b) := by
  have hn : 0 < (2 : ℝ) ^ n := pow_pos two_pos _
  have hsum : ∑ j ∈ Finset.range n, (f j - f (j + 1)) = f 0 - f n := by
    rw [Finset.sum_range_sub']
  calc
    ‖f 0‖ = ‖(∑ j ∈ Finset.range n, (f j - f (j + 1))) + f n‖ := by
      rw [hsum, sub_add_cancel]
    _ ≤ (∑ j ∈ Finset.range n, ‖f j - f (j + 1)‖) + ‖f n‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
    _ ≤ C * ((2 : ℝ) ^ n) ^ (-m) * (∑ j ∈ Finset.range n, ((2 : ℝ) ^ j) ^ (m - b)) +
        D * ((2 : ℝ) ^ n) ^ (-b) := by
      rw [Finset.mul_sum]
      exact add_le_add (Finset.sum_le_sum hstep) hend
    _ ≤ C * ((2 : ℝ) ^ n) ^ (-m) *
        (((2 : ℝ) ^ n) ^ (m - b) / ((2 : ℝ) ^ (m - b) - 1)) +
        D * ((2 : ℝ) ^ n) ^ (-b) :=
      add_le_add (mul_le_mul_of_nonneg_left (sum_range_pow_rpow_le (sub_pos.mpr hbm) n)
        (mul_nonneg hC (Real.rpow_nonneg hn.le _))) le_rfl
    _ = _ := by
      rw [show C * ((2 : ℝ) ^ n) ^ (-m) *
          (((2 : ℝ) ^ n) ^ (m - b) / ((2 : ℝ) ^ (m - b) - 1)) =
          (C / ((2 : ℝ) ^ (m - b) - 1)) * (((2 : ℝ) ^ n) ^ (-m) * ((2 : ℝ) ^ n) ^ (m - b))
        by ring, ← Real.rpow_add hn, show -m + (m - b) = -b by ring, add_mul]

/-- A uniform bound and bounds at dyadic lower thresholds imply an
inhomogeneous real-power bound. -/
theorem le_mul_one_add_rpow_of_le_dyadic {x b C D y : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hy : y ≤ D)
    (hdyadic : ∀ n : ℕ, (2 : ℝ) ^ n ≤ x → y ≤ C * ((2 : ℝ) ^ n) ^ (-b)) :
    y ≤ ((C + D) * (4 : ℝ) ^ b) * (1 + x) ^ (-b) := by
  have hpos : 0 < 1 + x := by positivity
  have hscale {s : ℝ} (hs : 0 < s) (hxs : 1 + x ≤ 4 * s) :
      s ^ (-b) ≤ (4 : ℝ) ^ b * (1 + x) ^ (-b) := by
    have h := Real.rpow_le_rpow_of_nonpos hpos hxs (neg_nonpos.mpr hb)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hs.le,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)] at h
    rw [mul_comm _ (s ^ (-b)), ← div_eq_mul_inv] at h
    simpa only [mul_comm] using
      (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) b)).1 h
  have hsum : 0 ≤ C + D := add_nonneg hC hD
  rw [mul_assoc]
  by_cases hlarge : 1 ≤ x
  · obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hlarge (by norm_num : (1 : ℝ) < 2)
    have hN : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hxs : 1 + x ≤ 4 * (2 : ℝ) ^ n := by rw [pow_succ] at hn'; linarith
    exact (hdyadic n hn).trans (mul_le_mul (le_add_of_nonneg_right hD)
      (hscale (pow_pos two_pos _) hxs) (Real.rpow_nonneg (by positivity) _) hsum)
  · have h := hscale (s := 1) zero_lt_one (by linarith)
    rw [Real.one_rpow] at h
    exact hy.trans (by nlinarith [mul_nonneg hsum (sub_nonneg.mpr h)])

end DyadicSums
