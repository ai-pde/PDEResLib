import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Data.Int.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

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

/-- A two-sided geometric bound: if `g (k₀ - j) ≤ A r^j` and `g (k₀ + 1 + j) ≤ A s^j` for all
`j : ℕ`, then `∑' k : ℤ, g k ≤ A ((1 - r)⁻¹ + (1 - s)⁻¹)`. -/
theorem tsum_int_le_of_le {g : ℤ → ℝ≥0∞} {A r s : ℝ≥0∞} (k₀ : ℤ)
    (hneg : ∀ j : ℕ, g (k₀ - j) ≤ A * r ^ j) (hpos : ∀ j : ℕ, g (k₀ + 1 + j) ≤ A * s ^ j) :
    ∑' k : ℤ, g k ≤ A * ((1 - r)⁻¹ + (1 - s)⁻¹) := by
  have hshift : ∑' k : ℤ, g k = ∑' k : ℤ, g (k₀ + 1 + k) :=
    ((Equiv.addLeft (k₀ + 1)).tsum_eq g).symm
  rw [hshift, ← tsum_nat_add_neg_add_one (f := fun k : ℤ => g (k₀ + 1 + k)) ENNReal.summable]
  calc ∑' n : ℕ, (g (k₀ + 1 + (n : ℤ)) + g (k₀ + 1 + (-((n : ℤ) + 1))))
      ≤ ∑' n : ℕ, (A * s ^ n + A * r ^ n) := by
        refine ENNReal.tsum_le_tsum fun n => add_le_add (hpos n) ?_
        have : k₀ + 1 + (-((n : ℤ) + 1)) = k₀ - n := by ring
        rw [this]; exact hneg n
    _ = A * (1 - s)⁻¹ + A * (1 - r)⁻¹ := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          ENNReal.tsum_geometric]
    _ = A * ((1 - r)⁻¹ + (1 - s)⁻¹) := by ring

theorem ofReal_half : ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- `2^{km} ≤ ρ^{−m} 2^{−j}` for `k = k₀ − j`, `k₀ = ⌊log₂ ρ⁻¹⌋`, `m ≥ 1`. -/
theorem zpow_sub_mul_le {m : ℕ} (hm : 0 < m) {ρ : ℝ} (hρ : 0 < ρ) (j : ℕ) :
    (2 : ℝ) ^ ((Int.log 2 ρ⁻¹ - j) * m) ≤ 1 / ρ ^ m * (1 / 2) ^ j := by
  have h2 : (2 : ℝ) ^ Int.log 2 ρ⁻¹ ≤ ρ⁻¹ := Int.zpow_log_le_self one_lt_two (inv_pos.mpr hρ)
  have hpos : (0 : ℝ) < 2 ^ Int.log 2 ρ⁻¹ := zpow_pos two_pos _
  have e : (2 : ℝ) ^ ((Int.log 2 ρ⁻¹ - j) * m) =
      (2 ^ Int.log 2 ρ⁻¹) ^ m * (1 / 2 ^ (j * m)) := by
    rw [sub_mul, zpow_sub₀ two_ne_zero, zpow_mul, zpow_natCast, ← Nat.cast_mul, zpow_natCast,
      div_eq_mul_one_div]
  rw [e]
  have hA : ((2 : ℝ) ^ Int.log 2 ρ⁻¹) ^ m ≤ 1 / ρ ^ m := by
    rw [one_div, ← inv_pow]; exact pow_le_pow_left₀ hpos.le h2 m
  have hB : (1 : ℝ) / 2 ^ (j * m) ≤ (1 / 2) ^ j := by
    rw [one_div_pow, one_div, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by nlinarith))
  exact mul_le_mul hA hB (by positivity) (by positivity)

/-- `2^{km} (2^k ρ)^{−N} ≤ ρ^{−m} 2^{−j}` for `k = k₀ + 1 + j`, `k₀ = ⌊log₂ ρ⁻¹⌋`, `m < N`. -/
theorem zpow_div_zpow_mul_pow_le {m N : ℕ} (hmN : m < N) {ρ : ℝ} (hρ : 0 < ρ) (j : ℕ) :
    (2 : ℝ) ^ ((Int.log 2 ρ⁻¹ + 1 + j) * m) / (2 ^ (Int.log 2 ρ⁻¹ + 1 + j) * ρ) ^ N ≤
      1 / ρ ^ m * (1 / 2) ^ j := by
  set k₀ := Int.log 2 ρ⁻¹
  have h2 : ρ⁻¹ < (2 : ℝ) ^ (k₀ + 1) := Int.lt_zpow_succ_log_self one_lt_two ρ⁻¹
  set a : ℝ := (2 : ℝ) ^ (k₀ + 1) with ha
  have hapos : 0 < a := zpow_pos two_pos _
  have haρ : 1 < a * ρ := by
    have := mul_lt_mul_of_pos_right h2 hρ
    rwa [inv_mul_cancel₀ hρ.ne'] at this
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, N = m + p := ⟨N - m, by omega⟩
  have hp1 : 1 ≤ p := by omega
  have hb : (2 : ℝ) ^ (j : ℤ) = 2 ^ j := zpow_natCast 2 j
  have e1 : (2 : ℝ) ^ (k₀ + 1 + j) = a * 2 ^ j := by rw [zpow_add₀ two_ne_zero, hb]
  have e2 : (2 : ℝ) ^ ((k₀ + 1 + j) * m) = (a * 2 ^ j) ^ m := by
    rw [zpow_mul, zpow_natCast, e1]
  rw [e2, e1]
  have eq : (a * 2 ^ j) ^ m / (a * 2 ^ j * ρ) ^ (m + p) =
      1 / ρ ^ m * (1 / (a * ρ) ^ p) * (1 / ((2 : ℝ) ^ j) ^ p) := by
    field_simp
    ring
  rw [eq]
  have h1 : 1 / (a * ρ) ^ p ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ haρ.le
  have h2' : 1 / ((2 : ℝ) ^ j) ^ p ≤ (1 / 2) ^ j := by
    rw [one_div_pow, one_div, one_div, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by nlinarith))
  calc 1 / ρ ^ m * (1 / (a * ρ) ^ p) * (1 / ((2 : ℝ) ^ j) ^ p)
      ≤ 1 / ρ ^ m * 1 * (1 / 2) ^ j := by gcongr
    _ = 1 / ρ ^ m * (1 / 2) ^ j := by ring

/-- **Dyadic sum bound**: `∑_{k ∈ ℤ} 2^{km} / (1 + 2^k ρ)^N ≤ 4 ρ^{−m}` for `0 < m < N`, `ρ > 0`. -/
theorem tsum_zpow_mul_div_one_add_pow_le {m N : ℕ} (hm : 0 < m) (hmN : m < N) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (k * m) / (1 + 2 ^ k * ρ) ^ N) ≤
      ENNReal.ofReal (4 / ρ ^ m) := by
  have key := tsum_int_le_of_le (g := fun k : ℤ =>
      ENNReal.ofReal ((2 : ℝ) ^ (k * m) / (1 + 2 ^ k * ρ) ^ N))
    (A := ENNReal.ofReal (1 / ρ ^ m)) (r := 2⁻¹) (s := 2⁻¹) (Int.log 2 ρ⁻¹) ?_ ?_
  · refine key.trans (le_of_eq ?_)
    rw [ENNReal.one_sub_inv_two, inv_inv, ← two_mul, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  · intro j
    rw [← ofReal_half, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hden : (1 : ℝ) ≤ (1 + 2 ^ (Int.log 2 ρ⁻¹ - j) * ρ) ^ N :=
      one_le_pow₀ (by have := zpow_pos (two_pos (α := ℝ)) (Int.log 2 ρ⁻¹ - j); nlinarith)
    calc (2 : ℝ) ^ ((Int.log 2 ρ⁻¹ - j) * m) / (1 + 2 ^ (Int.log 2 ρ⁻¹ - j) * ρ) ^ N
        ≤ (2 : ℝ) ^ ((Int.log 2 ρ⁻¹ - j) * m) / 1 := by gcongr
      _ = (2 : ℝ) ^ ((Int.log 2 ρ⁻¹ - j) * m) := div_one _
      _ ≤ 1 / ρ ^ m * (1 / 2) ^ j := zpow_sub_mul_le hm hρ j
  · intro j
    rw [← ofReal_half, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk : (0 : ℝ) < 2 ^ (Int.log 2 ρ⁻¹ + 1 + j) * ρ := by positivity
    calc (2 : ℝ) ^ ((Int.log 2 ρ⁻¹ + 1 + j) * m) / (1 + 2 ^ (Int.log 2 ρ⁻¹ + 1 + j) * ρ) ^ N
        ≤ (2 : ℝ) ^ ((Int.log 2 ρ⁻¹ + 1 + j) * m) / (2 ^ (Int.log 2 ρ⁻¹ + 1 + j) * ρ) ^ N := by
          gcongr
          · linarith
      _ ≤ 1 / ρ ^ m * (1 / 2) ^ j := zpow_div_zpow_mul_pow_le hmN hρ j

/-- A one-sided geometric frequency-gap sum is bounded on two square-summable
sequences, uniformly in both finite summation cutoffs. -/
theorem sum_range_pow_mul_sum_range_abs_mul_add_le
    (a b : ℕ → ℝ) (ha : Summable (fun j => a j ^ 2)) (hb : Summable (fun j => b j ^ 2))
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (M N : ℕ) :
    ∑ k ∈ Finset.range M, q ^ k * ∑ j ∈ Finset.range N, |a j * b (j + k)| ≤
      (1 - q)⁻¹ * (Real.sqrt (∑' j, a j ^ 2) * Real.sqrt (∑' j, b j ^ 2)) := by
  let A := Real.sqrt (∑' j, a j ^ 2)
  let B := Real.sqrt (∑' j, b j ^ 2)
  have hinner (k : ℕ) : ∑ j ∈ Finset.range N, |a j * b (j + k)| ≤ A * B := by
    have hbshift : ∑ j ∈ Finset.range N, b (j + k) ^ 2 ≤ ∑' j, b j ^ 2 := by
      rw [← Finset.sum_image (s := Finset.range N) (f := fun j => b j ^ 2) (g := fun j => j + k)
        (fun _ _ _ _ he => Nat.add_right_cancel he)]
      exact hb.sum_le_tsum _ (fun _ _ => sq_nonneg _)
    simp_rw [abs_mul]
    refine (Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N)
      (fun j => |a j|) (fun j => |b (j + k)|)).trans ?_
    simp only [sq_abs]
    exact mul_le_mul (Real.sqrt_le_sqrt (ha.sum_le_tsum _ (fun _ _ => sq_nonneg _)))
      (Real.sqrt_le_sqrt hbshift) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ k ∈ Finset.range M, q ^ k * (A * B) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hinner k) (pow_nonneg hq _)
    _ = (∑ k ∈ Finset.range M, q ^ k) * (A * B) := (Finset.sum_mul ..).symm
    _ ≤ _ := by
      have hgeo : ∑ k ∈ Finset.range M, q ^ k ≤ (1 - q)⁻¹ := by
        rw [← tsum_geometric_of_lt_one hq hq₁]
        exact (summable_geometric_of_lt_one hq hq₁).sum_le_tsum _ (fun _ _ => pow_nonneg hq _)
      exact mul_le_mul_of_nonneg_right hgeo (by dsimp [A, B]; positivity)

end DyadicSums
