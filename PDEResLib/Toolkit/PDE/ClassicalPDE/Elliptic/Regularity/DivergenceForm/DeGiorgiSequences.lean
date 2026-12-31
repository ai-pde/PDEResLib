import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The radii and levels of De Giorgi's iteration

De Giorgi's local boundedness argument for weak subsolutions of `−div(A∇u) = 0` on `B₁` uses
the shrinking radii `ρ_n = ½(1 + 2⁻ⁿ)` (from `ρ_0 = 1` down to `1/2`) and the increasing levels
`k_n = M(1 − 2⁻ⁿ)` (from `k_0 = 0` up to `M`). This file records these sequences and their
elementary properties:

* `DeGiorgi.radius_zero`, `DeGiorgi.level_zero`, `DeGiorgi.half_lt_radius`,
  `DeGiorgi.radius_le_one`, `DeGiorgi.radius_pos`;
* `DeGiorgi.radius_succ_lt` and `DeGiorgi.radius_sub_succ`: `ρ_n − ρ_{n+1} = 2^{−n−2}`;
* `DeGiorgi.level_succ_sub`: `k_{n+1} − k_n = M 2^{−n−1}`; `DeGiorgi.level_le_succ`,
  `DeGiorgi.level_le`;
* `DeGiorgi.inv_sq_radius_sub_succ`: `(ρ_n − ρ_{n+1})⁻² = 16 · 4ⁿ`,
  `DeGiorgi.inv_sq_level_succ_sub`: `(k_{n+1} − k_n)⁻² = 4 · 4ⁿ / M²`.
-/

namespace DeGiorgi

/-- The radii `ρ_n = ½(1 + 2⁻ⁿ)`. -/
noncomputable def radius (n : ℕ) : ℝ := 1 / 2 * (1 + (1 / 2 : ℝ) ^ n)

/-- The levels `k_n = M(1 − 2⁻ⁿ)`. -/
noncomputable def level (M : ℝ) (n : ℕ) : ℝ := M * (1 - (1 / 2 : ℝ) ^ n)

/-- The first radius is `1`. -/
theorem radius_zero : radius 0 = 1 := by simp [radius]; norm_num

/-- The first level is `0`. -/
theorem level_zero (M : ℝ) : level M 0 = 0 := by simp [level]

/-- The powers of `1/2` are positive. -/
theorem half_pow_pos (n : ℕ) : 0 < (1 / 2 : ℝ) ^ n := by positivity

/-- The powers of `1/2` are at most `1`. -/
theorem half_pow_le_one (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

/-- Every radius is larger than `1/2`. -/
theorem half_lt_radius (n : ℕ) : 1 / 2 < radius n := by
  unfold radius; have := half_pow_pos n; linarith

/-- Every radius is positive. -/
theorem radius_pos (n : ℕ) : 0 < radius n := by linarith [half_lt_radius n]

/-- Every radius is at most `1`. -/
theorem radius_le_one (n : ℕ) : radius n ≤ 1 := by
  unfold radius; have := half_pow_le_one n; linarith

/-- The radii decrease strictly. -/
theorem radius_succ_lt (n : ℕ) : radius (n + 1) < radius n := by
  unfold radius
  have h : (1 / 2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ n :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self n)
  linarith

/-- Consecutive radii differ by `2^{-(n+2)}`. -/
theorem radius_sub_succ (n : ℕ) : radius n - radius (n + 1) = (1 / 2 : ℝ) ^ (n + 2) := by
  unfold radius; ring

/-- Consecutive levels differ by `M 2^{-(n+1)}`. -/
theorem level_succ_sub (M : ℝ) (n : ℕ) : level M (n + 1) - level M n =
    M * (1 / 2 : ℝ) ^ (n + 1) := by
  unfold level; ring

/-- The levels increase when `M ≥ 0`. -/
theorem level_le_succ {M : ℝ} (hM : 0 ≤ M) (n : ℕ) : level M n ≤ level M (n + 1) := by
  have h := level_succ_sub M n
  have : 0 ≤ M * (1 / 2 : ℝ) ^ (n + 1) := by positivity
  linarith

/-- The levels increase strictly when `M > 0`. -/
theorem level_lt_succ {M : ℝ} (hM : 0 < M) (n : ℕ) : level M n < level M (n + 1) := by
  have h := level_succ_sub M n
  have : 0 < M * (1 / 2 : ℝ) ^ (n + 1) := by positivity
  linarith

/-- Every level is at most `M`. -/
theorem level_le {M : ℝ} (hM : 0 ≤ M) (n : ℕ) : level M n ≤ M := by
  unfold level
  have := half_pow_pos n
  nlinarith

/-- Every level is nonnegative. -/
theorem level_nonneg {M : ℝ} (hM : 0 ≤ M) (n : ℕ) : 0 ≤ level M n := by
  unfold level
  have := half_pow_le_one n
  nlinarith

/-- `(ρ_n − ρ_{n+1})⁻² = 16 · 4ⁿ`. -/
theorem inv_sq_radius_sub_succ (n : ℕ) : 1 / (radius n - radius (n + 1)) ^ 2 = 16 * 4 ^ n := by
  rw [radius_sub_succ]
  have h : ((1 / 2 : ℝ) ^ (n + 2)) ^ 2 = 1 / (16 * 4 ^ n) := by
    rw [← pow_mul, one_div_pow]
    congr 1
    rw [show (n + 2) * 2 = 2 * n + 4 by ring, pow_add, pow_mul]; norm_num; ring
  rw [h, one_div_one_div]

/-- `(k_{n+1} − k_n)⁻² = 4 · 4ⁿ / M²`. -/
theorem inv_sq_level_succ_sub {M : ℝ} (hM : M ≠ 0) (n : ℕ) :
    1 / (level M (n + 1) - level M n) ^ 2 = 4 * 4 ^ n / M ^ 2 := by
  rw [level_succ_sub, mul_pow]
  have h : ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 = 1 / (4 * 4 ^ n) := by
    rw [← pow_mul, one_div_pow]
    congr 1
    rw [show (n + 1) * 2 = 2 * n + 2 by ring, pow_add, pow_mul]; norm_num; ring
  rw [h]
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  field_simp

end DeGiorgi
