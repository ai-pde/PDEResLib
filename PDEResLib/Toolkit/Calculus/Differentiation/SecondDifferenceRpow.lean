import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The symmetric second difference of `|·|^b`, `0 < b ≤ 1`

For `0 < b ≤ 1` and vectors `y, h` of a real normed space,

  `‖y + h‖^b + ‖y − h‖^b − 2 ‖y‖^b ≥ −(2 − 2^b) ‖h‖^b`      (`SecondDifference.norm_secondDiff_ge`),

with equality at `y = ±h`. This is the elementary inequality (15) of the USTC PDE II lecture-notes
Exercise 1.1.2 (Problem 1348), used to bound from below the second difference of a series of
translated powers `Σ_k 2^{-k} |x − x_k|^b` against Morrey's `o(|h|^{1−d/p})` estimate.

**Proof.** Put `A = ‖y+h‖`, `B = ‖y−h‖`, `s = ‖y‖`, `t = ‖h‖`; then `2s ≤ A + B` and `|A − B| ≤ 2t`
(triangle inequality). Writing `A = M + δ`, `B = M − δ` (`M = (A+B)/2`, `δ = |A−B|/2 ≤ min (t, M)`),
monotonicity of `r ↦ r^b` reduces the claim to

  `g(M) := (M+δ)^b + (M−δ)^b − 2M^b ≥ (2^b − 2) δ^b ≥ (2^b − 2) t^b`     (`M ≥ δ`).

By homogeneity (`secondDiff_ge_of_le`) this is `φ(m) := (m+1)^b + (m−1)^b − 2m^b ≥ φ(1) = 2^b − 2`
for `m ≥ 1` (`secondDiff_ge`), and `φ` is non-decreasing on `[1, ∞)` (`monotoneOn_secondDiff`)
because `φ'(m) = b [(m+1)^{b−1} + (m−1)^{b−1} − 2 m^{b−1}] ≥ 0`: the midpoint convexity of
`r ↦ r^{b−1}` on `(1, ∞)` follows from AM–GM, `(m+1)^{-q} + (m−1)^{-q} ≥ 2 (m² − 1)^{-q/2} ≥ 2
m^{-q}` (`two_mul_rpow_neg_le`, `q = 1 − b ≥ 0`).

The file also contains the first-order expansion of `(ρ + x)^β` with a quadratic error
(`SecondDifference.abs_rpow_add_sub_sub_le`).
-/

open Set

namespace SecondDifference

/-- Midpoint convexity of `r ↦ r^{-q}` (`q ≥ 0`) at `m > 1`, by AM–GM:
`2 m^{-q} ≤ (m+1)^{-q} + (m−1)^{-q}`. -/
theorem two_mul_rpow_neg_le {q m : ℝ} (hq : 0 ≤ q) (hm : 1 < m) :
    2 * m ^ (-q) ≤ (m + 1) ^ (-q) + (m - 1) ^ (-q) := by
  have h1 : 0 < m + 1 := by linarith
  have h2 : 0 < m - 1 := by linarith
  have hm0 : 0 ≤ m := by linarith
  have h : (m ^ (-q)) ^ 2 ≤ (m + 1) ^ (-q) * (m - 1) ^ (-q) := by
    rw [sq, ← Real.mul_rpow hm0 hm0, ← Real.mul_rpow h1.le h2.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  refine le_of_sq_le_sq ?_ (by positivity)
  linarith [sq_nonneg ((m + 1) ^ (-q) - (m - 1) ^ (-q))]

/-- `φ(m) = (m+1)^b + (m−1)^b − 2 m^b` is non-decreasing on `[1, ∞)` for `0 < b ≤ 1`. -/
theorem monotoneOn_secondDiff {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    MonotoneOn (fun m : ℝ ↦ (m + 1) ^ b + (m - 1) ^ b - 2 * m ^ b) (Ici 1) := by
  have hderiv {m : ℝ} (hm : m ∈ interior (Ici 1)) :
      HasDerivAt (fun m : ℝ ↦ (m + 1) ^ b + (m - 1) ^ b - 2 * m ^ b)
        (1 * b * (m + 1) ^ (b - 1) + 1 * b * (m - 1) ^ (b - 1) - 2 * (b * m ^ (b - 1))) m := by
    rw [interior_Ici, mem_Ioi] at hm
    exact ((((hasDerivAt_id' m).add_const 1).rpow_const (.inl (by linarith))).add
      (((hasDerivAt_id' m).sub_const 1).rpow_const (.inl (by linarith)))).sub
      ((Real.hasDerivAt_rpow_const (.inl (by linarith))).const_mul 2)
  refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_
    (fun m hm ↦ (hderiv hm).differentiableAt.differentiableWithinAt) fun m hm ↦ ?_
  · have := Real.continuous_rpow_const hb0.le
    fun_prop
  · rw [(hderiv hm).deriv]
    rw [interior_Ici] at hm
    have := two_mul_rpow_neg_le (q := 1 - b) (by linarith) hm
    rw [neg_sub] at this
    nlinarith

/-- `(m+1)^b + (m−1)^b − 2 m^b ≥ 2^b − 2` for `m ≥ 1`, `0 < b ≤ 1`. -/
theorem secondDiff_ge {b m : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (hm : 1 ≤ m) :
    2 ^ b - 2 ≤ (m + 1) ^ b + (m - 1) ^ b - 2 * m ^ b := by
  have := monotoneOn_secondDiff hb0 hb1 (mem_Ici.mpr le_rfl) hm hm
  norm_num [Real.zero_rpow hb0.ne'] at this
  linarith

/-- Homogeneous form: `(M+δ)^b + (M−δ)^b − 2 M^b ≥ (2^b − 2) δ^b` for `0 ≤ δ ≤ M`, `0 < b ≤ 1`. -/
theorem secondDiff_ge_of_le {b M δ : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (hδ : 0 ≤ δ) (hMδ : δ ≤ M) :
    (2 ^ b - 2) * δ ^ b ≤ (M + δ) ^ b + (M - δ) ^ b - 2 * M ^ b := by
  rcases hδ.lt_or_eq with hδ | rfl
  · obtain ⟨m, rfl⟩ : ∃ m, M = δ * m := ⟨M / δ, by field_simp⟩
    have hm : 1 ≤ m := le_of_mul_le_mul_left (by rwa [mul_one]) hδ
    rw [← mul_add_one, ← mul_sub_one, Real.mul_rpow hδ.le (by linarith),
      Real.mul_rpow hδ.le (by linarith), Real.mul_rpow hδ.le (by linarith)]
    linarith [mul_le_mul_of_nonneg_right (secondDiff_ge hb0 hb1 hm) (Real.rpow_nonneg hδ.le b)]
  · rw [add_zero, sub_zero, Real.zero_rpow hb0.ne', mul_zero]
    linarith

/-- The real core: if `A, B, s, t ≥ 0` with `2s ≤ A + B` and `|A − B| ≤ 2t`, then
`A^b + B^b − 2 s^b ≥ (2^b − 2) t^b` for `0 < b ≤ 1`. -/
theorem core {b A B s t : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hsum : 2 * s ≤ A + B) (h1 : A - B ≤ 2 * t) (h2 : B - A ≤ 2 * t) :
    (2 ^ b - 2) * t ^ b ≤ A ^ b + B ^ b - 2 * s ^ b := by
  wlog hAB : B ≤ A generalizing A B
  · have := this hB hA (by linarith) h2 h1 (le_of_not_ge hAB)
    linarith
  have hδ0 : 0 ≤ (A - B) / 2 := by linarith
  have hδM : (A - B) / 2 ≤ (A + B) / 2 := by linarith
  have hδt : (A - B) / 2 ≤ t := by linarith
  have hsM : s ≤ (A + B) / 2 := by linarith
  have hsb : s ^ b ≤ ((A + B) / 2) ^ b := Real.rpow_le_rpow hs hsM hb0.le
  have h2b : (2 : ℝ) ^ b - 2 ≤ 0 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num) hb1
  have hδtb : ((A - B) / 2) ^ b ≤ t ^ b := Real.rpow_le_rpow hδ0 hδt hb0.le
  have hcore := secondDiff_ge_of_le hb0 hb1 hδ0 hδM
  have eA : (A + B) / 2 + (A - B) / 2 = A := by ring
  have eB : (A + B) / 2 - (A - B) / 2 = B := by ring
  rw [eA, eB] at hcore
  linarith [mul_le_mul_of_nonpos_left hδtb h2b]

/-- **Second-difference inequality for `‖·‖^b`** (`0 < b ≤ 1`) in a real normed space:
`‖y + h‖^b + ‖y − h‖^b − 2 ‖y‖^b ≥ (2^b − 2) ‖h‖^b`. -/
theorem norm_secondDiff_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : ℝ}
    (hb0 : 0 < b) (hb1 : b ≤ 1) (y h : E) :
    (2 ^ b - 2) * ‖h‖ ^ b ≤ ‖y + h‖ ^ b + ‖y - h‖ ^ b - 2 * ‖y‖ ^ b := by
  have h2 (z : E) : 2 * ‖z‖ = ‖(2 : ℝ) • z‖ := by simp [norm_smul]
  refine core hb0 hb1 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ?_ ?_ ?_
  · rw [h2, show (2 : ℝ) • y = (y + h) + (y - h) by module]
    exact norm_add_le _ _
  · rw [h2, show (2 : ℝ) • h = (y + h) - (y - h) by module]
    exact norm_sub_norm_le _ _
  · rw [h2, ← norm_neg (_ • h), show -((2 : ℝ) • h) = (y - h) - (y + h) by module]
    exact norm_sub_norm_le _ _

/-- **First-order expansion of powers** with exponent `β ∈ [0, 1]`, with a quadratic error. -/
theorem abs_rpow_add_sub_sub_le {β ρ x : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hρ : 0 < ρ)
    (hx : |x| ≤ ρ / 2) :
    |(ρ + x) ^ β - ρ ^ β - β * ρ ^ (β - 1) * x| ≤ 2 * ρ ^ (β - 2) * x ^ 2 := by
  obtain ⟨t, rfl⟩ : ∃ t, x = ρ * t := ⟨x / ρ, by field_simp⟩
  have ht : |t| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hρ] at hx
    exact le_of_mul_le_mul_left (by linarith) hρ
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  have key : |(1 + t) ^ β - 1 - β * t| ≤ 2 * t ^ 2 := by
    have a1 := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ t) hβ hβ1
    have a2 := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ t)
      (by linarith : 0 ≤ 1 - β) (by linarith)
    have hpos : 0 < 1 + t := by linarith
    have a3 : (1 + t) ^ β * (1 + t) ^ (1 - β) = 1 + t := by
      rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
    have hP : 0 ≤ (1 + t) ^ β := by positivity
    have a4 : 1 + t ≤ (1 + t) ^ β * (1 + (1 - β) * t) := by
      exact a3.symm.trans_le (mul_le_mul_of_nonneg_left a2 hP)
    have hq : 1 / 2 ≤ 1 + (1 - β) * t := by nlinarith
    have a5 : (1 + β * t - 2 * t ^ 2) * (1 + (1 - β) * t) ≤ 1 + t := by
      nlinarith [mul_nonneg (sq_nonneg t) (by nlinarith : 0 ≤ 1 + 2 * (1 - β) * t),
        mul_nonneg (sq_nonneg t) (by nlinarith : 0 ≤ 1 - β * (1 - β))]
    exact abs_le.2 ⟨by linarith [le_of_mul_le_mul_right (a5.trans a4) (by linarith)],
      by linarith [sq_nonneg t]⟩
  have e1 : (ρ + ρ * t) ^ β = ρ ^ β * (1 + t) ^ β := by
    rw [← Real.mul_rpow hρ.le (by linarith)]
    ring_nf
  have e2 : ρ ^ (β - 1) * ρ = ρ ^ β := by rw [← Real.rpow_add_one hρ.ne', sub_add_cancel]
  have e3 : ρ ^ (β - 2) * ρ ^ 2 = ρ ^ β := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hρ]
    norm_num
  have e4 : (ρ + ρ * t) ^ β - ρ ^ β - β * ρ ^ (β - 1) * (ρ * t) =
      ρ ^ β * ((1 + t) ^ β - 1 - β * t) := by
    rw [e1, ← e2]
    ring
  have hρβ : 0 < ρ ^ β := by positivity
  rw [e4, abs_mul, abs_of_pos hρβ]
  calc _ ≤ ρ ^ β * (2 * t ^ 2) := mul_le_mul_of_nonneg_left key hρβ.le
    _ = _ := by rw [← e3]; ring

end SecondDifference
