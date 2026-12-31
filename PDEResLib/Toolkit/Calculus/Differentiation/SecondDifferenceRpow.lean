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
  have hm2 : 0 ≤ m ^ 2 - 1 := by nlinarith
  set x := (m + 1) ^ (-q) with hx
  set y := (m - 1) ^ (-q) with hy
  have hx0 : 0 ≤ x := Real.rpow_nonneg h1.le _
  have hy0 : 0 ≤ y := Real.rpow_nonneg h2.le _
  have hamgm : 2 * Real.sqrt (x * y) ≤ x + y := by
    have := sq_nonneg (Real.sqrt x - Real.sqrt y)
    rw [sub_sq, Real.sq_sqrt hx0, Real.sq_sqrt hy0] at this
    rw [Real.sqrt_mul hx0]; linarith
  have hxy : x * y = (m ^ 2 - 1) ^ (-q) := by
    rw [hx, hy, ← Real.mul_rpow h1.le h2.le]; congr 1; ring
  have hsqrt : Real.sqrt (x * y) = (m ^ 2 - 1) ^ (-q / 2) := by
    rw [hxy, Real.sqrt_eq_rpow, ← Real.rpow_mul hm2]; congr 1; ring
  have hge : m ^ (-q) ≤ (m ^ 2 - 1) ^ (-q / 2) := by
    have hsq : (m ^ 2) ^ (-q / 2) = m ^ (-q) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1; push_cast; ring
    rw [← hsq]
    exact Real.rpow_le_rpow_of_nonpos (by nlinarith) (by linarith) (by linarith)
  linarith [hamgm, hsqrt ▸ hge]

/-- `φ(m) = (m+1)^b + (m−1)^b − 2 m^b` is non-decreasing on `[1, ∞)` for `0 < b ≤ 1`. -/
theorem monotoneOn_secondDiff {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    MonotoneOn (fun m : ℝ ↦ (m + 1) ^ b + (m - 1) ^ b - 2 * m ^ b) (Ici 1) := by
  have hderiv : ∀ m : ℝ, 1 < m →
      HasDerivAt (fun m : ℝ ↦ (m + 1) ^ b + (m - 1) ^ b - 2 * m ^ b)
        (1 * b * (m + 1) ^ (b - 1) + 1 * b * (m - 1) ^ (b - 1) - 2 * (b * m ^ (b - 1))) m := by
    intro m hm
    have h1 : HasDerivAt (fun x : ℝ ↦ (x + 1) ^ b) (1 * b * (m + 1) ^ (b - 1)) m :=
      ((hasDerivAt_id m).add_const 1).rpow_const (Or.inl (ne_of_gt (by simp only [id]; linarith)))
    have h2 : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ b) (1 * b * (m - 1) ^ (b - 1)) m :=
      ((hasDerivAt_id m).sub_const 1).rpow_const (Or.inl (ne_of_gt (by simp only [id]; linarith)))
    have h3 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ b) (2 * (b * m ^ (b - 1))) m :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (by linarith)))).const_mul 2
    exact (h1.add h2).sub h3
  apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
  · have hc : ∀ c : ℝ, Continuous fun m : ℝ ↦ (m + c) ^ b := fun c ↦
      (Real.continuous_rpow_const hb0.le).comp (continuous_id.add continuous_const)
    have hc' : Continuous fun m : ℝ ↦ (m - 1) ^ b := by
      simpa [sub_eq_add_neg] using hc (-1)
    exact (((hc 1).add hc').sub
      (continuous_const.mul (Real.continuous_rpow_const hb0.le))).continuousOn
  · intro m hm
    rw [interior_Ici] at hm
    exact (hderiv m hm).differentiableAt.differentiableWithinAt
  · intro m hm
    rw [interior_Ici] at hm
    rw [(hderiv m hm).deriv]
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
  rcases hδ.lt_or_eq with hδ | hδ
  · have hm : 1 ≤ M / δ := by rw [le_div_iff₀ hδ]; linarith
    have h := secondDiff_ge hb0 hb1 hm
    have hδb : 0 ≤ δ ^ b := Real.rpow_nonneg hδ.le _
    have k1 : (M + δ) ^ b = δ ^ b * (M / δ + 1) ^ b := by
      rw [← Real.mul_rpow hδ.le (by linarith)]; congr 1; field_simp
    have k2 : (M - δ) ^ b = δ ^ b * (M / δ - 1) ^ b := by
      rw [← Real.mul_rpow hδ.le (by linarith)]; congr 1; field_simp
    have k3 : M ^ b = δ ^ b * (M / δ) ^ b := by
      rw [← Real.mul_rpow hδ.le (by linarith)]; congr 1; field_simp
    rw [k1, k2, k3]
    nlinarith [mul_le_mul_of_nonneg_right h hδb]
  · subst hδ
    rw [add_zero, sub_zero, Real.zero_rpow hb0.ne', mul_zero]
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
  have ht : 0 ≤ t := hδ0.trans hδt
  have hsM : s ≤ (A + B) / 2 := by linarith
  have hsb : s ^ b ≤ ((A + B) / 2) ^ b := Real.rpow_le_rpow hs hsM hb0.le
  have h2b : (2 : ℝ) ^ b - 2 ≤ 0 := by
    have : (2 : ℝ) ^ b ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hb1
    rw [Real.rpow_one] at this; linarith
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
  have e1 : (2 : ℝ) * ‖y‖ = ‖(y + h) + (y - h)‖ := by
    rw [show (y + h) + (y - h) = (2 : ℝ) • y by rw [two_smul]; abel, norm_smul]; norm_num
  have e2 : (2 : ℝ) * ‖h‖ = ‖(y + h) - (y - h)‖ := by
    rw [show (y + h) - (y - h) = (2 : ℝ) • h by rw [two_smul]; abel, norm_smul]; norm_num
  refine core hb0 hb1 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ?_ ?_ ?_
  · rw [e1]; exact norm_add_le _ _
  · rw [e2]; exact norm_sub_norm_le _ _
  · rw [e2, ← norm_neg ((y + h) - (y - h)), neg_sub]; exact norm_sub_norm_le _ _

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
    rw [abs_le]
    refine ⟨?_, by linarith [sq_nonneg t]⟩
    by_contra! hcon
    have a5 : (1 + t) ^ β < 1 + β * t - 2 * t ^ 2 := by linarith
    have a6 := mul_lt_mul_of_pos_right a5 (by linarith : 0 < 1 + (1 - β) * t)
    have a7 : β * (1 - β) ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ 1 + (1 - β) * t - 1 / 2),
      mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ 1 - β * (1 - β))]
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
