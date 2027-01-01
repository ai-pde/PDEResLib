import PDEResLib.Toolkit.FunctionSpaces.Holder.FiniteDifferences
import PDEResLib.Toolkit.FunctionSpaces.Holder.LocalHolder
import PDEResLib.Toolkit.FunctionSpaces.Holder.SecondDifferences

/-!
# Regularity from differences of order two and three

Bounds by `‖h‖^s` for the differences of order three of a bounded function, `0 < s < 3`, imply the
classical Hölder regularity if `s` is not an integer: `C^{0,s}` for `s < 1`, `C^{1,s−1}` for
`1 < s < 2`, and `C^{2,s−2}` for `2 < s < 3`.

## Main results

* `abs_fwdDiff_iter_le_of_succ`: bounds for the differences of order `m` from those of order `m +
  1`.
* `exists_hasFDerivAt_of_fwdDiff_two`: `C^{1,s−1}` regularity from second differences.
* `mixed_fwdDiff_eq_sum`: mixed third differences in terms of pure third differences.
* `contDiffHolderOn_two_of_forall_fderiv_apply`: `C^{2,α}` regularity from partial derivatives.
* `exists_hasFDerivAt_of_fwdDiff_three`, `contDiffHolderOn_two_of_fwdDiff_three`: `C^{1,s−1}` and
  `C^{2,s−2}` regularity from third differences.
-/

open Function Metric Set
open scoped fwdDiff NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **From differences of order `m + 1` to differences of order `m`**: a bound by `‖h‖^γ`, `γ < m`,
for the differences of order `m + 1` of a bounded function near `x` gives such a bound for the
differences of order `m` at `x`. -/
theorem abs_fwdDiff_iter_le_of_succ {m : ℕ} {γ ρ A B : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < m)
    (hρ : 0 < ρ) (hA : 0 ≤ A) (hB : 0 ≤ B) {u : E → ℝ} {x : E}
    (huA : ∀ y ∈ closedBall x (m * ρ), |u y| ≤ A)
    (huB : ∀ h : E, ‖h‖ < ρ → ∀ y ∈ closedBall x (m * ρ), |Δ_[h]^[m + 1] u y| ≤ B * ‖h‖ ^ γ) {h : E}
    (h0 : h ≠ 0) (hh : ‖h‖ < ρ) :
    |Δ_[h]^[m] u x| ≤
      (2 ^ m * A * ((ρ / 2) ^ γ)⁻¹ + m * 2 ^ m * B / 2 / (2 ^ m - 2 ^ γ)) * ‖h‖ ^ γ := by
  have hmem : ∀ (k : ℕ) (h : E), k ≤ m → ‖h‖ < ρ → x + k • h ∈ closedBall x (m * ρ) :=
    fun k h hk hh ↦ by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact (norm_nsmul_le).trans (by gcongr)
  refine abs_le_rpow_of_forall_abs_sub_mul_le (D := fun h ↦ Δ_[h]^[m] u x) hγ0
    (by rw [← Real.rpow_natCast]; exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hγ) hρ
    (by positivity) (by positivity)
    (fun h hh ↦ abs_fwdDiff_iter_le h m fun j hj ↦ huA _ (hmem j h hj hh)) (fun h hh ↦ ?_) h0 hh
  rw [two_smul]
  refine (abs_fwdDiff_iter_add_self_sub_le h m u x (B := B * ‖h‖ ^ γ) fun j hj ↦
    huB h (by linarith) _ (hmem j h hj.le (by linarith))).trans
    (le_of_eq (by ring))

/-- The difference of order two. -/
theorem fwdDiff_iter_two_apply (u : E → ℝ) (h x : E) :
    Δ_[h]^[2] u x = u (x + (2 : ℝ) • h) - 2 * u (x + h) + u x := by
  have e1 : x + h + h = x + (2 : ℝ) • h := by module
  simp only [iterate_succ_apply, iterate_zero_apply, fwdDiff, e1]
  ring

/-- The difference of order three. -/
theorem fwdDiff_iter_three_apply (u : E → ℝ) (h x : E) :
    Δ_[h]^[3] u x =
      u (x + (3 : ℝ) • h) - 3 * u (x + (2 : ℝ) • h) + 3 * u (x + h) - u x := by
  have e1 : x + h + h = x + (2 : ℝ) • h := by module
  have e2 : x + (2 : ℝ) • h + h = x + (3 : ℝ) • h := by module
  simp only [iterate_succ_apply, iterate_zero_apply, fwdDiff, e1, e2]
  ring

omit [NormedSpace ℝ E] in
/-- A point of `B_a(x₀)` moved by a vector of norm at most `b` stays in `B_{a + b}(x₀)`. -/
private theorem add_mem_ball_of_norm_le {x₀ y v : E} {a b r : ℝ} (hy : y ∈ ball x₀ a)
    (hv : ‖v‖ ≤ b) (h : a + b ≤ r) : y + v ∈ ball x₀ r := by
  rw [mem_ball, dist_eq_norm] at hy ⊢
  rw [add_sub_right_comm]
  linarith [norm_add_le (y - x₀) v]

omit [NormedSpace ℝ E] in
/-- Two points of `B_a(x₀)` have distance less than `2 a`. -/
private theorem norm_sub_lt_of_mem_ball {x₀ y y' : E} {a r : ℝ} (hy : y ∈ ball x₀ a)
    (hy' : y' ∈ ball x₀ a) (h : 2 * a ≤ r) : ‖y - y'‖ < r := by
  rw [mem_ball] at hy hy'
  rw [← dist_eq_norm]
  linarith [dist_triangle_right y y' x₀]

/-- **Mixed second differences as a difference of pure ones**: with `v = (h + k) / 2` and
`w = (h - k) / 2`, `u (y + h + k) - u (y + h) - u (y + k) + u y = Δ_v² u (y) - Δ_w² u (y + k)`. -/
private theorem mixed_difference_eq_sub (u : E → ℝ) (y h k : E) :
    u (y + h + k) - u (y + h) - u (y + k) + u y = Δ_[(1 / 2 : ℝ) • (h + k)]^[2] u y -
      Δ_[(1 / 2 : ℝ) • (h - k)]^[2] u (y + k) := by
  rw [fwdDiff_iter_two_apply, fwdDiff_iter_two_apply,
    show y + (2 : ℝ) • (1 / 2 : ℝ) • (h + k) = y + h + k by module,
    show y + k + (2 : ℝ) • (1 / 2 : ℝ) • (h - k) = y + h by module,
    show y + k + (1 / 2 : ℝ) • (h - k) = y + (1 / 2 : ℝ) • (h + k) by module]
  ring

/-- The bound for mixed second differences if `‖h‖ ≤ ‖k‖`. -/
private theorem abs_mixed_difference_le_of_norm_le {s N r : ℝ} (hs1 : 1 < s) (hs2 : s < 2)
    (hN : 0 ≤ N) {u : E → ℝ} {x₀ : E}
    (h2 : ∀ h : E, ‖h‖ < r → ∀ y ∈ ball x₀ r, |Δ_[h]^[2] u y| ≤ N * ‖h‖ ^ s) {y h k : E}
    (hy : y ∈ ball x₀ (r / 4)) (hk : ‖k‖ < r / 4) (hhk : ‖h‖ ≤ ‖k‖) :
    |u (y + h + k) - u (y + h) - u (y + k) + u y| ≤
      (8 + 4 / (2 ^ s - 2)) * N * ‖h‖ * ‖k‖ ^ (s - 1) := by
  have h2s : (0 : ℝ) < 2 ^ s - 2 := by
    simpa using sub_pos.2 (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hs1)
  rcases eq_or_ne h 0 with rfl | h0
  · simp
  have hk0 : 0 < ‖k‖ := (norm_pos_iff.2 h0).trans_le hhk
  have hyk : y + k ∈ ball x₀ r := add_mem_ball_of_norm_le hy hk.le (by linarith)
  have hyr : y ∈ ball x₀ r := ball_subset_ball (by linarith) hy
  set D : E → ℝ := fun h ↦ u (y + h + k) - u (y + h) - u (y + k) + u y with hD
  have hDA : ∀ h, ‖h‖ < 2 * ‖k‖ → |D h| ≤ 2 * N * (2 * ‖k‖) ^ s := fun h hh ↦ by
    have hb : ∀ v : E, ‖v‖ ≤ ‖h‖ + ‖k‖ → ∀ z ∈ ball x₀ r,
        |Δ_[(1 / 2 : ℝ) • v]^[2] u z| ≤ N * (2 * ‖k‖) ^ s := fun v hv z hz ↦ by
      have hn : ‖(1 / 2 : ℝ) • v‖ ≤ 2 * ‖k‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
      exact (h2 _ (by linarith) z hz).trans (by gcongr)
    rw [show D h = _ from mixed_difference_eq_sub u y h k]
    exact (abs_sub _ _).trans
      (by linarith [hb _ (norm_add_le h k) y hyr, hb _ (norm_sub_le h k) _ hyk])
  have hDB : ∀ h, ‖h‖ < 2 * ‖k‖ / 2 →
      |D ((2 : ℝ) • h) - 2 ^ (1 : ℝ) * D h| ≤ 2 * N * ‖h‖ ^ s := fun h hh ↦ by
    have e : D ((2 : ℝ) • h) - 2 ^ (1 : ℝ) * D h = Δ_[h]^[2] u (y + k) - Δ_[h]^[2] u y := by
      rw [fwdDiff_iter_two_apply, fwdDiff_iter_two_apply, add_right_comm y k, add_right_comm y k,
        Real.rpow_one]
      ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith [h2 h (by linarith) y hyr, h2 h (by linarith) _ hyk])
  have h3 := abs_le_rpow_of_forall_abs_sub_two_rpow_mul_le zero_le_one hs1 (by positivity)
    (by positivity) (by positivity) hDA hDB h0 (by linarith)
  rw [Real.rpow_one, Real.rpow_one, Real.rpow_one, mul_div_cancel_left₀ _ two_ne_zero] at h3
  have h6 : (2 * ‖k‖) ^ (s - 1) ≤ 2 * ‖k‖ ^ (s - 1) := by
    rw [Real.mul_rpow zero_le_two hk0.le]
    gcongr
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : s - 1 ≤ 1)
  refine h3.trans ?_
  rw [show (2 * ‖k‖) ^ s = (2 * ‖k‖) ^ (s - 1) * (2 * ‖k‖) by
    rw [← Real.rpow_add_one (by positivity), sub_add_cancel]]
  calc _ = (4 * N * (2 * ‖k‖) ^ (s - 1) + 2 * N * (2 * ‖k‖) ^ (s - 1) / (2 ^ s - 2)) * ‖h‖ := by
        field_simp
        ring
    _ ≤ (4 * N * (2 * ‖k‖ ^ (s - 1)) + 2 * N * (2 * ‖k‖ ^ (s - 1)) / (2 ^ s - 2)) * ‖h‖ := by
        gcongr
    _ = _ := by ring

/-- **Mixed second differences** are bounded by pure second differences: if
`|Δ_h² u| ≤ N ‖h‖^s` near `x₀`, `1 < s < 2`, then
`|u(y + h + k) − u(y + h) − u(y + k) + u(y)| ≤ C N ‖h‖ ‖k‖^{s−1}`. -/
theorem abs_mixed_difference_le {s N r : ℝ} (hs1 : 1 < s) (hs2 : s < 2) (hN : 0 ≤ N)
    {u : E → ℝ} {x₀ : E}
    (h2 : ∀ h : E, ‖h‖ < r → ∀ y ∈ ball x₀ r, |Δ_[h]^[2] u y| ≤ N * ‖h‖ ^ s) {y h k : E}
    (hy : y ∈ ball x₀ (r / 4)) (hh : ‖h‖ < r / 4) (hk : ‖k‖ < r / 4) :
    |u (y + h + k) - u (y + h) - u (y + k) + u y| ≤
      (8 + 4 / (2 ^ s - 2)) * N * ‖h‖ * ‖k‖ ^ (s - 1) := by
  rcases le_total ‖h‖ ‖k‖ with hhk | hhk
  · exact abs_mixed_difference_le_of_norm_le hs1 hs2 hN h2 hy hk hhk
  have h2s : (0 : ℝ) < 2 ^ s - 2 := by
    simpa using sub_pos.2 (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hs1)
  have h3 := abs_mixed_difference_le_of_norm_le hs1 hs2 hN h2 hy hh hhk
  rw [add_right_comm y k h, sub_right_comm] at h3
  refine h3.trans ?_
  rw [mul_assoc, mul_assoc _ ‖h‖]
  gcongr _ * ?_
  rcases eq_or_ne k 0 with rfl | k0
  · simp only [norm_zero, zero_mul]
    positivity
  have hk0 := norm_pos_iff.2 k0
  have h4 := Real.rpow_le_rpow_of_exponent_ge (div_pos hk0 (hk0.trans_le hhk))
    ((div_le_one (hk0.trans_le hhk)).2 hhk) (by linarith : s - 1 ≤ 1)
  rwa [Real.rpow_one, Real.div_rpow hk0.le (norm_nonneg h),
    div_le_div_iff₀ (hk0.trans_le hhk) (Real.rpow_pos_of_pos (hk0.trans_le hhk) _),
    mul_comm (‖k‖ ^ (s - 1))] at h4

/-- **`C^{1,s−1}` regularity from second differences**, `1 < s < 2`: if `|u| ≤ A` and
`|Δ_h² u| ≤ N ‖h‖^s` on `B_r(x₀)`, then `u` is differentiable on `B_{r/8}(x₀)`, and its differential
is bounded by `C (A + N)` and Hölder continuous with the constant `C N`. -/
theorem exists_hasFDerivAt_of_fwdDiff_two [FiniteDimensional ℝ E] {s r : ℝ} (hs1 : 1 < s)
    (hs2 : s < 2) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : E → ℝ) (x₀ : E) (A N : ℝ), 0 ≤ A → 0 ≤ N →
      (∀ y ∈ ball x₀ r, |u y| ≤ A) →
      (∀ h : E, ‖h‖ < r → ∀ y ∈ ball x₀ r, |Δ_[h]^[2] u y| ≤ N * ‖h‖ ^ s) →
      (∀ y ∈ ball x₀ (r / 8), DifferentiableAt ℝ u y ∧ ‖fderiv ℝ u y‖ ≤ C * (A + N)) ∧
        ∀ y ∈ ball x₀ (r / 8), ∀ y' ∈ ball x₀ (r / 8),
          ‖fderiv ℝ u y - fderiv ℝ u y'‖ ≤ C * N * ‖y - y'‖ ^ (s - 1) := by
  have h2s : (0 : ℝ) < 2 ^ s - 2 := by
    simpa using sub_pos.2 (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hs1)
  set C₁ : ℝ := 8 + 4 / (2 ^ s - 2) with hC₁
  set C₂ : ℝ := 2 * (r / 4)⁻¹ + (r / 2) ^ (s - 1) / (2 ^ s - 2) with hC₂
  have hC₁0 : 0 < C₁ := by positivity
  have hC₂0 : 0 < C₂ := by positivity
  refine ⟨C₁ + C₂, by positivity, fun u x₀ A N hA hN huA h2 ↦ ?_⟩
  have hL : LipschitzOnWith (C₂ * (A + N)).toNNReal u (ball x₀ (r / 8)) := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
    rcases eq_or_ne y y' with rfl | hne
    · simp
    have hd : ‖y - y'‖ < r / 4 := norm_sub_lt_of_mem_ball hy hy' (by linarith)
    have hmem : ∀ h : E, ‖h‖ < r / 2 → y' + h ∈ ball x₀ r := fun h hh ↦
      add_mem_ball_of_norm_le hy' hh.le (by linarith)
    have hy'r : y' ∈ ball x₀ r := by simpa using hmem 0 (by simpa using half_pos hr)
    have h3 := abs_le_rpow_of_forall_abs_sub_two_rpow_mul_le (D := fun h ↦ u (y' + h) - u y')
      (A := 2 * A) (B := N) zero_le_one hs1 (half_pos hr) (by positivity) hN
      (fun h hh ↦ (abs_sub _ _).trans (by linarith [huA _ (hmem h hh), huA _ hy'r]))
      (fun h hh ↦ by
        have := h2 h (by linarith) y' hy'r
        rw [fwdDiff_iter_two_apply] at this
        rw [Real.rpow_one]
        refine le_trans (le_of_eq ?_) this
        congr 1
        ring) (sub_ne_zero.2 hne) (hd.trans (by linarith))
    rw [Real.rpow_one, Real.rpow_one, Real.rpow_one, add_sub_cancel, div_div,
      show (2 : ℝ) * 2 = 4 by norm_num] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have b1 : 0 ≤ 2 * (r / 4)⁻¹ * N := by positivity
    have b2 : 0 ≤ (r / 2) ^ (s - 1) / (2 ^ s - 2) * A := by positivity
    calc _ = 2 * (r / 4)⁻¹ * A + (r / 2) ^ (s - 1) / (2 ^ s - 2) * N := by ring
      _ ≤ C₂ * (A + N) := by rw [hC₂]; linarith
  obtain ⟨p, hp, hp'⟩ := exists_hasFDerivAt_of_mixed_difference (α := s - 1) (ρ := r / 4)
    (K := C₁ * N) (by linarith) (by positivity) (by positivity) isOpen_ball hL
    fun y hy h k hh hk ↦ abs_mixed_difference_le hs1 hs2 hN h2
      (ball_subset_ball (by linarith) hy) hh hk
  refine ⟨fun y hy ↦ ⟨(hp y hy).1.differentiableAt, ?_⟩, fun y hy y' hy' ↦ ?_⟩
  · rw [(hp y hy).1.fderiv]
    refine (hp y hy).2.trans ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    gcongr
    linarith
  · rw [(hp y hy).1.fderiv, (hp y' hy').1.fderiv]
    refine (hp' y hy y' hy' (norm_sub_lt_of_mem_ball hy hy' (by linarith))).trans ?_
    gcongr
    linarith

/-- **Mixed third differences in terms of pure third differences.** -/
theorem mixed_fwdDiff_eq_sum (u : E → ℝ) (h k x : E) :
    Δ_[h]^[2] (Δ_[k] u) x =
      -Δ_[(-1 : ℝ) • h]^[3] u (x + h) - Δ_[(-1 / 2 : ℝ) • h]^[3] u (x + h) -
        Δ_[(-1 / 3 : ℝ) • k]^[3] u (x + k) + Δ_[(-3 / 2 : ℝ) • h]^[3] u (x + (2 : ℝ) • h) +
        Δ_[(-1 : ℝ) • h + (-1 / 3 : ℝ) • k]^[3] u (x + h + k) +
        Δ_[(-1 / 2 : ℝ) • h + (-1 / 3 : ℝ) • k]^[3] u (x + h + k) -
        Δ_[(-3 / 2 : ℝ) • h + (-1 / 3 : ℝ) • k]^[3] u (x + (2 : ℝ) • h + k) := by
  -- all points are of the form `x + a h + b k`
  set F : ℝ → ℝ → ℝ := fun a b ↦ u (x + a • h + b • k) with hF
  have key : ∀ a b p q : ℝ, Δ_[p • h + q • k]^[3] u (x + a • h + b • k) =
      F (a + 3 * p) (b + 3 * q) - 3 * F (a + 2 * p) (b + 2 * q) + 3 * F (a + p) (b + q) - F a b :=
      by
    intro a b p q
    have e1 : x + a • h + b • k + (3 : ℝ) • (p • h + q • k) =
        x + (a + 3 * p) • h + (b + 3 * q) • k := by module
    have e2 : x + a • h + b • k + (2 : ℝ) • (p • h + q • k) =
        x + (a + 2 * p) • h + (b + 2 * q) • k := by module
    have e3 : x + a • h + b • k + (p • h + q • k) = x + (a + p) • h + (b + q) • k := by module
    rw [fwdDiff_iter_three_apply, e1, e2, e3]
  have k1 := key 1 0 (-1) 0
  have k2 := key 1 0 (-1 / 2) 0
  have k3 := key 0 1 0 (-1 / 3)
  have k4 := key 2 0 (-3 / 2) 0
  have k5 := key 1 1 (-1) (-1 / 3)
  have k6 := key 1 1 (-1 / 2) (-1 / 3)
  have k7 := key 2 1 (-3 / 2) (-1 / 3)
  have k0 : Δ_[h]^[2] (Δ_[k] u) x = F 2 1 - F 2 0 - 2 * (F 1 1 - F 1 0) + (F 0 1 - F 0 0) := by
    rw [fwdDiff_iter_two_apply]
    simp only [fwdDiff, hF, zero_smul, one_smul, add_zero]
  simp only [zero_smul, one_smul, add_zero, zero_add] at k1 k2 k3 k4 k5 k6 k7
  rw [k0, k1, k2, k3, k4, k5, k6, k7]
  norm_num
  ring

/-- **Mixed differences of order three** are bounded by pure ones: `|Δ_h² Δ_k u(y)| ≤
189 N ‖h‖^s` for `‖k‖ < 2 ‖h‖`, if `|Δ_h³ u| ≤ N ‖h‖^s` near `x₀`. -/
theorem abs_mixed_fwdDiff_three_le {s N r : ℝ} (hs : 0 ≤ s) (hs3 : s ≤ 3) (hN : 0 ≤ N)
    {u : E → ℝ} {x₀ : E}
    (h3 : ∀ h : E, ‖h‖ < r → ∀ y ∈ ball x₀ r, |Δ_[h]^[3] u y| ≤ N * ‖h‖ ^ s) {y h k : E}
    (hy : y ∈ ball x₀ (r / 4)) (hh0 : 0 < ‖h‖) (hh : ‖h‖ < r / 8) (hk : ‖k‖ < 2 * ‖h‖) :
    |Δ_[h]^[2] (Δ_[k] u) y| ≤ 189 * N * ‖h‖ ^ s := by
  have hmem : ∀ v : E, ‖v‖ ≤ 4 * ‖h‖ → y + v ∈ ball x₀ r := fun v hv ↦
    add_mem_ball_of_norm_le hy hv (by linarith)
  have hb : ∀ a z : E, ‖a‖ ≤ 3 * ‖h‖ → z ∈ ball x₀ r → |Δ_[a]^[3] u z| ≤ 27 * N * ‖h‖ ^ s := by
    intro a z ha hz
    have h27 : (3 : ℝ) ^ s ≤ 27 := by
      calc (3 : ℝ) ^ s ≤ 3 ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs3
        _ = 27 := by norm_num
    calc _ ≤ N * ‖a‖ ^ s := h3 a (by linarith) z hz
      _ ≤ N * (3 * ‖h‖) ^ s := by gcongr
      _ = N * (3 ^ s * ‖h‖ ^ s) := by rw [Real.mul_rpow (by norm_num) hh0.le]
      _ ≤ N * (27 * ‖h‖ ^ s) := by gcongr
      _ = _ := by ring
  have hn : ∀ p q : ℝ, |p| ≤ 3 / 2 → |q| ≤ 1 / 3 → ‖p • h + q • k‖ ≤ 3 * ‖h‖ := fun p q hp hq ↦ by
    calc _ ≤ |p| * ‖h‖ + |q| * ‖k‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 3 / 2 * ‖h‖ + 1 / 3 * (2 * ‖h‖) := by gcongr
      _ ≤ _ := by linarith
  have m1 := hmem h (by linarith)
  have m2 := hmem k (by linarith)
  have m3 := hmem ((2 : ℝ) • h) (by rw [norm_smul, Real.norm_ofNat]; linarith)
  have m4 := hmem (h + k) (by linarith [norm_add_le h k])
  have m5 := hmem ((2 : ℝ) • h + k) (by
    have := norm_add_le ((2 : ℝ) • h) k
    rw [norm_smul, Real.norm_ofNat] at this
    linarith)
  rw [← add_assoc] at m4 m5
  have hn1 : ∀ p : ℝ, |p| ≤ 3 / 2 → ‖p • h‖ ≤ 3 * ‖h‖ := fun p hp ↦ by
    simpa using hn p 0 hp (by norm_num)
  have hn2 : ‖(-1 / 3 : ℝ) • k‖ ≤ 3 * ‖h‖ := by
    simpa using hn 0 (-1 / 3) (by norm_num) (by norm_num [abs_div])
  have b1 := abs_le.1 (hb _ _ (hn1 (-1) (by norm_num)) m1)
  have b2 := abs_le.1 (hb _ _ (hn1 (-1 / 2) (by norm_num [abs_div])) m1)
  have b3 := abs_le.1 (hb _ _ hn2 m2)
  have b4 := abs_le.1 (hb _ _ (hn1 (-3 / 2) (by norm_num [abs_div])) m3)
  have b5 := abs_le.1 (hb _ _ (hn (-1) (-1 / 3) (by norm_num) (by norm_num [abs_div])) m4)
  have b6 := abs_le.1 (hb _ _ (hn (-1 / 2) (-1 / 3) (by norm_num [abs_div])
    (by norm_num [abs_div])) m4)
  have b7 := abs_le.1 (hb _ _ (hn (-3 / 2) (-1 / 3) (by norm_num [abs_div])
    (by norm_num [abs_div])) m5)
  rw [mixed_fwdDiff_eq_sum]
  exact abs_le.2 ⟨by linarith [b1.2, b2.2, b3.2, b4.1, b5.1, b6.1, b7.2],
    by linarith [b1.1, b2.1, b3.1, b4.2, b5.2, b6.2, b7.1]⟩

/-- The double step in `k` for mixed differences. -/
private theorem fwdDiff_two_fwdDiff_two_smul_sub (u : E → ℝ) (h k y : E) :
    Δ_[h]^[2] (Δ_[(2 : ℝ) • k] u) y - 2 * Δ_[h]^[2] (Δ_[k] u) y = Δ_[h]^[2] (Δ_[k]^[2] u) y := by
  have e : ∀ z, Δ_[(2 : ℝ) • k] u z - 2 * Δ_[k] u z = Δ_[k]^[2] u z := fun z ↦ by
    rw [fwdDiff_iter_two_apply]
    simp only [fwdDiff]
    ring
  simp only [fwdDiff_iter_two_apply (Δ_[(2 : ℝ) • k] u), fwdDiff_iter_two_apply (Δ_[k] u),
    fwdDiff_iter_two_apply (Δ_[k]^[2] u), ← e]
  ring

/-- `2.8 < 2 ^ (3 / 2) < 3`. -/
private theorem two_rpow_three_halves_mem_Ioo : (2 : ℝ) ^ (3 / 2 : ℝ) ∈ Ioo 2.8 3 := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  exact ⟨by linarith [Real.lt_sqrt_of_sq_lt (show (1.4 : ℝ) ^ 2 < 2 by norm_num)],
    by linarith [(Real.sqrt_lt' (by norm_num)).2 (show (2 : ℝ) < 1.5 ^ 2 by norm_num)]⟩

/-- The mixed fourth difference `Δ_h² Δ_k² u(y)` is bounded by `C N ‖h‖^{s−3/2} ‖k‖^{3/2}` for
`‖k‖ < ‖h‖`, if `|Δ_h³ u| ≤ N ‖h‖^s` near `x₀` and `2 ≤ s ≤ 3`. -/
private theorem abs_fwdDiff_two_fwdDiff_two_le {s N r : ℝ} (hs : 2 ≤ s) (hs3 : s ≤ 3)
    (hN : 0 ≤ N) {u : E → ℝ} {x₀ : E}
    (h3 : ∀ h : E, ‖h‖ < r → ∀ y ∈ ball x₀ r, |Δ_[h]^[3] u y| ≤ N * ‖h‖ ^ s) {y h k : E}
    (hy : y ∈ ball x₀ (r / 4)) (hh : ‖h‖ < r / 8) (k0 : k ≠ 0) (hk : ‖k‖ < ‖h‖) :
    |Δ_[h]^[2] (Δ_[k]^[2] u) y| ≤ 1717 * (N * ‖h‖ ^ (s - 3 / 2)) * ‖k‖ ^ (3 / 2 : ℝ) := by
  have hh0 : 0 < ‖h‖ := (norm_nonneg k).trans_lt hk
  obtain ⟨hq, hq'⟩ := two_rpow_three_halves_mem_Ioo
  set B := N * ‖h‖ ^ (s - 3 / 2) with hB
  have hB0 : 0 ≤ B := by positivity
  have hP : N * ‖h‖ ^ s = B * ‖h‖ ^ (3 / 2 : ℝ) := by
    rw [hB, mul_assoc, ← Real.rpow_add hh0, sub_add_cancel]
  have hD := fun k (hk : ‖k‖ < 2 * ‖h‖) ↦ abs_mixed_fwdDiff_three_le (by linarith) hs3 hN h3 hy hh0
    hh (k := k) hk
  have hEA : ∀ k : E, ‖k‖ < ‖h‖ →
      |Δ_[h]^[2] (Δ_[k]^[2] u) y| ≤ 567 * (B * ‖h‖ ^ (3 / 2 : ℝ)) := fun k hk ↦ by
    have b1 := abs_le.1 (hD k (by linarith))
    have b2 := abs_le.1 (hD ((2 : ℝ) • k) (by rw [norm_smul, Real.norm_ofNat]; linarith))
    rw [← fwdDiff_two_fwdDiff_two_smul_sub, ← hP]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hEB : ∀ k : E, ‖k‖ < ‖h‖ / 2 → |Δ_[h]^[2] (Δ_[(2 : ℝ) • k]^[2] u) y -
      4 * Δ_[h]^[2] (Δ_[k]^[2] u) y| ≤ 16 * B * ‖k‖ ^ (3 / 2 : ℝ) := fun k hk ↦ by
    have hks : N * ‖k‖ ^ s ≤ B * ‖k‖ ^ (3 / 2 : ℝ) := by
      rw [show s = s - 3 / 2 + 3 / 2 by ring,
        Real.rpow_add_of_nonneg (norm_nonneg k) (by linarith) (by norm_num), ← mul_assoc, hB]
      gcongr <;> linarith
    rw [show Δ_[h]^[2] (Δ_[(2 : ℝ) • k]^[2] u) y - 4 * Δ_[h]^[2] (Δ_[k]^[2] u) y =
        Δ_[h]^[2] (fun z ↦ Δ_[(2 : ℝ) • k]^[2] u z - 4 * Δ_[k]^[2] u z) y by
      simp only [fwdDiff_iter_two_apply _ h]
      ring]
    refine (abs_fwdDiff_iter_le h 2 (B := 4 * (N * ‖k‖ ^ s)) fun j hj ↦ ?_).trans (by linarith)
    have h5 := abs_fwdDiff_iter_add_self_sub_le k 2 u (y + j • h) (B := N * ‖k‖ ^ s)
      fun i hi ↦ h3 k (by linarith) _ ?_
    · rw [two_smul]
      norm_num at h5 ⊢
      linarith
    · have n1 : ‖j • h‖ ≤ 2 * ‖h‖ := (norm_nsmul_le).trans (by gcongr; exact_mod_cast hj)
      have n2 : ‖i • k‖ ≤ 1 * ‖k‖ :=
        (norm_nsmul_le).trans (by gcongr; exact_mod_cast Nat.lt_succ_iff.1 hi)
      rw [add_assoc]
      exact add_mem_ball_of_norm_le hy (norm_add_le_of_le n1 n2) (by linarith)
  refine (abs_le_rpow_of_forall_abs_sub_mul_le (D := fun k ↦ Δ_[h]^[2] (Δ_[k]^[2] u) y)
    (by norm_num) (by linarith : (2 : ℝ) ^ (3 / 2 : ℝ) < 4) hh0 (by positivity)
    (by positivity) hEA hEB k0 hk).trans ?_
  gcongr
  have h6 : 16 * B / (4 - 2 ^ (3 / 2 : ℝ)) ≤ 16 * B := div_le_self (by positivity) (by linarith)
  have h7 : 567 * (B * ‖h‖ ^ (3 / 2 : ℝ)) * ((‖h‖ / 2) ^ (3 / 2 : ℝ))⁻¹ =
      567 * B * 2 ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow hh0.le zero_le_two]
    field_simp
  rw [h7]
  nlinarith

/-- **The gain of a factor `‖k‖`**: `|Δ_h² Δ_k u(y)| ≤ C N ‖h‖^{s−1} ‖k‖` for `‖k‖ < ‖h‖`, if
`|Δ_h³ u| ≤ N ‖h‖^s` near `x₀` and `2 ≤ s ≤ 3`. -/
theorem abs_fwdDiff_two_fwdDiff_le {s N r : ℝ} (hs : 2 ≤ s) (hs3 : s ≤ 3) (hN : 0 ≤ N)
    {u : E → ℝ} {x₀ : E}
    (h3 : ∀ h : E, ‖h‖ < r → ∀ y ∈ ball x₀ r, |Δ_[h]^[3] u y| ≤ N * ‖h‖ ^ s) {y h k : E}
    (hy : y ∈ ball x₀ (r / 4)) (hh : ‖h‖ < r / 8) (hk : ‖k‖ < ‖h‖) :
    |Δ_[h]^[2] (Δ_[k] u) y| ≤ 5000 * N * ‖h‖ ^ (s - 1) * ‖k‖ := by
  rcases eq_or_ne k 0 with rfl | k0
  · simp [fwdDiff_iter_two_apply, fwdDiff]
  have hh0 : 0 < ‖h‖ := (norm_nonneg k).trans_lt hk
  obtain ⟨hq, -⟩ := two_rpow_three_halves_mem_Ioo
  have hfin := abs_le_rpow_of_forall_abs_sub_two_rpow_mul_le
    (D := fun k ↦ Δ_[h]^[2] (Δ_[k] u) y) (p := 1) (γ := 3 / 2) zero_le_one (by norm_num) hh0
    (by positivity) (by positivity : 0 ≤ 1717 * (N * ‖h‖ ^ (s - 3 / 2)))
    (fun k hk ↦ abs_mixed_fwdDiff_three_le (by linarith) hs3 hN h3 hy hh0 hh (k := k)
      (by linarith)) (fun k hk ↦ ?_) k0 hk
  · refine hfin.trans ?_
    rw [Real.rpow_one, Real.rpow_one, Real.rpow_one]
    gcongr
    have e1 : 189 * N * ‖h‖ ^ s * (‖h‖ / 2)⁻¹ = 378 * (N * ‖h‖ ^ (s - 1)) := by
      rw [Real.rpow_sub_one hh0.ne']
      field_simp
      ring
    have e2 : 1717 * (N * ‖h‖ ^ (s - 3 / 2)) * ‖h‖ ^ (3 / 2 - 1 : ℝ) =
        1717 * (N * ‖h‖ ^ (s - 1)) := by
      rw [mul_assoc, mul_assoc, ← Real.rpow_add hh0]
      ring_nf
    have h0 : 0 ≤ N * ‖h‖ ^ (s - 1) := by positivity
    have e3 : 1717 * (N * ‖h‖ ^ (s - 1)) / (2 ^ (3 / 2 : ℝ) - 2) ≤
        2 * (1717 * (N * ‖h‖ ^ (s - 1))) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    rw [e1, e2]
    linarith
  · rw [Real.rpow_one]
    rcases eq_or_ne k 0 with rfl | k0
    · simp [fwdDiff_iter_two_apply, fwdDiff]
    · rw [fwdDiff_two_fwdDiff_two_smul_sub]
      exact abs_fwdDiff_two_fwdDiff_two_le hs hs3 hN h3 hy hh k0 (by linarith)

/-- **Second differences of a partial derivative**: `|Δ_h² ∂_e u(y)| ≤ C N ‖e‖ ‖h‖^{s−1}` if
`|Δ_h³ u| ≤ N ‖h‖^s` near `x₀`. The function `Δ_h² u` has the increments `Δ_h² Δ_k u(y)`, which are
bounded by `C N ‖h‖^{s−1} ‖k‖`. -/
private theorem abs_fwdDiff_two_fderiv_apply_le {s N r : ℝ} (hs : 2 ≤ s) (hs3 : s ≤ 3)
    (hN : 0 ≤ N) {u : E → ℝ} {x₀ : E}
    (h3 : ∀ h : E, ‖h‖ < r → ∀ y ∈ ball x₀ r, |Δ_[h]^[3] u y| ≤ N * ‖h‖ ^ s)
    (hd : ∀ y ∈ ball x₀ (r / 64), DifferentiableAt ℝ u y) (e : E) {y h : E}
    (hy : y ∈ ball x₀ (r / 256)) (hh : ‖h‖ < r / 256) :
    |Δ_[h]^[2] (fun z ↦ fderiv ℝ u z e) y| ≤ 5000 * N * ‖e‖ * ‖h‖ ^ (s - 1) := by
  rcases eq_or_ne h 0 with rfl | h0
  · rw [show Δ_[(0 : E)]^[2] (fun z ↦ fderiv ℝ u z e) y = 0 by simp [fwdDiff], abs_zero]
    positivity
  have hpt {v : E} (hv : ‖v‖ ≤ 2 * ‖h‖) :
      HasFDerivAt (fun z ↦ u (z + v)) (fderiv ℝ u (y + v)) y := by
    refine (hasFDerivAt_comp_add_right v).2 (hd _ ?_).hasFDerivAt
    rw [mem_ball, dist_eq_norm] at hy ⊢
    rw [add_sub_right_comm]
    linarith [norm_add_le (y - x₀) v, norm_nonneg h]
  have hφ := ((hpt (v := (2 : ℝ) • h) (by rw [norm_smul, Real.norm_ofNat])).sub
    ((hpt (v := h) (by linarith [norm_nonneg h])).const_mul 2)).add (hpt (v := 0) (by simp))
  have hL := hφ.le_of_lip' (C := 5000 * N * ‖h‖ ^ (s - 1)) (by positivity) (by
    filter_upwards [ball_mem_nhds y (norm_pos_iff.2 h0)] with z hz
    rw [mem_ball, dist_eq_norm] at hz
    refine le_trans (le_of_eq ?_) (abs_fwdDiff_two_fwdDiff_le hs hs3 hN h3
      (ball_subset_ball (by linarith [norm_nonneg h]) hy) (by linarith [norm_nonneg h]) hz)
    rw [Real.norm_eq_abs, fwdDiff_iter_two_apply]
    simp only [fwdDiff, Pi.add_apply, Pi.sub_apply, add_right_comm y _ (z - y),
      add_sub_cancel, add_zero]
    ring_nf)
  refine (le_of_eq ?_).trans ((ContinuousLinearMap.le_of_opNorm_le _ hL e).trans_eq (by ring))
  rw [fwdDiff_iter_two_apply, ← Real.norm_eq_abs]
  simp

/-- **Second differences from third differences**: on `B_{r/8}(x₀)`, for every exponent `γ ≤ s`,
`γ < 2`. -/
theorem abs_fwdDiff_two_le_of_three {s γ r : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hγs : γ ≤ s)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : E → ℝ) (x₀ : E) (A N : ℝ), 0 ≤ A → 0 ≤ N →
      (∀ y ∈ ball x₀ r, |u y| ≤ A) →
      (∀ h : E, ‖h‖ < r → ∀ y ∈ ball x₀ r, |Δ_[h]^[3] u y| ≤ N * ‖h‖ ^ s) →
      ∀ h : E, ‖h‖ < r / 8 → ∀ y ∈ ball x₀ (r / 8), |Δ_[h]^[2] u y| ≤ C * (A + N) * ‖h‖ ^ γ := by
  have h32 : (2 : ℝ) ^ γ < 4 := by
    calc (2 : ℝ) ^ γ < 2 ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hγ2
      _ = 4 := by norm_num
  have h32' : 0 < 4 - (2 : ℝ) ^ γ := by linarith
  refine ⟨4 * ((r / 8 / 2) ^ γ)⁻¹ + 4 / (4 - 2 ^ γ), by positivity,
    fun u x₀ A N hA hN huA h3 h hh y hy ↦ ?_⟩
  rcases eq_or_ne h 0 with rfl | h0
  · rw [fwdDiff_iter_two_apply]
    simp only [smul_zero, add_zero]
    rw [show u y - 2 * u y + u y = 0 by ring, abs_zero]
    positivity
  have hsub : closedBall y (((2 : ℕ) : ℝ) * (r / 8)) ⊆ ball x₀ r := fun z hz ↦ by
    rw [mem_closedBall] at hz
    rw [mem_ball] at hy ⊢
    push_cast at hz
    linarith [dist_triangle z y x₀]
  refine (abs_fwdDiff_iter_le_of_succ (m := 2) (γ := γ) (ρ := r / 8) (A := A) (B := N)
    hγ0.le (by exact_mod_cast hγ2) (by positivity) hA hN (fun z hz ↦ huA z (hsub hz))
    (fun h hh z hz ↦ (h3 h (by linarith) z (hsub hz)).trans ?_) h0 hh).trans ?_
  · refine mul_le_mul_of_nonneg_left ?_ hN
    rcases eq_or_ne h 0 with rfl | h0
    · rw [norm_zero, Real.zero_rpow (by linarith), Real.zero_rpow hγ0.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 h0) (by linarith) hγs
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have b1 : 0 ≤ 4 * ((r / 8 / 2) ^ γ)⁻¹ * N := by positivity
    have b2 : 0 ≤ 4 / (4 - 2 ^ γ) * A := by positivity
    calc _ = 4 * ((r / 8 / 2) ^ γ)⁻¹ * A + 4 / (4 - 2 ^ γ) * N := by
          push_cast
          norm_num
          ring
      _ ≤ _ := by linarith

/-- **`C^{2,α}` regularity from partial derivatives**: let `u` be differentiable on an open set `U`,
and let every partial derivative `∂_e u` be differentiable on `U` with a differential bounded by
`K ‖e‖` and Hölder continuous with the constant `K ‖e‖`. Then `u` is in `C^{2,α}` on `U`, and the
second differential is bounded by `K` and Hölder continuous with the constant `K`. -/
theorem contDiffHolderOn_two_of_forall_fderiv_apply [FiniteDimensional ℝ E] {u : E → ℝ} {U : Set E}
    (hU : IsOpen U) {α K : ℝ} (hα : 0 < α) (hK : 0 ≤ K) (hu : DifferentiableOn ℝ u U)
    (hd : ∀ e, ∀ y ∈ U, DifferentiableAt ℝ (fun z ↦ fderiv ℝ u z e) y ∧
      ‖fderiv ℝ (fun z ↦ fderiv ℝ u z e) y‖ ≤ K * ‖e‖)
    (hh : ∀ e, ∀ y ∈ U, ∀ y' ∈ U, ‖fderiv ℝ (fun z ↦ fderiv ℝ u z e) y -
      fderiv ℝ (fun z ↦ fderiv ℝ u z e) y'‖ ≤ K * ‖e‖ * ‖y - y'‖ ^ α) :
    ContDiffHolderOn 2 α u U ∧ (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ K) ∧
      ∀ y ∈ U, ∀ y' ∈ U,
        ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) y'‖ ≤ K * ‖y - y'‖ ^ α := by
  have hC1 : ContDiffHolderOn 1 α (fderiv ℝ u) U :=
    ContDiffHolderOn.of_clm_apply hU fun e ↦ (contDiffHolderOn_succ_iff hU).2
      ⟨fun y hy ↦ (hd e y hy).1.differentiableWithinAt, (contDiffHolderOn_zero_iff hα).2
        fun x hx ↦ ⟨K * ‖e‖, by positivity, _, hU.mem_nhds hx, fun y hy z hz ↦ by
          simpa only [dist_eq_norm] using hh e y hy z hz⟩⟩
  have happ : ∀ y ∈ U, ∀ v e : E,
      fderiv ℝ (fderiv ℝ u) y v e = fderiv ℝ (fun z ↦ fderiv ℝ u z e) y v := fun y hy v e ↦ by
    have h1 := (((contDiffHolderOn_succ_iff hU).1 hC1).1 y hy).differentiableAt (hU.mem_nhds hy)
    rw [(h1.hasFDerivAt.clm_apply (hasFDerivAt_const e y)).fderiv]
    simp
  refine ⟨(contDiffHolderOn_succ_iff hU).2 ⟨hu, hC1⟩, fun y hy ↦ ?_, fun y hy y' hy' ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound₂ _ hK fun v e ↦ ?_
    rw [happ y hy]
    exact (ContinuousLinearMap.le_of_opNorm_le _ (hd e y hy).2 v).trans_eq (by ring)
  · refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v e ↦ ?_
    rw [sub_apply, sub_apply, happ y hy, happ y' hy', ← sub_apply]
    exact (ContinuousLinearMap.le_of_opNorm_le _ (hh e y hy y' hy') v).trans_eq (by ring)

/-- **`C^{2,s−2}` regularity from third differences**, `2 < s < 3`: if `|u| ≤ A` and
`|Δ_h³ u| ≤ N ‖h‖^s` on `B_r(x₀)`, then `u` is in `C^{2,s−2}` on `B_{r/2^{11}}(x₀)`, and the second
differential is bounded by `C (A + N)` and Hölder continuous with this constant. -/
theorem contDiffHolderOn_two_of_fwdDiff_three [FiniteDimensional ℝ E] {s r : ℝ} (hs2 : 2 < s)
    (hs3 : s < 3) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : E → ℝ) (x₀ : E) (A N : ℝ), 0 ≤ A → 0 ≤ N →
      (∀ y ∈ ball x₀ r, |u y| ≤ A) →
      (∀ h : E, ‖h‖ < r → ∀ y ∈ ball x₀ r, |Δ_[h]^[3] u y| ≤ N * ‖h‖ ^ s) →
      ContDiffHolderOn 2 (s - 2) u (ball x₀ (r / 2048)) ∧
        (∀ y ∈ ball x₀ (r / 2048), ‖fderiv ℝ u y‖ ≤ C * (A + N) ∧
          ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ C * (A + N)) ∧
        ∀ y ∈ ball x₀ (r / 2048), ∀ y' ∈ ball x₀ (r / 2048),
          ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) y'‖ ≤
            C * (A + N) * ‖y - y'‖ ^ (s - 2) := by
  obtain ⟨C₁, hC₁, reg₁⟩ := exists_hasFDerivAt_of_fwdDiff_two (E := E) (s := 3 / 2) (r := r / 8)
    (by norm_num) (by norm_num) (by positivity)
  obtain ⟨C₂, hC₂, reg₂⟩ := exists_hasFDerivAt_of_fwdDiff_two (E := E) (s := s - 1) (r := r / 256)
    (by linarith) (by linarith) (by positivity)
  obtain ⟨c₀, hc₀0, sec⟩ := abs_fwdDiff_two_le_of_three (E := E) (s := s) (γ := 3 / 2) (by norm_num)
    (by norm_num) (by linarith) hr hr1
  set c₁ : ℝ := C₁ * (1 + c₀) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  refine ⟨c₁ + C₂ * (c₁ + 5000), by positivity, fun u x₀ A N hA hN huA h3 ↦ ?_⟩
  have hM0 : 0 ≤ A + N := by positivity
  have hsec := sec u x₀ A N hA hN huA h3
  obtain ⟨d1, -⟩ := reg₁ u x₀ A (c₀ * (A + N)) hA (by positivity)
    (fun y hy ↦ huA y (ball_subset_ball (by linarith) hy)) hsec
  have hDu : ∀ y ∈ ball x₀ (r / 64), DifferentiableAt ℝ u y ∧ ‖fderiv ℝ u y‖ ≤ c₁ * (A + N) :=
    fun y hy ↦ by
      obtain ⟨e1, e2⟩ := d1 y (by rwa [div_div, show (8 : ℝ) * 8 = 64 by norm_num])
      refine ⟨e1, e2.trans ?_⟩
      rw [hc₁, mul_assoc]
      gcongr
      linarith
  have hsubU : ball x₀ (r / 2048) ⊆ ball x₀ (r / 64) := ball_subset_ball (by linarith)
  -- the partial derivatives
  have hg : ∀ e : E, (∀ y ∈ ball x₀ (r / 2048), DifferentiableAt ℝ (fun z ↦ fderiv ℝ u z e) y ∧
      ‖fderiv ℝ (fun z ↦ fderiv ℝ u z e) y‖ ≤ C₂ * (c₁ + 5000) * (A + N) * ‖e‖) ∧
      ∀ y ∈ ball x₀ (r / 2048), ∀ y' ∈ ball x₀ (r / 2048),
        ‖fderiv ℝ (fun z ↦ fderiv ℝ u z e) y - fderiv ℝ (fun z ↦ fderiv ℝ u z e) y'‖ ≤
          C₂ * (c₁ + 5000) * (A + N) * ‖e‖ * ‖y - y'‖ ^ (s - 2) := by
    intro e
    have a1 : ∀ y ∈ ball x₀ (r / 256), |fderiv ℝ u y e| ≤ c₁ * (A + N) * ‖e‖ := fun y hy ↦ by
      refine ((fderiv ℝ u y).le_opNorm e).trans ?_
      exact mul_le_mul_of_nonneg_right (hDu y (ball_subset_ball (by linarith) hy)).2
        (norm_nonneg e)
    have a2 : ∀ h : E, ‖h‖ < r / 256 → ∀ y ∈ ball x₀ (r / 256),
        |Δ_[h]^[2] (fun z ↦ fderiv ℝ u z e) y| ≤ 5000 * N * ‖e‖ * ‖h‖ ^ (s - 1) :=
      fun h hh y hy ↦ abs_fwdDiff_two_fderiv_apply_le hs2.le hs3.le hN h3
        (fun y hy ↦ (hDu y hy).1) e hy hh
    obtain ⟨f1, f2⟩ := reg₂ (fun z ↦ fderiv ℝ u z e) x₀ (c₁ * (A + N) * ‖e‖) (5000 * N * ‖e‖)
      (by positivity) (by positivity) a1 a2
    rw [div_div, show (256 : ℝ) * 8 = 2048 by norm_num] at f1 f2
    refine ⟨fun y hy ↦ ⟨(f1 y hy).1, (f1 y hy).2.trans ?_⟩, fun y hy y' hy' ↦
      (f2 y hy y' hy').trans ?_⟩
    · have b : 5000 * N * ‖e‖ ≤ 5000 * (A + N) * ‖e‖ := by gcongr; linarith
      calc _ ≤ C₂ * (c₁ * (A + N) * ‖e‖ + 5000 * (A + N) * ‖e‖) := by gcongr
        _ = _ := by ring
    · rw [show s - 1 - 1 = s - 2 by ring]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have b1 : 0 ≤ C₂ * (c₁ * (A + N) * ‖e‖ + 5000 * A * ‖e‖) := by positivity
      calc C₂ * (5000 * N * ‖e‖) ≤
            C₂ * (5000 * N * ‖e‖) + C₂ * (c₁ * (A + N) * ‖e‖ + 5000 * A * ‖e‖) := by linarith
        _ = _ := by ring
  obtain ⟨g1, g2, g3⟩ := contDiffHolderOn_two_of_forall_fderiv_apply isOpen_ball
    (by linarith : 0 < s - 2) (by positivity : 0 ≤ C₂ * (c₁ + 5000) * (A + N))
    (fun y hy ↦ (hDu y (hsubU hy)).1.differentiableWithinAt) (fun e ↦ (hg e).1) fun e ↦ (hg e).2
  refine ⟨g1, fun y hy ↦ ⟨(hDu y (hsubU hy)).2.trans ?_, (g2 y hy).trans ?_⟩, fun y hy y' hy' ↦
    (g3 y hy y' hy').trans ?_⟩
  all_goals
    gcongr
    linarith [(by positivity : 0 ≤ C₂ * (c₁ + 5000))]

/-- **`C^{1,s−1}` regularity from third differences**, `1 < s < 2`. -/
theorem exists_hasFDerivAt_of_fwdDiff_three [FiniteDimensional ℝ E] {s r : ℝ} (hs1 : 1 < s)
    (hs2 : s < 2) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : E → ℝ) (x₀ : E) (A N : ℝ), 0 ≤ A → 0 ≤ N →
      (∀ y ∈ ball x₀ r, |u y| ≤ A) →
      (∀ h : E, ‖h‖ < r → ∀ y ∈ ball x₀ r, |Δ_[h]^[3] u y| ≤ N * ‖h‖ ^ s) →
      (∀ y ∈ ball x₀ (r / 64), DifferentiableAt ℝ u y ∧ ‖fderiv ℝ u y‖ ≤ C * (A + N)) ∧
        ∀ y ∈ ball x₀ (r / 64), ∀ y' ∈ ball x₀ (r / 64),
          ‖fderiv ℝ u y - fderiv ℝ u y'‖ ≤ C * (A + N) * ‖y - y'‖ ^ (s - 1) := by
  obtain ⟨c, hc, sec⟩ := abs_fwdDiff_two_le_of_three (E := E) (s := s) (γ := s) (by linarith) hs2
    le_rfl hr hr1
  obtain ⟨C, hC, reg⟩ := exists_hasFDerivAt_of_fwdDiff_two (E := E) hs1 hs2
    (by positivity : 0 < r / 8)
  refine ⟨C * (1 + c), by positivity, fun u x₀ A N hA hN huA h3 ↦ ?_⟩
  obtain ⟨e1, e2⟩ := reg u x₀ A (c * (A + N)) hA (by positivity)
    (fun y hy ↦ huA y (ball_subset_ball (by linarith) hy)) (sec u x₀ A N hA hN huA h3)
  rw [div_div, show (8 : ℝ) * 8 = 64 by norm_num] at e1 e2
  refine ⟨fun x hx ↦ ⟨(e1 x hx).1, (e1 x hx).2.trans ?_⟩, fun x hx y hy ↦
    (e2 x hx y hy).trans ?_⟩
  · have : 0 ≤ C * N := by positivity
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ C * (A + N) := by positivity
    linarith

end PDEResLib
