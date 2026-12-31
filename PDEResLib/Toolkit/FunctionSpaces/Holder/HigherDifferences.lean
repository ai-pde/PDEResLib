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

/-- **Mixed second differences** are bounded by pure second differences: if
`|Δ_h² u| ≤ N ‖h‖^s` near `x₀`, `1 < s < 2`, then
`|u(y + h + k) − u(y + h) − u(y + k) + u(y)| ≤ C N ‖h‖ ‖k‖^{s−1}`. -/
theorem abs_mixed_difference_le {s N r : ℝ} (hs1 : 1 < s) (hs2 : s < 2) (hN : 0 ≤ N)
    {u : E → ℝ} {x₀ : E}
    (h2 : ∀ h : E, ‖h‖ < r → ∀ y ∈ ball x₀ r, |Δ_[h]^[2] u y| ≤ N * ‖h‖ ^ s) {y h k : E}
    (hy : y ∈ ball x₀ (r / 4)) (hh : ‖h‖ < r / 4) (hk : ‖k‖ < r / 4) :
    |u (y + h + k) - u (y + h) - u (y + k) + u y| ≤
      (8 + 4 / (2 ^ s - 2)) * N * ‖h‖ * ‖k‖ ^ (s - 1) := by
  have h2s : (0 : ℝ) < 2 ^ s - 2 := by
    simpa using sub_pos.2 (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hs1)
  -- the case `‖h‖ ≤ ‖k‖`
  have key : ∀ h k : E, ‖k‖ < r / 4 → ‖h‖ ≤ ‖k‖ →
      |u (y + h + k) - u (y + h) - u (y + k) + u y| ≤
        (8 + 4 / (2 ^ s - 2)) * N * ‖h‖ * ‖k‖ ^ (s - 1) := by
    intro h k hk hhk
    rcases eq_or_ne h 0 with rfl | h0
    · simp
    have hk0 : 0 < ‖k‖ := (norm_pos_iff.2 h0).trans_le hhk
    have hyk : y + k ∈ ball x₀ r := by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      calc ‖y + k - x₀‖ = ‖(y - x₀) + k‖ := by congr 1; abel
        _ ≤ ‖y - x₀‖ + ‖k‖ := norm_add_le _ _
        _ < r := by linarith [norm_nonneg (y - x₀)]
    have hyr : y ∈ ball x₀ r := ball_subset_ball (by linarith) hy
    set D : E → ℝ := fun h ↦ u (y + h + k) - u (y + h) - u (y + k) + u y with hD
    have hDA : ∀ h, ‖h‖ < 2 * ‖k‖ → |D h| ≤ 2 * N * (2 * ‖k‖) ^ s := fun h hh ↦ by
      have e : D h = Δ_[(1 / 2 : ℝ) • (h + k)]^[2] u y -
          Δ_[(1 / 2 : ℝ) • (h - k)]^[2] u (y + k) := by
        have e1 : y + (2 : ℝ) • (1 / 2 : ℝ) • (h + k) = y + h + k := by module
        have e2 : y + k + (2 : ℝ) • (1 / 2 : ℝ) • (h - k) = y + h := by module
        have e3 : y + k + (1 / 2 : ℝ) • (h - k) = y + (1 / 2 : ℝ) • (h + k) := by module
        rw [fwdDiff_iter_two_apply, fwdDiff_iter_two_apply, e1, e2, e3, hD]
        ring
      have hn : ∀ v : E, ‖v‖ ≤ ‖h‖ + ‖k‖ → ‖(1 / 2 : ℝ) • v‖ ≤ 2 * ‖k‖ := fun v hv ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
      have n1 := hn _ (norm_add_le h k)
      have n2 := hn _ (norm_sub_le h k)
      have b1 := h2 ((1 / 2 : ℝ) • (h + k)) (by linarith) y hyr
      have b2 := h2 ((1 / 2 : ℝ) • (h - k)) (by linarith) (y + k) hyk
      have b3 : N * ‖(1 / 2 : ℝ) • (h + k)‖ ^ s ≤ N * (2 * ‖k‖) ^ s := by gcongr
      have b4 : N * ‖(1 / 2 : ℝ) • (h - k)‖ ^ s ≤ N * (2 * ‖k‖) ^ s := by gcongr
      rw [e]
      refine (abs_sub _ _).trans ((add_le_add (b1.trans b3) (b2.trans b4)).trans (le_of_eq ?_))
      ring
    have hDB : ∀ h, ‖h‖ < 2 * ‖k‖ / 2 →
        |D ((2 : ℝ) • h) - 2 ^ (1 : ℝ) * D h| ≤ 2 * N * ‖h‖ ^ s := fun h hh ↦ by
      have e : D ((2 : ℝ) • h) - 2 ^ (1 : ℝ) * D h = Δ_[h]^[2] u (y + k) - Δ_[h]^[2] u y := by
        have e1 : y + k + (2 : ℝ) • h = y + (2 : ℝ) • h + k := by module
        have e2 : y + k + h = y + h + k := by module
        rw [fwdDiff_iter_two_apply, fwdDiff_iter_two_apply, e1, e2, hD, Real.rpow_one]
        ring
      rw [e]
      have b1 := h2 h (by linarith) y hyr
      have b2 := h2 h (by linarith) (y + k) hyk
      exact (abs_sub _ _).trans (by linarith)
    have h3 := abs_le_rpow_of_forall_abs_sub_two_rpow_mul_le zero_le_one hs1 (by positivity)
      (by positivity) (by positivity) hDA hDB h0 (by linarith)
    rw [Real.rpow_one, Real.rpow_one, Real.rpow_one, mul_div_cancel_left₀ _ two_ne_zero] at h3
    refine h3.trans ?_
    have h4 : (2 * ‖k‖) ^ s = 2 ^ s * (‖k‖ ^ (s - 1) * ‖k‖) := by
      rw [Real.mul_rpow zero_le_two hk0.le, ← Real.rpow_add_one hk0.ne', sub_add_cancel]
    have h5 : (2 : ℝ) ^ s ≤ 4 := by
      have := Real.rpow_le_rpow_of_exponent_le one_le_two hs2.le
      norm_num at this
      exact this
    have h6 : (2 * ‖k‖) ^ (s - 1) ≤ 2 * ‖k‖ ^ (s - 1) := by
      rw [Real.mul_rpow zero_le_two hk0.le]
      have := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : s - 1 ≤ 1)
      rw [Real.rpow_one] at this
      gcongr
    calc _ = (2 * N * (2 ^ s * ‖k‖ ^ (s - 1)) + 2 * N * (2 * ‖k‖) ^ (s - 1) / (2 ^ s - 2)) *
          ‖h‖ := by rw [h4]; field_simp
      _ ≤ (2 * N * (4 * ‖k‖ ^ (s - 1)) + 2 * N * (2 * ‖k‖ ^ (s - 1)) / (2 ^ s - 2)) * ‖h‖ := by
          gcongr
      _ = _ := by ring
  rcases le_total ‖h‖ ‖k‖ with hhk | hhk
  · exact key h k hk hhk
  · have h3 := key k h hh hhk
    have e : u (y + k + h) - u (y + k) - u (y + h) + u y =
        u (y + h + k) - u (y + h) - u (y + k) + u y := by
      rw [add_right_comm y k h]; ring
    rw [e] at h3
    refine h3.trans ?_
    rcases eq_or_ne k 0 with rfl | k0
    · rw [norm_zero, mul_zero, zero_mul]; positivity
    have hk0 := norm_pos_iff.2 k0
    have hh0 := hk0.trans_le hhk
    have h4 : ‖k‖ * ‖h‖ ^ (s - 1) ≤ ‖h‖ * ‖k‖ ^ (s - 1) := by
      have e1 : ∀ t : ℝ, 0 < t → t = t ^ (s - 1) * t ^ (2 - s) := fun t ht ↦ by
        rw [← Real.rpow_add ht, show s - 1 + (2 - s) = 1 by ring, Real.rpow_one]
      have e2 : ‖k‖ ^ (2 - s) ≤ ‖h‖ ^ (2 - s) :=
        Real.rpow_le_rpow hk0.le hhk (by linarith)
      calc ‖k‖ * ‖h‖ ^ (s - 1) = ‖k‖ ^ (s - 1) * ‖k‖ ^ (2 - s) * ‖h‖ ^ (s - 1) := by
            rw [← e1 _ hk0]
        _ ≤ ‖k‖ ^ (s - 1) * ‖h‖ ^ (2 - s) * ‖h‖ ^ (s - 1) := by gcongr
        _ = ‖h‖ ^ (s - 1) * ‖h‖ ^ (2 - s) * ‖k‖ ^ (s - 1) := by ring
        _ = _ := by rw [← e1 _ hh0]
    have h5 : 0 ≤ (8 + 4 / (2 ^ s - 2)) * N := by positivity
    calc _ = (8 + 4 / (2 ^ s - 2)) * N * (‖k‖ * ‖h‖ ^ (s - 1)) := by ring
      _ ≤ (8 + 4 / (2 ^ s - 2)) * N * (‖h‖ * ‖k‖ ^ (s - 1)) := by gcongr
      _ = _ := by ring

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
    have hd : ‖y - y'‖ < r / 4 := by
      rw [mem_ball] at hy hy'
      rw [← dist_eq_norm]
      linarith [dist_triangle_right y y' x₀]
    have hmem : ∀ h : E, ‖h‖ < r / 2 → y' + h ∈ ball x₀ r := fun h hh ↦ by
      rw [mem_ball, dist_eq_norm] at hy' ⊢
      calc ‖y' + h - x₀‖ = ‖(y' - x₀) + h‖ := by congr 1; abel
        _ ≤ ‖y' - x₀‖ + ‖h‖ := norm_add_le _ _
        _ < r := by linarith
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
    refine (hp' y hy y' hy' ?_).trans ?_
    · rw [mem_ball] at hy hy'
      rw [← dist_eq_norm]
      linarith [dist_triangle_right y y' x₀]
    · gcongr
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
  have hmem : ∀ v : E, ‖v‖ ≤ 4 * ‖h‖ → y + v ∈ ball x₀ r := fun v hv ↦ by
    rw [mem_ball, dist_eq_norm] at hy ⊢
    calc ‖y + v - x₀‖ = ‖(y - x₀) + v‖ := by congr 1; abel
      _ ≤ ‖y - x₀‖ + ‖v‖ := norm_add_le _ _
      _ < r := by linarith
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

/-- **The gain of a factor `‖k‖`**: `|Δ_h² Δ_k u(y)| ≤ C N ‖h‖^{s−1} ‖k‖` for `‖k‖ < ‖h‖`, if
`|Δ_h³ u| ≤ N ‖h‖^s` near `x₀` and `2 ≤ s ≤ 3`. -/
theorem abs_fwdDiff_two_fwdDiff_le {s N r : ℝ} (hs : 2 ≤ s) (hs3 : s ≤ 3) (hN : 0 ≤ N)
    {u : E → ℝ} {x₀ : E}
    (h3 : ∀ h : E, ‖h‖ < r → ∀ y ∈ ball x₀ r, |Δ_[h]^[3] u y| ≤ N * ‖h‖ ^ s) {y h k : E}
    (hy : y ∈ ball x₀ (r / 4)) (hh : ‖h‖ < r / 8) (hk : ‖k‖ < ‖h‖) :
    |Δ_[h]^[2] (Δ_[k] u) y| ≤ 5000 * N * ‖h‖ ^ (s - 1) * ‖k‖ := by
  rcases eq_or_ne k 0 with rfl | k0
  · have e : Δ_[(0 : E)] u = fun _ ↦ 0 := by funext z; simp [fwdDiff]
    rw [e]
    simp
  have hh0 : 0 < ‖h‖ := (norm_nonneg k).trans_lt hk
  set ρ := ‖h‖ with hρ
  have hD := fun k (hk : ‖k‖ < 2 * ρ) ↦ abs_mixed_fwdDiff_three_le (by linarith) hs3 hN h3 hy hh0 hh
    (k := k) hk
  -- the double step
  have hDE : ∀ k : E, Δ_[h]^[2] (Δ_[(2 : ℝ) • k] u) y - 2 * Δ_[h]^[2] (Δ_[k] u) y =
      Δ_[h]^[2] (Δ_[k]^[2] u) y := fun k ↦ by
    have e : ∀ z, Δ_[(2 : ℝ) • k] u z - 2 * Δ_[k] u z = Δ_[k]^[2] u z := fun z ↦ by
      rw [fwdDiff_iter_two_apply]
      simp only [fwdDiff]
      ring
    simp only [fwdDiff_iter_two_apply (Δ_[(2 : ℝ) • k] u), fwdDiff_iter_two_apply (Δ_[k] u),
      fwdDiff_iter_two_apply (Δ_[k]^[2] u), ← e]
    ring
  set P := N * ρ ^ s with hP
  have hP0 : 0 ≤ P := by positivity
  have hEA : ∀ k : E, ‖k‖ < ρ → |Δ_[h]^[2] (Δ_[k]^[2] u) y| ≤ 567 * P := fun k hk ↦ by
    have b1 := abs_le.1 (hD k (by linarith))
    have b2 := abs_le.1 (hD ((2 : ℝ) • k) (by rw [norm_smul, Real.norm_ofNat]; linarith))
    rw [← hDE]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  set B := N * ρ ^ (s - 3 / 2) with hB
  have hB0 : 0 ≤ B := by positivity
  have hEB : ∀ k : E, ‖k‖ < ρ / 2 → |Δ_[h]^[2] (Δ_[(2 : ℝ) • k]^[2] u) y -
      4 * Δ_[h]^[2] (Δ_[k]^[2] u) y| ≤ 16 * B * ‖k‖ ^ (3 / 2 : ℝ) := fun k hk ↦ by
    have e : Δ_[h]^[2] (Δ_[(2 : ℝ) • k]^[2] u) y - 4 * Δ_[h]^[2] (Δ_[k]^[2] u) y =
        Δ_[h]^[2] (fun z ↦ Δ_[(2 : ℝ) • k]^[2] u z - 4 * Δ_[k]^[2] u z) y := by
      simp only [fwdDiff_iter_two_apply _ h]
      ring
    rw [e]
    have hks : ‖k‖ ^ s ≤ ρ ^ (s - 3 / 2) * ‖k‖ ^ (3 / 2 : ℝ) := by
      rcases eq_or_ne k 0 with rfl | k0
      · rw [norm_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num), mul_zero]
      · calc ‖k‖ ^ s = ‖k‖ ^ (s - 3 / 2) * ‖k‖ ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_add (norm_pos_iff.2 k0), sub_add_cancel]
          _ ≤ _ := by gcongr <;> linarith
    refine (abs_fwdDiff_iter_le h 2 (B := 4 * (N * ‖k‖ ^ s)) fun j hj ↦ ?_).trans ?_
    · have h5 := abs_fwdDiff_iter_add_self_sub_le k 2 u (y + j • h) (B := N * ‖k‖ ^ s)
        fun i hi ↦ h3 k (by linarith) _ ?_
      · rw [two_smul]
        norm_num at h5 ⊢
        linarith
      · have hj' : (j : ℝ) ≤ 2 := by exact_mod_cast hj
        have hi' : (i : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hi
        have n1 : ‖j • h‖ ≤ 2 * ρ := (norm_nsmul_le).trans (by gcongr)
        have n2 : ‖i • k‖ ≤ 1 * ‖k‖ := (norm_nsmul_le).trans (by gcongr)
        rw [mem_ball, dist_eq_norm] at hy ⊢
        calc ‖y + j • h + i • k - x₀‖ = ‖(y - x₀) + j • h + i • k‖ := by congr 1; abel
          _ ≤ ‖y - x₀‖ + ‖j • h‖ + ‖i • k‖ := norm_add₃_le
          _ < r := by linarith
    · calc _ = 16 * N * ‖k‖ ^ s := by ring
        _ ≤ 16 * N * (ρ ^ (s - 3 / 2) * ‖k‖ ^ (3 / 2 : ℝ)) := by gcongr
        _ = _ := by rw [hB]; ring
  have hsq : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * √2 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hs1 : (1.4 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2 : √2 < 1.5 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hPB : P * ((ρ / 2) ^ (3 / 2 : ℝ))⁻¹ ≤ 3 * B := by
    rw [Real.div_rpow hh0.le zero_le_two, hsq, inv_div]
    have e : P = B * ρ ^ (3 / 2 : ℝ) := by
      rw [hP, hB, mul_assoc, ← Real.rpow_add hh0, sub_add_cancel]
    have hρ' : 0 < ρ ^ (3 / 2 : ℝ) := by positivity
    rw [e, mul_assoc, mul_div_cancel₀ _ hρ'.ne']
    nlinarith
  have hE : ∀ k : E, k ≠ 0 → ‖k‖ < ρ →
      |Δ_[h]^[2] (Δ_[k]^[2] u) y| ≤ 1717 * B * ‖k‖ ^ (3 / 2 : ℝ) := fun k k0 hk ↦ by
    refine (abs_le_rpow_of_forall_abs_sub_mul_le (D := fun k ↦ Δ_[h]^[2] (Δ_[k]^[2] u) y)
      (γ := 3 / 2) (q := 4) (by norm_num) (by rw [hsq]; linarith) hh0
      (by positivity : 0 ≤ 567 * P) (by positivity : 0 ≤ 16 * B) hEA hEB k0 hk).trans ?_
    gcongr
    have h6 : 16 * B / (4 - 2 ^ (3 / 2 : ℝ)) ≤ 16 * B := by
      refine div_le_self (by positivity) ?_
      rw [hsq]; linarith
    linarith
  have hfin := abs_le_rpow_of_forall_abs_sub_two_rpow_mul_le
    (D := fun k ↦ Δ_[h]^[2] (Δ_[k] u) y) (p := 1) (γ := 3 / 2) zero_le_one (by norm_num) hh0
    (by positivity : 0 ≤ 189 * P) (by positivity : 0 ≤ 1717 * B)
    (fun k hk ↦ by simpa only [hP, mul_assoc] using hD k (by linarith)) (fun k hk ↦ ?_) k0 hk
  · refine hfin.trans ?_
    rw [Real.rpow_one, Real.rpow_one, Real.rpow_one]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg k)
    have e1 : 189 * P * (ρ / 2)⁻¹ = 378 * (N * ρ ^ (s - 1)) := by
      have : ρ ^ s = ρ ^ (s - 1) * ρ := by rw [← Real.rpow_add_one hh0.ne', sub_add_cancel]
      rw [hP, this]
      field_simp
      ring
    have e2 : 1717 * B * ρ ^ (3 / 2 - 1 : ℝ) = 1717 * (N * ρ ^ (s - 1)) := by
      rw [hB, mul_assoc, mul_assoc, ← Real.rpow_add hh0]
      congr 3
      ring
    have e3 : 1717 * (N * ρ ^ (s - 1)) / (2 ^ (3 / 2 : ℝ) - 2) ≤ 2 * (1717 * (N * ρ ^ (s - 1))) :=
      by
      rw [div_le_iff₀ (by rw [hsq]; linarith), hsq]
      have : 0 ≤ 1717 * (N * ρ ^ (s - 1)) := by positivity
      nlinarith
    rw [e1, e2]
    have : 0 ≤ N * ρ ^ (s - 1) := by positivity
    linarith
  · rw [Real.rpow_one]
    rcases eq_or_ne k 0 with rfl | k0
    · simp [fwdDiff_iter_two_apply, fwdDiff]
    · rw [hDE]
      exact hE k k0 (by linarith)

/-- A linear bound of a function near a zero bounds its derivative there. -/
private theorem abs_deriv_le_of_bound {φ : ℝ → ℝ} {φ' K δ : ℝ} (hφ : HasDerivAt φ φ' 0) (hδ : 0 < δ)
    (h0 : φ 0 = 0) (hK : 0 ≤ K) (h : ∀ t, |t| < δ → |φ t| ≤ K * |t|) : |φ'| ≤ K := by
  have h1 := HasFDerivAt.le_of_lip' hφ.hasFDerivAt hK (by
    filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with t ht
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    simpa [h0] using h t ht)
  simpa using h1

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
        |Δ_[h]^[2] (fun z ↦ fderiv ℝ u z e) y| ≤ 5000 * N * ‖e‖ * ‖h‖ ^ (s - 1) := by
      intro h hh y hy
      rcases eq_or_ne h 0 with rfl | h0
      · rw [fwdDiff_iter_two_apply]
        simp only [smul_zero, add_zero]
        rw [show ∀ a : ℝ, a - 2 * a + a = 0 from fun a ↦ by ring, abs_zero]
        positivity
      have hh0 := norm_pos_iff.2 h0
      have hy' : ‖y - x₀‖ < r / 256 := by rwa [mem_ball, dist_eq_norm] at hy
      have hpt : ∀ v : E, ‖v‖ ≤ 2 * ‖h‖ → DifferentiableAt ℝ u (y + v) := fun v hv ↦ by
        refine (hDu _ ?_).1
        rw [mem_ball, dist_eq_norm]
        calc ‖y + v - x₀‖ = ‖(y - x₀) + v‖ := by congr 1; abel
          _ ≤ ‖y - x₀‖ + ‖v‖ := norm_add_le _ _
          _ < r / 64 := by linarith
      have hder : ∀ v : E, ‖v‖ ≤ 2 * ‖h‖ →
          HasDerivAt (fun t : ℝ ↦ Δ_[t • e] u (y + v)) (fderiv ℝ u (y + v) e) 0 := fun v hv ↦ by
        have a1 : HasDerivAt (fun t : ℝ ↦ y + v + t • e) e 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (y + v)
        have a2 : HasFDerivAt u (fderiv ℝ u (y + v)) (y + v + (0 : ℝ) • e) := by
          simpa using (hpt v hv).hasFDerivAt
        exact (a2.comp_hasDerivAt (0 : ℝ) a1).sub_const (u (y + v))
      have g0 := hder 0 (by simp)
      have g1 := hder h (by linarith)
      have g2 := hder ((2 : ℝ) • h) (by rw [norm_smul, Real.norm_ofNat])
      rw [add_zero] at g0
      have hφ := (g2.fun_sub (g1.const_mul 2)).fun_add g0
      have hφe : (fun t : ℝ ↦ Δ_[t • e] u (y + (2 : ℝ) • h) - 2 * Δ_[t • e] u (y + h) +
          Δ_[t • e] u y) = fun t ↦ Δ_[h]^[2] (Δ_[t • e] u) y :=
        funext fun t ↦ (fwdDiff_iter_two_apply _ h y).symm
      rw [hφe] at hφ
      rw [fwdDiff_iter_two_apply]
      have hδ : 0 < ‖h‖ / (‖e‖ + 1) := by positivity
      refine (abs_deriv_le_of_bound hφ hδ ?_ (K := 5000 * N * ‖h‖ ^ (s - 1) * ‖e‖) (by positivity)
        fun t ht ↦ ?_).trans (le_of_eq (by ring))
      · rw [zero_smul, fwdDiff_iter_two_apply]
        simp [fwdDiff]
      · have hte : ‖t • e‖ < ‖h‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          rw [lt_div_iff₀ (by positivity)] at ht
          nlinarith [abs_nonneg t, norm_nonneg e]
        refine (abs_fwdDiff_two_fwdDiff_le hs2.le hs3.le hN h3
          (ball_subset_ball (by linarith) hy) (by linarith) hte).trans (le_of_eq ?_)
        rw [norm_smul, Real.norm_eq_abs]
        ring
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
  set K := C₂ * (c₁ + 5000) * (A + N) with hK
  have hK0 : 0 ≤ K := by positivity
  have hU : IsOpen (ball x₀ (r / 2048)) := isOpen_ball
  have hsubU : ball x₀ (r / 2048) ⊆ ball x₀ (r / 64) := ball_subset_ball (by linarith)
  have hα : 0 < s - 2 := by linarith
  have hC1 : ContDiffHolderOn 1 (s - 2) (fderiv ℝ u) (ball x₀ (r / 2048)) := by
    refine ContDiffHolderOn.of_clm_apply hU fun e ↦ (contDiffHolderOn_succ_iff hU).2
      ⟨fun y hy ↦ ((hg e).1 y hy).1.differentiableWithinAt, (contDiffHolderOn_zero_iff hα).2 ?_⟩
    exact fun x hx ↦ ⟨K * ‖e‖, by positivity, _, hU.mem_nhds hx, fun y hy z hz ↦ by
      rw [dist_eq_norm]
      exact (hg e).2 y hy z hz⟩
  have hdiff : ∀ y ∈ ball x₀ (r / 2048), DifferentiableAt ℝ (fderiv ℝ u) y := fun y hy ↦
    (((contDiffHolderOn_succ_iff hU).1 hC1).1 y hy).differentiableAt (hU.mem_nhds hy)
  have happ : ∀ y ∈ ball x₀ (r / 2048), ∀ v e : E,
      fderiv ℝ (fderiv ℝ u) y v e = fderiv ℝ (fun z ↦ fderiv ℝ u z e) y v := fun y hy v e ↦ by
    have h1 := ((hdiff y hy).hasFDerivAt.clm_apply (hasFDerivAt_const e y)).fderiv
    rw [h1]
    simp
  refine ⟨(contDiffHolderOn_succ_iff hU).2
    ⟨fun y hy ↦ (hDu y (hsubU hy)).1.differentiableWithinAt, hC1⟩, fun y hy ↦ ⟨?_, ?_⟩,
      fun y hy y' hy' ↦ ?_⟩
  · refine (hDu y (hsubU hy)).2.trans ?_
    gcongr
    linarith [(by positivity : 0 ≤ C₂ * (c₁ + 5000))]
  · refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v e ↦ ?_
    rw [happ y hy]
    calc _ ≤ ‖fderiv ℝ (fun z ↦ fderiv ℝ u z e) y‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * ‖e‖ * ‖v‖ := by gcongr; exact ((hg e).1 y hy).2
      _ = K * ‖v‖ * ‖e‖ := by ring
      _ ≤ _ := by
        rw [hK]
        gcongr
        linarith
  · refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v e ↦ ?_
    have e1 : (fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) y') v e =
        (fderiv ℝ (fun z ↦ fderiv ℝ u z e) y - fderiv ℝ (fun z ↦ fderiv ℝ u z e) y') v := by
      change fderiv ℝ (fderiv ℝ u) y v e - fderiv ℝ (fderiv ℝ u) y' v e = _
      rw [happ y hy, happ y' hy']
      rfl
    rw [e1]
    calc _ ≤ ‖fderiv ℝ (fun z ↦ fderiv ℝ u z e) y - fderiv ℝ (fun z ↦ fderiv ℝ u z e) y'‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * ‖e‖ * ‖y - y'‖ ^ (s - 2) * ‖v‖ := by gcongr; exact (hg e).2 y hy y' hy'
      _ = K * ‖y - y'‖ ^ (s - 2) * ‖v‖ * ‖e‖ := by ring
      _ ≤ _ := by
        rw [hK]
        gcongr
        linarith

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
