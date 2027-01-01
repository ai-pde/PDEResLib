import PDEResLib.EllipticRegularity.Nonlocal.Boundary.Growth

/-!
# Barriers with the growth `|x − b|^α` at boundary points

Let `b` lie on the sphere of an exterior ball of radius `r₀`. The sum of the barriers of the balls
of radius `2^{−j} r₀` which touch the sphere at `b`, multiplied by `(2^{−j} r₀)^α`, is comparable to
`|x − b|^α` near `b` and is a strict supersolution. It gives the Hölder regularity of solutions at
the boundary with the same exponent as that of the exterior data, for all `α` smaller than the
exponent of the barrier of one ball.

## Main definitions

* `multiscaleBarrier`: the sum of the barriers over the scales `2^{−j} r₀`, `j ≤ n`.

## Main results

* `sum_min_rpow_le`: the bound of the geometric sums.
* `exists_multiscaleBarrier`: the properties of the barrier.
-/

open MeasureTheory Metric Set

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ lam Lam ℓ α β : ℝ}

/-- Finite geometric sums. -/
private theorem sum_range_pow_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, p ^ j ≤ (1 - p)⁻¹ :=
  (summable_geometric_of_lt_one hp hp1).sum_le_tsum _ (fun j _ ↦ pow_nonneg hp j) |>.trans_eq
    (tsum_geometric_of_lt_one hp hp1)

/-- **Geometric sums over the scales** `r 2^{−j}`: `∑ min(r_j^α, s^β r_j^{α−β}) ≤ C s^α` for
`0 < α < β`, uniformly in `r`, `s` and the number of scales. -/
theorem sum_min_rpow_le (hα : 0 < α) (hαβ : α < β) (n : ℕ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∑ j ∈ Finset.range n, min ((r * (1 / 2) ^ j) ^ α) (s ^ β * (r * (1 / 2) ^ j) ^ (α - β)) ≤
      ((1 - (1 / 2 : ℝ) ^ α)⁻¹ + (1 - (1 / 2 : ℝ) ^ (β - α))⁻¹) * s ^ α := by
  have hp : (0 : ℝ) < (1 / 2) ^ α := by positivity
  have hp1 : (1 / 2 : ℝ) ^ α < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hq : (0 : ℝ) < (1 / 2) ^ (β - α) := by positivity
  have hq1 : (1 / 2 : ℝ) ^ (β - α) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  -- the first scale below `s`
  have hex : ∃ m : ℕ, r * (1 / 2) ^ m ≤ s := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hs hr) (one_half_lt_one (α := ℝ))
    exact ⟨m, ((lt_div_iff₀' hr).1 hm).le⟩
  classical
  set m := Nat.find hex
  set f : ℕ → ℝ := fun j ↦ min ((r * (1 / 2) ^ j) ^ α) (s ^ β * (r * (1 / 2) ^ j) ^ (α - β))
  have h1 (i : ℕ) : f (m + i) ≤ ((1 / 2 : ℝ) ^ α) ^ i * s ^ α := by
    refine (min_le_left _ _).trans ?_
    rw [pow_add, ← mul_assoc, Real.mul_rpow (by positivity) (by positivity), mul_comm,
      Real.rpow_pow_comm (by norm_num)]
    gcongr
    exact Nat.find_spec hex
  have h2 (j : ℕ) (hj : j < m) : f (m - 1 - j) ≤ ((1 / 2 : ℝ) ^ (β - α)) ^ j * s ^ α := by
    have h3 : s * ((1 / 2 : ℝ) ^ j)⁻¹ ≤ r * (1 / 2) ^ (m - 1 - j) := by
      rw [mul_inv_le_iff₀ (by positivity), mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      exact (not_le.1 (Nat.find_min hex (by omega : m - 1 < m))).le
    calc _ ≤ s ^ β * (s * ((1 / 2 : ℝ) ^ j)⁻¹) ^ (α - β) := (min_le_right _ _).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)) (by positivity))
      _ = _ := by
        rw [Real.mul_rpow hs.le (by positivity), ← mul_assoc, ← Real.rpow_add hs, add_sub_cancel,
          ← Real.rpow_neg_eq_inv_rpow, neg_sub, ← Real.rpow_pow_comm (by norm_num), mul_comm]
  calc ∑ j ∈ Finset.range n, f j ≤ ∑ j ∈ Finset.range (m + n), f j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ by
          positivity
    _ = ∑ j ∈ Finset.range m, f (m - 1 - j) + ∑ i ∈ Finset.range n, f (m + i) := by
        rw [Finset.sum_range_add, Finset.sum_range_reflect]
    _ ≤ ∑ j ∈ Finset.range m, ((1 / 2 : ℝ) ^ (β - α)) ^ j * s ^ α +
          ∑ i ∈ Finset.range n, ((1 / 2 : ℝ) ^ α) ^ i * s ^ α :=
        add_le_add (Finset.sum_le_sum fun j hj ↦ h2 j (Finset.mem_range.1 hj))
          (Finset.sum_le_sum fun i _ ↦ h1 i)
    _ ≤ _ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, add_comm]
        gcongr
        · exact sum_range_pow_le hp.le hp1 n
        · exact sum_range_pow_le hq.le hq1 m

/-- **The multiscale barrier** at the point `b` of the sphere of radius `r₀` around `a`: the sum
over `j ≤ n` of the barriers of the balls of radius `r_j = 2^{−j} r₀` which touch the sphere from
inside at `b`, multiplied by `r_j^α`. -/
def multiscaleBarrier (ℓ β α r₀ : ℝ) (n : ℕ) (a b x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), ((r₀ * (1 / 2) ^ j) ^ α * exteriorBarrier ℓ β
    ((r₀ * (1 / 2) ^ j)⁻¹ • (x - (b + (1 / 2 : ℝ) ^ j • (a - b)))))

/-- The multiscale barrier is nonnegative. -/
theorem multiscaleBarrier_nonneg (hℓ : 0 ≤ ℓ) {r₀ : ℝ} (hr₀ : 0 < r₀) (n : ℕ) (a b x : E) :
    0 ≤ multiscaleBarrier ℓ β α r₀ n a b x :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (exteriorBarrier_nonneg hℓ β _)

/-- The multiscale barrier is continuous. -/
theorem continuous_multiscaleBarrier (hβ : 0 ≤ β) (r₀ : ℝ) (n : ℕ) (a b : E) :
    Continuous (multiscaleBarrier ℓ β α r₀ n a b) :=
  continuous_finsetSum _ fun j _ ↦ continuous_const.mul
    ((continuous_exteriorBarrier hβ).comp (by fun_prop))

/-- The norm of the rescaled points in the multiscale barrier is `|x − b| / r_j`, up to one. -/
private theorem abs_norm_scale_sub_le {r₀ : ℝ} (hr₀ : 0 < r₀) {a b : E} (hab : dist b a = r₀)
    (j : ℕ) (x : E) : |‖(r₀ * (1 / 2) ^ j)⁻¹ • (x - (b + (1 / 2 : ℝ) ^ j • (a - b)))‖ -
      ‖x - b‖ / (r₀ * (1 / 2) ^ j)| ≤ 1 := by
  have hr : 0 < r₀ * (1 / 2) ^ j := by positivity
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, ← sub_div, abs_div,
    abs_of_pos hr, div_le_one hr]
  refine (abs_norm_sub_norm_le _ _).trans_eq ?_
  rw [sub_add_eq_sub_sub, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm, hab, mul_comm]

/-- **The upper bound of the multiscale barrier** by a multiple of `|x − b|^α`. -/
theorem multiscaleBarrier_le (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hα : 0 < α) (hαβ : α < β) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (n : ℕ) {a b : E} (hab : dist b a = r₀) (x : E) :
    multiscaleBarrier ℓ β α r₀ n a b x ≤
      ((1 - (1 / 2 : ℝ) ^ α)⁻¹ + (1 - (1 / 2 : ℝ) ^ (β - α))⁻¹) * (3 * ‖x - b‖) ^ α := by
  have hβ : 0 < β := hα.trans hαβ
  have hbar (j : ℕ) := (abs_le.1 (abs_norm_scale_sub_le hr₀ hab j x)).2
  rcases (norm_nonneg (x - b)).eq_or_lt with h0 | h0
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun j _ ↦ ?_)) (by
      rw [← h0, mul_zero, Real.zero_rpow hα.ne', mul_zero])
    have h1 := hbar j
    rw [← h0, zero_div, sub_zero] at h1
    rw [exteriorBarrier_eq_zero hℓ hβ h1, mul_zero]
  refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_)
    (sum_min_rpow_le hα hαβ (n + 1) hr₀ (by positivity : 0 < 3 * ‖x - b‖))
  have h1 := hbar j
  set r := r₀ * (1 / 2) ^ j
  have hr : 0 < r := by positivity
  set X := r⁻¹ • (x - (b + (1 / 2 : ℝ) ^ j • (a - b)))
  have hle1 : exteriorBarrier ℓ β X ≤ 1 :=
    (exteriorBarrier_le hℓ hβ.le X).trans (Real.rpow_le_one hℓ hℓ1 hβ.le)
  refine le_min (mul_le_of_le_one_right (by positivity) hle1) ?_
  have h3 : exteriorBarrier ℓ β X ≤ (3 * ‖x - b‖ / r) ^ β := by
    set t := ‖x - b‖ / r
    have ht : 0 < t := by positivity
    rw [mul_div_assoc]
    rcases le_or_gt t 1 with h | h
    · refine exteriorBarrier_le_rpow hℓ hβ.le (by positivity) ?_
      nlinarith [norm_nonneg X]
    · exact hle1.trans (Real.one_le_rpow (by linarith) hβ.le)
  calc _ ≤ r ^ α * (3 * ‖x - b‖ / r) ^ β := by gcongr
    _ = _ := by
      rw [Real.div_rpow (by positivity) hr.le, Real.rpow_sub hr]
      field_simp

/-- **The lower bound of the multiscale barrier**: it is at least a multiple of `|x − b|^α`, up to
the smallest scale. -/
theorem min_rpow_le_multiscaleBarrier (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hα : 0 < α) (hα1 : α ≤ 1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (n : ℕ) {a b : E} (hab : dist b a = r₀) (x : E) :
    min ‖x - b‖ r₀ ^ α ≤
      6 * ℓ⁻¹ ^ β * multiscaleBarrier ℓ β α r₀ n a b x + 3 * (r₀ * (1 / 2) ^ n) ^ α := by
  have hmin : 0 ≤ min ‖x - b‖ r₀ := le_min (norm_nonneg _) hr₀.le
  rw [mul_assoc]
  set W := ℓ⁻¹ ^ β * multiscaleBarrier ℓ β α r₀ n a b x
  have hW : 0 ≤ W := mul_nonneg (by positivity) (multiscaleBarrier_nonneg hℓ.le hr₀ n a b x)
  -- the contribution of one scale
  have hone (j : ℕ) (hj : j ≤ n) (h : 3 * (r₀ * (1 / 2) ^ j) < ‖x - b‖) :
      (r₀ * (1 / 2) ^ j) ^ α ≤ W := by
    have h2 := (abs_le.1 (abs_norm_scale_sub_le hr₀ hab j x)).1
    have h3 := (lt_div_iff₀ (by positivity)).2 h
    have h5 : exteriorBarrier ℓ β ((r₀ * (1 / 2) ^ j)⁻¹ • (x - (b + (1 / 2 : ℝ) ^ j • (a - b)))) =
        ℓ ^ β := exteriorBarrier_eq_of_le (by nlinarith)
    have h4 : (r₀ * (1 / 2) ^ j) ^ α * ℓ ^ β ≤ multiscaleBarrier ℓ β α r₀ n a b x := by
      rw [← h5]
      exact Finset.single_le_sum (f := fun j ↦ (r₀ * (1 / 2) ^ j) ^ α * exteriorBarrier ℓ β
        ((r₀ * (1 / 2) ^ j)⁻¹ • (x - (b + (1 / 2 : ℝ) ^ j • (a - b)))))
        (fun j _ ↦ mul_nonneg (by positivity) (exteriorBarrier_nonneg hℓ.le β _))
        (Finset.mem_range.2 (by omega))
    refine ((le_div_iff₀ (Real.rpow_pos_of_pos hℓ β)).2 h4).trans_eq ?_
    simp only [W, Real.inv_rpow hℓ.le, inv_mul_eq_div]
  have key (m : ℕ) (hm : m ≤ n) :
      ‖x - b‖ ≤ 3 * (r₀ * (1 / 2) ^ m) ∨ min ‖x - b‖ r₀ ^ α ≤ 6 * W := by
    induction m with
    | zero =>
      refine (le_or_gt _ _).imp_right fun h ↦ ?_
      have h1 := hone 0 hm h
      rw [pow_zero, mul_one] at h1
      exact (Real.rpow_le_rpow hmin (min_le_right _ _) hα.le).trans (by linarith)
    | succ m ih =>
      refine (ih (by omega)).elim (fun h0 ↦ (le_or_gt _ _).imp_right fun h ↦ ?_) .inr
      calc _ ≤ (6 * (r₀ * (1 / 2) ^ (m + 1))) ^ α :=
            Real.rpow_le_rpow hmin ((min_le_left _ _).trans (h0.trans_eq (by ring))) hα.le
        _ ≤ 6 * (r₀ * (1 / 2) ^ (m + 1)) ^ α :=
            mul_rpow_le_mul_rpow (by norm_num) (by positivity) hα1
        _ ≤ 6 * W := by gcongr; exact hone _ hm h
  have h0 : 0 ≤ (r₀ * (1 / 2) ^ n) ^ α := by positivity
  rcases key n le_rfl with h | h
  · refine ((Real.rpow_le_rpow hmin ((min_le_left _ _).trans h) hα.le).trans
      (mul_rpow_le_mul_rpow (by norm_num) (by positivity) hα1)).trans (by linarith)
  · linarith

/-- One scale of the multiscale barrier. -/
private theorem exists_isPucciMajorized_scale {r₀ : ℝ} (hr₀ : 0 < r₀)
    (h : ∀ D : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ x : E, 1 < ‖x‖ → ‖x‖ ≤ D →
      IsPucciMajorized σ lam Lam (exteriorBarrier ℓ β) x c) (α D : ℝ) (j : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a b x : E), dist b a = r₀ → r₀ < dist x a →
      dist x a ≤ D → IsPucciMajorized σ lam Lam (fun x ↦ (r₀ * (1 / 2) ^ j) ^ α *
        exteriorBarrier ℓ β ((r₀ * (1 / 2) ^ j)⁻¹ • (x - (b + (1 / 2 : ℝ) ^ j • (a - b)))))
          x c := by
  set r := r₀ * (1 / 2) ^ j with hrdef
  have hr : 0 < r := by positivity
  obtain ⟨c, hc, h⟩ := h ((D + r₀) / r)
  refine ⟨r ^ α * (c / r ^ σ), by positivity, fun a b x hab hx hxD ↦ ?_⟩
  set a' := b + (1 / 2 : ℝ) ^ j • (a - b) with ha'
  have h2 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have haa : dist a' a = r₀ - r := by
    rw [dist_eq_norm, show a' - a = (1 - (1 / 2 : ℝ) ^ j) • (b - a) by rw [ha']; module,
      norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, hab, hrdef]
    ring
  have hn : ‖r⁻¹ • (x - a')‖ = dist x a' / r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), dist_eq_norm, inv_mul_eq_div]
  have h5 := h (r⁻¹ • (x - a')) (by rw [hn, one_lt_div hr]; linarith [dist_triangle x a' a])
    (by rw [hn]; gcongr; linarith [dist_triangle_right x a' a])
  have h6 := IsPucciMajorized.of_comp_affine (a := a')
    (ζ := fun y ↦ exteriorBarrier ℓ β (r⁻¹ • (y - a'))) hr (z := r⁻¹ • (x - a'))
    (by simpa only [add_sub_cancel_left, inv_smul_smul₀ hr.ne'] using h5)
  rw [smul_inv_smul₀ hr.ne', add_sub_cancel] at h6
  simpa only [add_zero] using h6.const_mul_add (Real.rpow_nonneg hr.le α) 0

/-- **The multiscale barrier is a strict supersolution** outside the ball of radius `r₀` around `a`.
The numbers `ℓ` and `β` are the same for all orders in `[σ₀, 2)`, and the constant does not depend
on the number of scales. -/
theorem exists_isPucciMajorized_multiscaleBarrier (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ ℓ β : ℝ, 0 < ℓ ∧ ℓ ≤ 1 ∧ 0 < β ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (α D : ℝ) {r₀ : ℝ}, 0 < r₀ →
      ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (a b x : E), dist b a = r₀ → r₀ < dist x a → dist x a ≤ D →
        IsPucciMajorized σ lam Lam (multiscaleBarrier ℓ β α r₀ n a b) x c := by
  obtain ⟨ℓ, β, hℓ, hℓ4, hβ, h⟩ :=
    exists_isPucciMajorized_exteriorBarrier (d := d) hd hσ₀ hl hlL
  refine ⟨ℓ, β, hℓ, by linarith, hβ, fun σ hσ hσ2 α D r₀ hr₀ ↦ ?_⟩
  choose c hc hj using exists_isPucciMajorized_scale hr₀ (h σ hσ hσ2) α D
  refine ⟨c 0, hc 0, fun n a b x hab hx hxD ↦ ?_⟩
  refine (IsPucciMajorized.sum hlL (Finset.range (n + 1))
    fun j _ ↦ hj j a b x hab hx hxD).mono ?_
  exact Finset.single_le_sum (f := c) (fun j _ ↦ (hc j).le) (Finset.mem_range.2 n.succ_pos)

end EllipticRegularity
