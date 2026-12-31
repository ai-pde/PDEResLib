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
  set p : ℝ := (1 / 2) ^ α
  set q : ℝ := (1 / 2) ^ (β - α)
  have hp : 0 < p := by positivity
  have hp1 : p < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hq : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hP : 0 < (1 - p)⁻¹ := inv_pos.2 (by linarith)
  have hQ : 0 < (1 - q)⁻¹ := inv_pos.2 (by linarith)
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  -- the scales below `s`
  have hsmall : ∀ (n : ℕ) (r : ℝ), 0 < r → r ≤ s →
      ∑ j ∈ Finset.range n, min ((r * (1 / 2) ^ j) ^ α) (s ^ β * (r * (1 / 2) ^ j) ^ (α - β)) ≤
        (1 - p)⁻¹ * s ^ α := fun n r hr hrs ↦ by
    calc _ ≤ ∑ j ∈ Finset.range n, s ^ α * p ^ j := by
          refine Finset.sum_le_sum fun j _ ↦ (min_le_left _ _).trans ?_
          rw [Real.mul_rpow hr.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul
            (by norm_num), mul_comm (j : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
          gcongr
      _ = s ^ α * ∑ j ∈ Finset.range n, p ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ s ^ α * (1 - p)⁻¹ := by
          gcongr
          exact sum_range_pow_le hp.le hp1 n
      _ = _ := mul_comm _ _
  -- the scales above `s`
  have hlarge : ∀ (n : ℕ) (r : ℝ), s < r →
      ∑ j ∈ Finset.range n, min ((r * (1 / 2) ^ j) ^ α) (s ^ β * (r * (1 / 2) ^ j) ^ (α - β)) ≤
        ((1 - p)⁻¹ + (1 - q)⁻¹) * s ^ α - q * (1 - q)⁻¹ * (s ^ β * r ^ (α - β)) := by
    intro n
    have hX : ∀ r : ℝ, s < r → s ^ β * r ^ (α - β) ≤ s ^ α := fun r hrs ↦ by
      calc s ^ β * r ^ (α - β) ≤ s ^ β * s ^ (α - β) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Real.rpow_le_rpow_of_nonpos hs hrs.le (by linarith)
        _ = s ^ α := by rw [← Real.rpow_add hs]; congr 1; ring
    have hq' : (1 - q)⁻¹ = 1 + q * (1 - q)⁻¹ := by
      have : 1 - q ≠ 0 := by linarith
      field_simp
      ring
    induction n with
    | zero =>
      intro r hrs
      have h1 := mul_le_mul_of_nonneg_left (hX r hrs) (by positivity : 0 ≤ q * (1 - q)⁻¹)
      have h2 : q * (1 - q)⁻¹ * s ^ α ≤ (1 - q)⁻¹ * s ^ α := by
        have : 0 ≤ (1 - q)⁻¹ * s ^ α := by positivity
        nlinarith
      simp only [Finset.range_zero, Finset.sum_empty]
      linarith [mul_pos hP hsα]
    | succ n ih =>
      intro r hrs
      have hr : 0 < r := hs.trans hrs
      rw [Finset.sum_range_succ', pow_zero, mul_one]
      have e : ∀ j : ℕ, r * (1 / 2) ^ (j + 1) = r / 2 * (1 / 2) ^ j := fun j ↦ by
        rw [pow_succ]; ring
      simp only [e]
      have h0 := min_le_right (r ^ α) (s ^ β * r ^ (α - β))
      rcases le_or_gt (r / 2) s with h | h
      · have h1 := hsmall n (r / 2) (by positivity) h
        have h2 := mul_le_mul_of_nonneg_left (hX r hrs) hQ.le
        have h3 : (1 - q)⁻¹ * (s ^ β * r ^ (α - β)) = s ^ β * r ^ (α - β) +
            q * (1 - q)⁻¹ * (s ^ β * r ^ (α - β)) := by
          nth_rewrite 1 [hq']
          ring
        linarith
      · have h1 := ih (r / 2) h
        have h2 : r ^ (α - β) = q * (r / 2) ^ (α - β) := by
          rw [show r / 2 = 1 / 2 * r by ring, Real.mul_rpow (by norm_num) hr.le, ← mul_assoc,
            ← Real.rpow_add (by norm_num)]
          simp
        have h3 : (1 - q)⁻¹ * (s ^ β * r ^ (α - β)) =
            q * (1 - q)⁻¹ * (s ^ β * (r / 2) ^ (α - β)) := by rw [h2]; ring
        have h4 : (1 - q)⁻¹ * (s ^ β * r ^ (α - β)) = s ^ β * r ^ (α - β) +
            q * (1 - q)⁻¹ * (s ^ β * r ^ (α - β)) := by
          nth_rewrite 1 [hq']
          ring
        linarith
  rcases le_or_gt r s with h | h
  · refine (hsmall n r hr h).trans ?_
    linarith [mul_pos hQ hsα]
  · refine (hlarge n r h).trans ?_
    have : 0 ≤ q * (1 - q)⁻¹ * (s ^ β * r ^ (α - β)) := by positivity
    linarith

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

/-- **The upper bound of the multiscale barrier** by a multiple of `|x − b|^α`. -/
theorem multiscaleBarrier_le (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hα : 0 < α) (hαβ : α < β) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (n : ℕ) {a b : E} (hab : dist b a = r₀) (x : E) :
    multiscaleBarrier ℓ β α r₀ n a b x ≤
      ((1 - (1 / 2 : ℝ) ^ α)⁻¹ + (1 - (1 / 2 : ℝ) ^ (β - α))⁻¹) * (3 * ‖x - b‖) ^ α := by
  have hβ : 0 < β := hα.trans hαβ
  have hbar : ∀ j : ℕ, 0 < r₀ * (1 / 2) ^ j → ‖(r₀ * (1 / 2) ^ j)⁻¹ • (x - (b + (1 / 2 : ℝ) ^ j •
      (a - b)))‖ ≤ 1 + ‖x - b‖ / (r₀ * (1 / 2) ^ j) := fun j hr ↦ by
    have h1 : ‖(1 / 2 : ℝ) ^ j • (a - b)‖ = r₀ * (1 / 2) ^ j := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm, hab, mul_comm]
    have h2 := norm_sub_le (x - b) ((1 / 2 : ℝ) ^ j • (a - b))
    rw [h1, sub_sub] at h2
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, div_le_iff₀ hr, add_mul,
      div_mul_cancel₀ _ hr.ne']
    linarith
  rcases (norm_nonneg (x - b)).eq_or_lt with h0 | h0
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun j _ ↦ ?_)) (by
      rw [← h0, mul_zero, Real.zero_rpow hα.ne', mul_zero])
    have h1 := hbar j (by positivity)
    rw [← h0, zero_div, add_zero] at h1
    rw [exteriorBarrier_eq_zero hℓ hβ h1, mul_zero]
  refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_)
    (sum_min_rpow_le hα hαβ (n + 1) hr₀ (by positivity : 0 < 3 * ‖x - b‖))
  set r := r₀ * (1 / 2) ^ j
  have hr : 0 < r := by positivity
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have h1 := hbar j hr
  set X := r⁻¹ • (x - (b + (1 / 2 : ℝ) ^ j • (a - b)))
  have hle1 : exteriorBarrier ℓ β X ≤ 1 :=
    (exteriorBarrier_le hℓ hβ.le X).trans (Real.rpow_le_one hℓ hℓ1 hβ.le)
  refine le_min (mul_le_of_le_one_right hrα.le hle1) ?_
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
  have hW := multiscaleBarrier_nonneg (β := β) (α := α) hℓ.le hr₀ n a b x
  have hmin : 0 ≤ min ‖x - b‖ r₀ := le_min (norm_nonneg _) hr₀.le
  have hc : ∀ c : ℝ, 1 ≤ c → c ^ α ≤ c := fun c hc ↦ by
    simpa using Real.rpow_le_rpow_of_exponent_le hc hα1
  -- the contribution of one scale
  have hone : ∀ j ≤ n, 3 * (r₀ * (1 / 2) ^ j) ≤ ‖x - b‖ →
      (r₀ * (1 / 2) ^ j) ^ α ≤ ℓ⁻¹ ^ β * multiscaleBarrier ℓ β α r₀ n a b x := fun j hj h ↦ by
    have hr : 0 < r₀ * (1 / 2 : ℝ) ^ j := by positivity
    have h1 : ‖(1 / 2 : ℝ) ^ j • (a - b)‖ = r₀ * (1 / 2) ^ j := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm, hab, mul_comm]
    have h2 := norm_sub_norm_le (x - b) ((1 / 2 : ℝ) ^ j • (a - b))
    rw [h1, sub_sub] at h2
    have h3 : 2 ≤ ‖(r₀ * (1 / 2) ^ j)⁻¹ • (x - (b + (1 / 2 : ℝ) ^ j • (a - b)))‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, le_div_iff₀ hr]
      linarith
    have h6 : ∀ X : E, 2 ≤ ‖X‖ → exteriorBarrier ℓ β X = ℓ ^ β := fun X hX ↦
      exteriorBarrier_eq_of_le (by nlinarith)
    have h4 : (r₀ * (1 / 2) ^ j) ^ α * ℓ ^ β ≤ multiscaleBarrier ℓ β α r₀ n a b x := by
      rw [← h6 _ h3]
      exact Finset.single_le_sum (f := fun j ↦ (r₀ * (1 / 2) ^ j) ^ α * exteriorBarrier ℓ β
        ((r₀ * (1 / 2) ^ j)⁻¹ • (x - (b + (1 / 2 : ℝ) ^ j • (a - b)))))
        (fun j _ ↦ mul_nonneg (by positivity) (exteriorBarrier_nonneg hℓ.le β _))
        (Finset.mem_range.2 (by omega))
    have h5 : ℓ⁻¹ ^ β * ℓ ^ β = 1 := by
      rw [← Real.mul_rpow (by positivity) hℓ.le, inv_mul_cancel₀ hℓ.ne', Real.one_rpow]
    calc _ = ℓ⁻¹ ^ β * ((r₀ * (1 / 2) ^ j) ^ α * ℓ ^ β) := by
          rw [mul_left_comm, h5, mul_one]
      _ ≤ _ := by gcongr
  have hrn : 0 ≤ (r₀ * (1 / 2) ^ n) ^ α := by positivity
  have h4W : 0 ≤ ℓ⁻¹ ^ β * multiscaleBarrier ℓ β α r₀ n a b x := by positivity
  by_cases hex : ∃ j ≤ n, 3 * (r₀ * (1 / 2) ^ j) ≤ ‖x - b‖
  · classical
    obtain ⟨hj, hjx⟩ := Nat.find_spec hex
    have h1 := hone _ hj hjx
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0, pow_zero, mul_one] at h1
      have h2 := (Real.rpow_le_rpow hmin (min_le_right ‖x - b‖ r₀) hα.le).trans h1
      rw [mul_assoc]
      linarith only [h2, h4W, hrn]
    · have h2 := Nat.find_min hex (Nat.sub_lt h0 one_pos)
      have h3 : ‖x - b‖ < 3 * (r₀ * (1 / 2) ^ (Nat.find hex - 1)) := by
        by_contra h
        exact h2 ⟨by omega, not_lt.1 h⟩
      have h4 : (1 / 2 : ℝ) ^ (Nat.find hex - 1) = 2 * (1 / 2) ^ Nat.find hex := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        rw [hm, Nat.succ_sub_one, pow_succ]; ring
      rw [h4] at h3
      calc _ ≤ (6 * (r₀ * (1 / 2) ^ Nat.find hex)) ^ α :=
            Real.rpow_le_rpow hmin ((min_le_left _ _).trans (by linarith)) hα.le
        _ = 6 ^ α * (r₀ * (1 / 2) ^ Nat.find hex) ^ α :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 6 * (ℓ⁻¹ ^ β * multiscaleBarrier ℓ β α r₀ n a b x) :=
            mul_le_mul (hc 6 (by norm_num)) h1 (by positivity) (by norm_num)
        _ ≤ _ := by rw [mul_assoc]; linarith only [hrn]
  · push Not at hex
    calc _ ≤ (3 * (r₀ * (1 / 2) ^ n)) ^ α :=
          Real.rpow_le_rpow hmin ((min_le_left _ _).trans (hex n le_rfl).le) hα.le
      _ = 3 ^ α * (r₀ * (1 / 2) ^ n) ^ α := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 3 * (r₀ * (1 / 2) ^ n) ^ α := by gcongr; exact hc 3 (by norm_num)
      _ ≤ _ := by rw [mul_assoc]; linarith only [h4W]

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
  have h3 := dist_triangle x a' a
  have h4 := dist_triangle_right x a' a
  have hn : ‖r⁻¹ • (x - a')‖ = dist x a' / r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), dist_eq_norm, inv_mul_eq_div]
  have e1 : (fun z ↦ exteriorBarrier ℓ β (r⁻¹ • (a' + r • z - a'))) = exteriorBarrier ℓ β := by
    funext z
    rw [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
  have h5 : IsPucciMajorized σ lam Lam (exteriorBarrier ℓ β) (r⁻¹ • (x - a')) c := by
    refine h _ ?_ ?_
    · rw [hn, one_lt_div hr]; linarith
    · rw [hn]; gcongr; linarith
  rw [← e1] at h5
  have h6 := IsPucciMajorized.of_comp_affine
    (ζ := fun y ↦ exteriorBarrier ℓ β (r⁻¹ • (y - a'))) hr h5
  rw [smul_inv_smul₀ hr.ne', add_sub_cancel] at h6
  have h7 := h6.const_mul_add (Real.rpow_nonneg hr.le α) 0
  simp only [add_zero] at h7
  exact h7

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
