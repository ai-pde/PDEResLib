import PDEResLib.EllipticRegularity.Nonlocal.Boundary.StableKernel

/-!
# Powers of functions which are close to the distance to a hyperplane

Let `δ ≥ 0` be Lipschitz with constant `1` and let `x` be a point with `ρ = δ(x) ∈ (0, 1]` and
`|δ(x + y) − (ρ + ⟨e, y⟩)₊| ≤ κ |y|²` for all `y`, with a unit vector `e`. For homogeneous kernels
of order `2 s` the operator applied to `δ^s` is bounded by `C ρ^{−ε}`, for each `ε > 0`, and applied
to `δ^β`, `s < β < 2 s`, it is at least `c ρ^{β−2s} − C ρ^{−ε}`. The main example is the distance to
the complement of a domain with interior and exterior balls of a fixed radius.

## Main results

* `IsHalfSpaceLike`: the condition on `δ`.
* `exists_linearNonlocal_rpow_bounds`: the two estimates, with absolute convergence.
* `exists_forall_mul_rpow_le`: `K ρ^{−ε} ≤ c ρ^{−γ}` for small `ρ`, `ε < γ`.
-/

open MeasureTheory Metric Set Filter Topology PDEResLib

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {s β ε κ lam Lam : ℝ} {δ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The function `δ` is close to the positive part of an affine function with unit gradient which
has the same value at `x`, with a quadratic error. -/
def IsHalfSpaceLike (κ : ℝ) (δ : E → ℝ) (x : E) : Prop :=
  ∃ e : E, ‖e‖ = 1 ∧ ∀ y, |δ (x + y) - max (δ x + inner ℝ e y) 0| ≤ κ * ‖y‖ ^ 2

/-- Truncations `min(δ, M)` satisfy the condition where `δ(x) ≤ M/2`. -/
theorem IsHalfSpaceLike.min_const {x : E} (h : IsHalfSpaceLike κ δ x) (hκ : 0 ≤ κ)
    (hδ : ∀ z, 0 ≤ δ z) (hL : LipschitzWith 1 δ) {M : ℝ} (hM : 0 < M) (hx : δ x ≤ M / 2) :
    IsHalfSpaceLike (κ + 8 / M) (fun z ↦ min (δ z) M) x := by
  obtain ⟨e, he, h⟩ := h
  refine ⟨e, he, fun y ↦ ?_⟩
  have h1 : δ (x + y) ≤ δ x + ‖y‖ := by
    have := (le_abs_self _).trans (hL.dist_le_mul (x + y) x)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_left] at this
    linarith
  have h2 := (abs_real_inner_le_norm e y).trans_eq (by rw [he, one_mul])
  simp only
  rw [min_eq_left (by linarith : δ x ≤ M), add_mul]
  rcases lt_or_ge ‖y‖ (M / 2) with hy | hy
  · rw [min_eq_left (by linarith)]
    linarith [h y, (by positivity : 0 ≤ 8 / M * ‖y‖ ^ 2)]
  · have h3 : 0 ≤ min (δ (x + y)) M := le_min (hδ _) hM.le
    have h4 : max (δ x + inner ℝ e y) 0 ≤ δ x + ‖y‖ :=
      max_le (by linarith [(abs_le.1 h2).2]) (add_nonneg (hδ x) (norm_nonneg y))
    have h5 : 4 * ‖y‖ ≤ 8 / M * ‖y‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hM]
      nlinarith [norm_nonneg y]
    have h6 : 0 ≤ κ * ‖y‖ ^ 2 := by positivity
    exact abs_le.2 ⟨by linarith, by
      linarith [min_le_right (δ (x + y)) M, le_max_right (δ x + inner ℝ e y) 0, norm_nonneg y]⟩

/-- Differences of powers of `a ≤ b + κ r²`, where `b` is not small compared with `r`. -/
private theorem rpow_sub_rpow_le_of_le (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hκ : 0 ≤ κ) {r a b : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hrb : r ≤ b) (hab : a ≤ b + κ * r ^ 2) :
    a ^ β - b ^ β ≤ κ * r ^ (β + 1) := by
  have hb : 0 < b := hr.trans_le hrb
  have h1 : a ^ β ≤ b ^ β * (1 + κ * r ^ 2 / b) ^ β := by
    rw [← Real.mul_rpow hb.le (by positivity), mul_add, mul_one, mul_div_cancel₀ _ hb.ne']
    exact Real.rpow_le_rpow ha hab hβ0
  have h2 := rpow_one_add_le_one_add_mul_self (s := κ * r ^ 2 / b)
    (by linarith [(by positivity : 0 ≤ κ * r ^ 2 / b)]) hβ0 hβ1
  have h3 : b ^ (β - 1) ≤ r ^ (β - 1) := Real.rpow_le_rpow_of_nonpos hr hrb (by linarith)
  calc a ^ β - b ^ β ≤ b ^ β * (1 + β * (κ * r ^ 2 / b)) - b ^ β :=
        sub_le_sub_right (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) _
    _ = β * (κ * r ^ 2 * b ^ (β - 1)) := by rw [Real.rpow_sub_one hb.ne']; ring
    _ ≤ κ * r ^ 2 * b ^ (β - 1) := mul_le_of_le_one_left (by positivity) hβ1
    _ ≤ κ * r ^ 2 * r ^ (β - 1) := by gcongr
    _ = _ := by
        rw [mul_assoc, ← Real.rpow_two, ← Real.rpow_add hr]
        ring_nf

/-- Differences of powers of `a ≤ b + κ r²`, without a lower bound for `b`. -/
private theorem rpow_sub_rpow_le_rpow_two_mul (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hκ : 0 ≤ κ)
    {r a b : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b + κ * r ^ 2) :
    a ^ β - b ^ β ≤ (1 + κ) * r ^ (2 * β) := by
  have h3 : κ ^ β ≤ 1 + κ := by
    calc κ ^ β ≤ (1 + κ) ^ β := Real.rpow_le_rpow hκ (by linarith) hβ0
      _ ≤ 1 + κ := Real.rpow_le_self_of_one_le (by linarith) hβ1
  calc a ^ β - b ^ β ≤ (κ * r ^ 2) ^ β := sub_le_iff_le_add'.2
        ((Real.rpow_le_rpow ha hab hβ0).trans
          (Real.rpow_add_le_add_rpow hb (by positivity) hβ0 hβ1))
    _ = κ ^ β * r ^ (2 * β) := by
        rw [Real.mul_rpow hκ (by positivity), ← Real.rpow_two, ← Real.rpow_mul hr]
    _ ≤ _ := by gcongr

/-- **Differences of powers** of two nearby numbers `a ≤ b + κ r²`, in terms of the distance `r` and
the size `ρ` of `b` for small `r`. -/
theorem rpow_sub_rpow_le_min (hs : 0 < s) (hsβ : s ≤ β) (hβ1 : β ≤ 1) (hβs : β ≤ 2 * s)
    (hε : 0 ≤ ε) (hεs : ε ≤ 1 - s) (hκ : 0 ≤ κ) {ρ r a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b + κ * r ^ 2) (haρ : a ≤ ρ + r)
    (hnear : (4 + 4 * κ) * r ≤ ρ → ρ / 2 ≤ b) :
    a ^ β - b ^ β ≤ (4 * (1 + κ) ^ 2 + 2) * ρ ^ (-ε) * min (r ^ (2 * s + ε)) (r ^ β) := by
  have hβ0 : 0 < β := hs.trans_le hsβ
  have hX : 1 ≤ ρ ^ (-ε) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
  have hC : 0 ≤ (4 * (1 + κ) ^ 2 + 2) * ρ ^ (-ε) := by positivity
  rcases hr.eq_or_lt with rfl | hr0
  · have : a ^ β ≤ b ^ β := Real.rpow_le_rpow ha (by linarith) hβ0.le
    have h0 : 0 ≤ min ((0 : ℝ) ^ (2 * s + ε)) (0 ^ β) :=
      le_min (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg le_rfl _)
    linarith [mul_nonneg hC h0]
  have hC1 : 4 * (1 + κ) ^ 2 + 2 ≤ (4 * (1 + κ) ^ 2 + 2) * ρ ^ (-ε) :=
    le_mul_of_one_le_right (by positivity) hX
  rcases le_or_gt r 1 with hr1 | hr1
  · rcases le_or_gt ((4 + 4 * κ) * r) ρ with h | h
    · -- near the point
      have hrb : r ≤ b := by nlinarith [hnear h]
      refine (rpow_sub_rpow_le_of_le hβ0.le hβ1 hκ hr0 ha hrb hab).trans
        (mul_le_mul (by nlinarith [sq_nonneg κ]) (le_min ?_ ?_) (by positivity) hC) <;>
      exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
    · -- the intermediate range
      have h1 := rpow_sub_rpow_le_rpow_two_mul hβ0.le hβ1 hκ hr ha hb hab
      have h2 : r ^ (2 * β) ≤ r ^ (2 * s) :=
        Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
      have h3 : 1 ≤ 4 * (1 + κ) * ρ ^ (-ε) * r ^ ε := by
        calc 1 ≤ ((4 + 4 * κ) * r / ρ) ^ ε := Real.one_le_rpow ((one_le_div hρ).2 h.le) hε
          _ = (4 + 4 * κ) ^ ε * (ρ ^ (-ε) * r ^ ε) := by
              rw [Real.div_rpow (by positivity) hρ.le, Real.mul_rpow (by positivity) hr,
                Real.rpow_neg hρ.le]
              ring
          _ ≤ (4 + 4 * κ) * (ρ ^ (-ε) * r ^ ε) := by
              gcongr
              exact Real.rpow_le_self_of_one_le (by linarith) (by linarith)
          _ = _ := by ring
      have h4 : r ^ (2 * s) ≤ 4 * (1 + κ) * ρ ^ (-ε) * r ^ (2 * s + ε) := by
        rw [Real.rpow_add hr0]
        linarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ r ^ (2 * s))]
      have h5 : r ^ (2 * β) ≤ r ^ β := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
      rw [mul_min_of_nonneg _ _ hC]
      refine le_min ?_ ?_
      · refine h1.trans ((mul_le_mul_of_nonneg_left (h2.trans h4) (by linarith)).trans ?_)
        linarith [(by positivity : 0 ≤ ρ ^ (-ε) * r ^ (2 * s + ε))]
      · refine h1.trans ((mul_le_mul_of_nonneg_left h5 (by linarith)).trans ?_)
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg κ]) (by positivity)
  · -- far away
    have h2 : (2 : ℝ) ^ β ≤ 2 := Real.rpow_le_self_of_one_le one_le_two hβ1
    calc a ^ β - b ^ β ≤ (2 * r) ^ β := (sub_le_self _ (by positivity)).trans
          (Real.rpow_le_rpow ha (by linarith) hβ0.le)
      _ = 2 ^ β * r ^ β := Real.mul_rpow zero_le_two hr
      _ ≤ _ := mul_le_mul (h2.trans (by nlinarith [sq_nonneg κ]))
          (le_min (Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith)) le_rfl) (by positivity) hC

/-- The powers of `δ` and of the positive part of the affine function at one point. -/
private theorem abs_rpow_sub_max_rpow_le (hs : 0 < s) (hsβ : s ≤ β) (hβ1 : β ≤ 1)
    (hβs : β ≤ 2 * s) (hε : 0 ≤ ε) (hεs : ε ≤ 1 - s) (hκ : 0 ≤ κ) {x e : E} (hδ : ∀ z, 0 ≤ δ z)
    (hL : LipschitzWith 1 δ) (hx : 0 < δ x) (hx1 : δ x ≤ 1) (he : ‖e‖ = 1)
    (h : ∀ y, |δ (x + y) - max (δ x + inner ℝ e y) 0| ≤ κ * ‖y‖ ^ 2) (y : E) :
    |δ (x + y) ^ β - max (δ x + inner ℝ e y) 0 ^ β| ≤
      (4 * (1 + κ) ^ 2 + 2) * δ x ^ (-ε) * min (‖y‖ ^ (2 * s + ε)) (‖y‖ ^ β) := by
  have a1 := abs_le.1 (h y)
  have a2 := hL.dist_le_mul (x + y) x
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, add_sub_cancel_left,
    Real.norm_eq_abs] at a2
  replace a2 := abs_le.1 a2
  have a3 := abs_le.1 ((abs_real_inner_le_norm e y).trans_eq (by rw [he, one_mul]))
  have a4 (h' : (4 + 4 * κ) * ‖y‖ ≤ δ x) : ‖y‖ ≤ δ x / 2 := by
    nlinarith [norm_nonneg y, mul_nonneg hκ (norm_nonneg y)]
  have b1 := rpow_sub_rpow_le_min hs hsβ hβ1 hβs hε hεs hκ hx hx1 (norm_nonneg y)
    (le_max_right (δ x + inner ℝ e y) 0) (hδ (x + y)) (by linarith)
    (max_le (by linarith) (by positivity)) fun h' ↦ by linarith [a4 h']
  have b2 := rpow_sub_rpow_le_min hs hsβ hβ1 hβs hε hεs hκ hx hx1 (norm_nonneg y)
    (hδ (x + y)) (le_max_right (δ x + inner ℝ e y) 0) (by linarith) (by linarith) fun h' ↦
      le_trans (by linarith [a4 h']) (le_max_left _ _)
  exact abs_le.2 ⟨by linarith, b2⟩

/-- **The operator applied to `δ^β`**, `s ≤ β < 2 s`, compared with the half-space: the integrals
converge absolutely, and the difference is at most `C ρ^{−ε}`. -/
theorem exists_abs_linearNonlocal_rpow_sub_le (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hsβ : s ≤ β) (hβ1 : β ≤ 1) (hβs : β < 2 * s) (hε : 0 < ε) (hεs : ε ≤ 1 - s) (hκ : 0 ≤ κ)
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k δ : E → ℝ) (x e : E), IsStableKernel (2 * s) lam Lam k →
      (∀ z, 0 ≤ δ z) → LipschitzWith 1 δ → 0 < δ x → δ x ≤ 1 → ‖e‖ = 1 →
      (∀ y, |δ (x + y) - max (δ x + inner ℝ e y) 0| ≤ κ * ‖y‖ ^ 2) →
      (Integrable fun y ↦ secondDiff (fun z ↦ δ z ^ β) x y * nlKernel d (2 * s) y) ∧
        |linearNonlocal (fun _ ↦ k) (fun z ↦ δ z ^ β) x - ∫ y, halfSpaceDiff β (δ x) e y * k y| ≤
          C * δ x ^ (-ε) := by
  have hβ0 : 0 < β := hs.trans_le hsβ
  set J := ∫ y : E, min (‖y‖ ^ (2 * s + ε)) (‖y‖ ^ β) * nlKernel d (2 * s) y
  have hJ0 : 0 ≤ J :=
    integral_nonneg fun y ↦ mul_nonneg (by positivity) (nlKernel_nonneg (2 * s) y)
  have hL0 : 0 < Lam := hl.trans_le hlL
  have h2s : 0 < 2 - 2 * s := by linarith
  set A := 4 * (1 + κ) ^ 2 + 2
  refine ⟨2 * A * ((2 - 2 * s) * Lam) * J + 1, by positivity,
    fun k δ x e hk hδ hL hx hx1 he h ↦ ?_⟩
  set X := δ x ^ (-ε)
  have hX0 : 0 < X := by positivity
  have hpt := abs_rpow_sub_max_rpow_le hs hsβ hβ1 hβs.le hε.le hεs hκ hδ hL hx hx1 he h
  have hEr (y : E) : |secondDiff (fun z ↦ δ z ^ β) x y - halfSpaceDiff β (δ x) e y| ≤
      2 * A * X * min (‖y‖ ^ (2 * s + ε)) (‖y‖ ^ β) := by
    have h2 := hpt (-y)
    rw [norm_neg, inner_neg_right, ← sub_eq_add_neg, ← sub_eq_add_neg] at h2
    have h3 : secondDiff (fun z ↦ δ z ^ β) x y - halfSpaceDiff β (δ x) e y =
        (δ (x + y) ^ β - max (δ x + inner ℝ e y) 0 ^ β) +
          (δ (x - y) ^ β - max (δ x - inner ℝ e y) 0 ^ β) := by
      rw [secondDiff, halfSpaceDiff]
      ring
    rw [h3]
    exact (abs_add_le _ _).trans (by linarith [hpt y])
  have hm : Measurable fun y ↦ secondDiff (fun z ↦ δ z ^ β) x y := by
    have := hL.continuous.measurable
    unfold secondDiff
    fun_prop
  have hmh := measurable_halfSpaceDiff β (δ x) e
  obtain ⟨i1, i1'⟩ := hk.integrable_mul_of_le hd (by linarith) hl.le hβs
    (by linarith : 2 * s < 2 * s + ε) (hm.sub hmh).aestronglyMeasurable hEr
  obtain ⟨i2, i2'⟩ := hk.integrable_mul_of_le hd (by linarith) hl.le (p := 2) hβs
    (by linarith) hmh.aestronglyMeasurable (abs_halfSpaceDiff_le hβ0.le hβ1 hx hx1 he.le)
  simp only [Pi.sub_apply, sub_mul] at i1 i1'
  have i3 := i1.add i2
  have i3' := i1'.add i2'
  simp only [Pi.add_def, sub_add_cancel] at i3 i3'
  refine ⟨i3', ?_⟩
  rw [linearNonlocal, ← integral_sub i3 i2]
  simp only [← sub_mul]
  refine (hk.abs_integral_mul_le hd (by linarith) hl.le hβs (by linarith) (by positivity)
    hEr).trans ?_
  linarith

/-- **The operator applied to powers of `δ`.** For `s < β < 2 s`, `β ≤ 1`, and `ε > 0` small:
`|L δ^s(x)| ≤ C ρ^{−ε}` and `L δ^β(x) ≥ c ρ^{β−2s} − C ρ^{−ε}` where `ρ = δ(x) ≤ 1`. -/
theorem exists_linearNonlocal_rpow_bounds (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hsβ : s < β) (hβ1 : β ≤ 1) (hβs : β < 2 * s) (hε : 0 < ε) (hεs : ε ≤ 1 - s) (hκ : 0 ≤ κ)
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (k δ : E → ℝ) (x : E), IsStableKernel (2 * s) lam Lam k →
      (∀ z, 0 ≤ δ z) → LipschitzWith 1 δ → 0 < δ x → δ x ≤ 1 → IsHalfSpaceLike κ δ x →
      (Integrable fun y ↦ secondDiff (fun z ↦ δ z ^ s) x y * nlKernel d (2 * s) y) ∧
      (Integrable fun y ↦ secondDiff (fun z ↦ δ z ^ β) x y * nlKernel d (2 * s) y) ∧
        |linearNonlocal (fun _ ↦ k) (fun z ↦ δ z ^ s) x| ≤ C * δ x ^ (-ε) ∧
          c * δ x ^ (β - 2 * s) - C * δ x ^ (-ε) ≤
            linearNonlocal (fun _ ↦ k) (fun z ↦ δ z ^ β) x := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_abs_linearNonlocal_rpow_sub_le (d := d) hd hs hs1 le_rfl hs1.le
    (by linarith : s < 2 * s) hε hεs hκ hl hlL
  obtain ⟨C₂, hC₂, h2⟩ := exists_abs_linearNonlocal_rpow_sub_le (d := d) hd hs hs1 hsβ.le hβ1 hβs hε
    hεs hκ hl hlL
  obtain ⟨c, hc, h3⟩ := exists_le_integral_halfSpace (d := d) (Lam := Lam) hd hs hs1 hl hsβ hβ1 hβs
  refine ⟨c, max C₁ C₂, hc, lt_max_of_lt_left hC₁, fun k δ x hk hδ hL hx hx1 ⟨e, he, h⟩ ↦ ?_⟩
  obtain ⟨i1, e1⟩ := h1 k δ x e hk hδ hL hx hx1 he h
  obtain ⟨i2, e2⟩ := h2 k δ x e hk hδ hL hx hx1 he h
  rw [hk.integral_halfSpace_eq_zero hd hs hs1 hl.le hx hx1 he.le, sub_zero] at e1
  have hX : 0 ≤ δ x ^ (-ε) := by positivity
  exact ⟨i1, i2, e1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX), by
    linarith [(abs_le.1 e2).1, h3 k (δ x) e hk hx hx1 he,
      mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hX]⟩

/-- Negative powers of smaller order are smaller near `0`. -/
theorem exists_forall_mul_rpow_le {γ c : ℝ} (hεγ : ε < γ) (hc : 0 < c) (K : ℝ) {ρ₁ : ℝ}
    (hρ₁ : 0 < ρ₁) : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ ρ₁ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
      K * ρ ^ (-ε) ≤ c * ρ ^ (-γ) := by
  have h := ((Real.continuousAt_rpow_const 0 (γ - ε) (.inr (by linarith))).tendsto.const_mul
    K).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [Real.zero_rpow (by linarith), mul_zero] at h
  obtain ⟨r, hr, hr'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (h.eventually (gt_mem_nhds hc))
  refine ⟨min r ρ₁, lt_min hr hρ₁, min_le_right _ _, fun ρ hρ hρr ↦ ?_⟩
  have h3 : K * ρ ^ (γ - ε) < c := hr' ⟨hρ, hρr.trans (min_le_left _ _)⟩
  have h4 := mul_le_mul_of_nonneg_right h3.le (by positivity : 0 ≤ ρ ^ (-γ))
  rwa [mul_assoc, ← Real.rpow_add hρ, show γ - ε + -γ = -ε by ring] at h4

end EllipticRegularity
