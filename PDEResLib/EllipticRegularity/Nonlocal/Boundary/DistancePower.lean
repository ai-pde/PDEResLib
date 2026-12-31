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
    have : 0 ≤ 8 / M * ‖y‖ ^ 2 := by positivity
    linarith [h y]
  · have h3 : 0 ≤ min (δ (x + y)) M := le_min (hδ _) hM.le
    have h4 : max (δ x + inner ℝ e y) 0 ≤ δ x + ‖y‖ :=
      max_le (by linarith [(abs_le.1 h2).2]) (add_nonneg (hδ x) (norm_nonneg y))
    have h5 : 4 * ‖y‖ ≤ 8 / M * ‖y‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hM]
      nlinarith [norm_nonneg y]
    have h6 : 0 ≤ κ * ‖y‖ ^ 2 := by positivity
    rw [abs_le]
    constructor
    · linarith
    · linarith [min_le_right (δ (x + y)) M, le_max_right (δ x + inner ℝ e y) 0, norm_nonneg y]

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
  have hbβ : 0 ≤ b ^ β := by positivity
  rw [mul_min_of_nonneg _ _ hC]
  -- it suffices to have one constant and the smaller of the powers
  have fin : ∀ K t : ℝ, 0 ≤ t → K ≤ (4 * (1 + κ) ^ 2 + 2) * ρ ^ (-ε) → a ^ β - b ^ β ≤ K * t →
      t ≤ r ^ (2 * s + ε) → t ≤ r ^ β →
      a ^ β - b ^ β ≤ min ((4 * (1 + κ) ^ 2 + 2) * ρ ^ (-ε) * r ^ (2 * s + ε))
        ((4 * (1 + κ) ^ 2 + 2) * ρ ^ (-ε) * r ^ β) := fun K t ht hK h1 h2 h3 ↦ by
    have h4 := h1.trans (mul_le_mul_of_nonneg_right hK ht)
    exact le_min (h4.trans (mul_le_mul_of_nonneg_left h2 hC))
      (h4.trans (mul_le_mul_of_nonneg_left h3 hC))
  have hC1 : 4 * (1 + κ) ^ 2 + 2 ≤ (4 * (1 + κ) ^ 2 + 2) * ρ ^ (-ε) :=
    le_mul_of_one_le_right (by positivity) hX
  rcases le_or_gt r 1 with hr1 | hr1
  · rcases le_or_gt ((4 + 4 * κ) * r) ρ with h | h
    · -- near the point
      have hb2 := hnear h
      have hb0 : 0 < b := by linarith
      have hrb : r ≤ b := by nlinarith
      refine fin κ (r ^ (β + 1)) (by positivity) (by nlinarith [sq_nonneg κ]) ?_
        (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith))
        (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith))
      have h1 : a ^ β ≤ b ^ β * (1 + κ * r ^ 2 / b) ^ β := by
        rw [← Real.mul_rpow hb (by positivity)]
        refine Real.rpow_le_rpow ha (hab.trans_eq ?_) hβ0.le
        field_simp
      have h2 := rpow_one_add_le_one_add_mul_self (s := κ * r ^ 2 / b)
        (by linarith [(by positivity : 0 ≤ κ * r ^ 2 / b)]) hβ0.le hβ1
      have h3 : b ^ β / b ≤ r ^ β / r := by
        rw [← Real.rpow_sub_one hb0.ne', ← Real.rpow_sub_one hr0.ne']
        exact Real.rpow_le_rpow_of_nonpos hr0 hrb (by linarith)
      have h4 : r ^ (β + 1) = r ^ β / r * r ^ 2 := by
        rw [Real.rpow_add_one hr0.ne']
        field_simp
      calc a ^ β - b ^ β ≤ b ^ β * (1 + β * (κ * r ^ 2 / b)) - b ^ β :=
            sub_le_sub_right (h1.trans (mul_le_mul_of_nonneg_left h2 hbβ)) _
        _ = β * (κ * r ^ 2 * (b ^ β / b)) := by ring
        _ ≤ κ * r ^ 2 * (b ^ β / b) := mul_le_of_le_one_left (by positivity) hβ1
        _ ≤ κ * r ^ 2 * (r ^ β / r) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by rw [h4]; ring
    · -- the intermediate range
      have h1 : a ^ β - b ^ β ≤ (1 + κ) * r ^ (2 * β) := by
        have a1 : a ^ β ≤ b ^ β + (κ * r ^ 2) ^ β :=
          (Real.rpow_le_rpow ha hab hβ0.le).trans
            (Real.rpow_add_le_add_rpow hb (by positivity) hβ0.le hβ1)
        have a2 : (κ * r ^ 2) ^ β = κ ^ β * r ^ (2 * β) := by
          rw [Real.mul_rpow hκ (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hr]
          norm_num
        have a3 : κ ^ β ≤ 1 + κ := by
          rcases le_total κ 1 with h' | h'
          · exact (Real.rpow_le_one hκ h' hβ0.le).trans (by linarith)
          · exact (Real.rpow_le_rpow_of_exponent_le h' hβ1).trans (by rw [Real.rpow_one]; linarith)
        have a4 := mul_le_mul_of_nonneg_right a3 (by positivity : 0 ≤ r ^ (2 * β))
        linarith
      have h2 : r ^ (2 * β) ≤ r ^ (2 * s) :=
        Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
      have h3 : 1 ≤ 4 * (1 + κ) * ρ ^ (-ε) * r ^ ε := by
        have a1 : 1 ≤ ((4 + 4 * κ) * r / ρ) ^ ε :=
          Real.one_le_rpow ((one_le_div hρ).2 h.le) hε
        have a2 : ((4 + 4 * κ) * r / ρ) ^ ε = (4 + 4 * κ) ^ ε * (ρ ^ (-ε) * r ^ ε) := by
          rw [Real.div_rpow (by positivity) hρ.le, Real.mul_rpow (by positivity) hr,
            Real.rpow_neg hρ.le]
          ring
        have a3 : (4 + 4 * κ) ^ ε ≤ 4 * (1 + κ) := by
          have := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 4 + 4 * κ)
            (by linarith : ε ≤ 1)
          rw [Real.rpow_one] at this
          linarith
        have a4 := mul_le_mul_of_nonneg_right a3 (by positivity : 0 ≤ ρ ^ (-ε) * r ^ ε)
        rw [a2] at a1
        linarith
      have h4 : r ^ (2 * s) ≤ 4 * (1 + κ) * ρ ^ (-ε) * r ^ (2 * s + ε) := by
        rw [Real.rpow_add hr0]
        have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ r ^ (2 * s))
        linarith
      have h5 : r ^ (2 * β) ≤ r ^ β := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
      refine le_min ?_ ?_
      · refine h1.trans ((mul_le_mul_of_nonneg_left (h2.trans h4) (by linarith)).trans ?_)
        have : 0 ≤ ρ ^ (-ε) * r ^ (2 * s + ε) := by positivity
        linarith
      · refine h1.trans ((mul_le_mul_of_nonneg_left h5 (by linarith)).trans ?_)
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg κ]) (by positivity)
  · -- far away
    refine fin 2 (r ^ β) (by positivity) (by nlinarith [sq_nonneg κ]) ?_
      (Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith)) le_rfl
    have h1 : a ^ β ≤ 2 ^ β * r ^ β := by
      rw [← Real.mul_rpow (by norm_num) hr]
      exact Real.rpow_le_rpow ha (by linarith) hβ0.le
    have h2 : (2 : ℝ) ^ β ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ1
      rwa [Real.rpow_one] at this
    linarith [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ r ^ β)]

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
  have iM := integrable_min_rpow_mul_nlKernel (d := d) (σ := 2 * s) hd hβs
    (by linarith : 2 * s < 2 * s + ε)
  set J := ∫ y : E, min (‖y‖ ^ (2 * s + ε)) (‖y‖ ^ β) * nlKernel d (2 * s) y with hJ
  have hJ0 : 0 ≤ J :=
    integral_nonneg fun y ↦ mul_nonneg (by positivity) (nlKernel_nonneg (2 * s) y)
  have hL0 : 0 < Lam := hl.trans_le hlL
  have h2s : 0 < 2 - 2 * s := by linarith
  set A := 4 * (1 + κ) ^ 2 + 2 with hA
  refine ⟨2 * A * ((2 - 2 * s) * Lam) * J + 1, by positivity,
    fun k δ x e hk hδ hL hx hx1 he h ↦ ?_⟩
  set X := δ x ^ (-ε) with hX
  have hX0 : 0 < X := by positivity
  have hLip : ∀ y, |δ (x + y) - δ x| ≤ ‖y‖ := fun y ↦ by
    have := hL.dist_le_mul (x + y) x
    rwa [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, add_sub_cancel_left,
      Real.norm_eq_abs] at this
  have hin : ∀ y, |inner ℝ e y| ≤ ‖y‖ := fun y ↦
    (abs_real_inner_le_norm e y).trans_eq (by rw [he, one_mul])
  -- the error at one point
  have hpt : ∀ y, |δ (x + y) ^ β - max (δ x + inner ℝ e y) 0 ^ β| ≤
      A * X * min (‖y‖ ^ (2 * s + ε)) (‖y‖ ^ β) := fun y ↦ by
    have a1 := abs_le.1 (h y)
    have a2 := abs_le.1 (hLip y)
    have a3 := abs_le.1 (hin y)
    have a4 : (4 + 4 * κ) * ‖y‖ ≤ δ x → ‖y‖ ≤ δ x / 2 := fun h' ↦ by
      nlinarith [norm_nonneg y, mul_nonneg hκ (norm_nonneg y)]
    rw [abs_le]
    constructor
    · have := rpow_sub_rpow_le_min hs hsβ hβ1 hβs.le hε.le hεs hκ hx hx1 (norm_nonneg y)
        (le_max_right (δ x + inner ℝ e y) 0) (hδ (x + y)) (by linarith)
        (max_le (by linarith) (by positivity)) fun h' ↦ by linarith [a4 h']
      linarith
    · exact rpow_sub_rpow_le_min hs hsβ hβ1 hβs.le hε.le hεs hκ hx hx1 (norm_nonneg y)
        (hδ (x + y)) (le_max_right _ _) (by linarith) (by linarith) fun h' ↦
          le_trans (by linarith [a4 h']) (le_max_left _ _)
  have hEr : ∀ y, |secondDiff (fun z ↦ δ z ^ β) x y - halfSpaceDiff β (δ x) e y| ≤
      2 * A * X * min (‖y‖ ^ (2 * s + ε)) (‖y‖ ^ β) := fun y ↦ by
    have h1 := hpt y
    have h2 := hpt (-y)
    rw [norm_neg, inner_neg_right, ← sub_eq_add_neg, ← sub_eq_add_neg] at h2
    have h3 : secondDiff (fun z ↦ δ z ^ β) x y - halfSpaceDiff β (δ x) e y =
        (δ (x + y) ^ β - max (δ x + inner ℝ e y) 0 ^ β) +
          (δ (x - y) ^ β - max (δ x - inner ℝ e y) 0 ^ β) := by
      rw [secondDiff, halfSpaceDiff]
      ring
    rw [h3]
    exact (abs_add_le _ _).trans (by linarith)
  have hm : Measurable fun y ↦ secondDiff (fun z ↦ δ z ^ β) x y := by
    have := hL.continuous.measurable
    unfold secondDiff
    fun_prop
  have hmh := measurable_halfSpaceDiff β (δ x) e
  obtain ⟨i1, i1'⟩ := hk.integrable_mul_of_le hd (by linarith) hl.le hβs
    (by linarith : 2 * s < 2 * s + ε) (hm.sub hmh).aestronglyMeasurable hEr
  obtain ⟨i2, i2'⟩ := hk.integrable_mul_of_le hd (by linarith) hl.le (p := 2) hβs
    (by linarith) hmh.aestronglyMeasurable (abs_halfSpaceDiff_le hβ0.le hβ1 hx hx1 he.le)
  have hsplit : ∀ w : E → ℝ, (fun y ↦ secondDiff (fun z ↦ δ z ^ β) x y * w y) =
      fun y ↦ (secondDiff (fun z ↦ δ z ^ β) x y - halfSpaceDiff β (δ x) e y) * w y +
        halfSpaceDiff β (δ x) e y * w y := fun w ↦ by
    funext y
    ring
  simp only [Pi.sub_apply] at i1 i1'
  refine ⟨?_, ?_⟩
  · rw [hsplit]
    exact i1'.add i2'
  · rw [linearNonlocal, hsplit, integral_add i1 i2, add_sub_cancel_right, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (iM.const_mul (2 * A * X * ((2 - 2 * s) * Lam)))
      (ae_of_all _ fun y ↦ ?_)).trans ?_
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 := mul_le_mul (hEr y) (hk.abs_le (by linarith) hl.le y) (abs_nonneg _)
        (by positivity)
      linarith
    · rw [integral_const_mul, ← hJ]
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
  refine ⟨i1, i2, e1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX), ?_⟩
  have h4 := h3 k (δ x) e hk hx hx1 he
  have h5 := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hX
  linarith [(abs_le.1 e2).1]

/-- Negative powers of smaller order are smaller near `0`. -/
theorem exists_forall_mul_rpow_le {γ c : ℝ} (hεγ : ε < γ) (hc : 0 < c) (K : ℝ) {ρ₁ : ℝ}
    (hρ₁ : 0 < ρ₁) : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ ρ₁ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
      K * ρ ^ (-ε) ≤ c * ρ ^ (-γ) := by
  have h : Tendsto (fun ρ : ℝ ↦ K * ρ ^ (γ - ε)) (𝓝 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun ρ : ℝ ↦ K * ρ ^ (γ - ε)) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr (by linarith)))
    have h2 := h1.tendsto
    rwa [Real.zero_rpow (by linarith), mul_zero] at h2
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 (h.eventually (gt_mem_nhds hc))
  refine ⟨min (r / 2) ρ₁, lt_min (by linarith) hρ₁, min_le_right _ _, fun ρ hρ hρr ↦ ?_⟩
  have h3 := hr' (y := ρ) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hρ]
    linarith [hρr.trans (min_le_left _ _)])
  have h4 := mul_le_mul_of_nonneg_right h3.le (by positivity : 0 ≤ ρ ^ (-γ))
  rwa [mul_assoc, ← Real.rpow_add hρ, show γ - ε + -γ = -ε by ring] at h4

end EllipticRegularity
