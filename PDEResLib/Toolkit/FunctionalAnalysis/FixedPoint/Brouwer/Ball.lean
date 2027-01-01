import PDEResLib.Toolkit.FunctionalAnalysis.FixedPoint.Brouwer.NoRetraction
import PDEResLib.Toolkit.Calculus.Cutoffs.SmoothApprox

/-!
# Brouwer's fixed point theorem on the closed unit ball of `ℝⁿ`

This follows Evans §8.1.4(c) (`pde_latex/PDE/Methods/FixedPoint/BrouwerFixedPoint.tex`), with
two changes.

* Step 1 (no smooth retraction) is `FixedPoint.Brouwer.no_C1_retraction`.
* Steps 3–4 are reorganized. We smooth the map `u` rather than the retraction.
  - If a `C^∞` map `g` of the ball into itself has no fixed point, the ray retraction built from
    `g` is explicitly `C¹` near the closed ball. It is `r x = x + s(x) (x - g x)`, where
    `s(x) ≥ 0` is the root of a quadratic. So smooth maps have fixed points.
  - A `C^∞` map `G` that is `η`-close to `u` (`PDEResLib.exists_contDiff_near`,
    `Toolkit/Calculus/Cutoffs/SmoothApprox.lean`) gives a fixed point `x` of `(1 + η)⁻¹ • G`, and
    `‖u x - x‖ ≤ 2 η`. By compactness `u` has a fixed point.

## Main statements

* `exists_mem_closedBall_fixedPoint_of_mapsTo`: Brouwer's theorem on the closed unit ball;
* `not_exists_retraction`: no continuous retraction of the closed ball onto the sphere (the
  continuous version of `no_C1_retraction`, deduced from Brouwer).
-/

open Set Metric
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace FixedPoint.Brouwer

variable {n : ℕ}

/-- The ray retraction attached to a map without fixed points has norm one and fixes the sphere.
Here `a = ⟪x, d⟫`, `b = ‖d‖²` and `ρ = a² - b (‖x‖² - 1)`, with `d = x - g x`. -/
private theorem norm_retraction_eq_one {x d : EuclideanSpace ℝ (Fin n)} (hb : 0 < ‖d‖ ^ 2)
    (hρ : 0 ≤ inner ℝ (x) (d) ^ 2 - ‖d‖ ^ 2 * (‖x‖ ^ 2 - 1)) :
    ‖x + ((-inner ℝ (x) (d) + Real.sqrt (inner ℝ (x) (d) ^ 2 - ‖d‖ ^ 2 * (‖x‖ ^ 2 - 1))) /
        ‖d‖ ^ 2) • d‖ = 1 := by
  set a := inner ℝ (x) (d)
  set b := ‖d‖ ^ 2
  set q := Real.sqrt (a ^ 2 - b * (‖x‖ ^ 2 - 1))
  have hq : q ^ 2 = a ^ 2 - b * (‖x‖ ^ 2 - 1) := Real.sq_sqrt hρ
  set s := (-a + q) / b
  have hs : b * s ^ 2 + 2 * a * s + (‖x‖ ^ 2 - 1) = 0 := by
    simp only [s]
    field_simp
    nlinarith [hq]
  have hsq : ‖x + s • d‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    nlinarith [hs]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])

/-- A `C^∞` map of `ℝⁿ` that maps the closed unit ball into itself has a fixed point there. If not,
the ray from `g x` through `x` leaves the ball at a point depending smoothly on `x`, which gives a
`C¹` retraction onto the sphere. -/
private theorem exists_fixedPoint_of_contDiff
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : ContDiff ℝ ∞ g)
    (hmaps : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖g x‖ ≤ 1) :
    ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, g x = x := by
  by_contra! hno
  let d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ x - g x
  let a : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ inner ℝ x (d x)
  let b : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖d x‖ ^ 2
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ a x ^ 2 - b x * (‖x‖ ^ 2 - 1)
  have hd : ContDiff ℝ 1 d := contDiff_id.sub (hg.of_le (by norm_num))
  have ha : ContDiff ℝ 1 a := contDiff_id.inner ℝ hd
  have hb : ContDiff ℝ 1 b := hd.norm_sq ℝ
  have hρ : ContDiff ℝ 1 ρ :=
    (ha.pow 2).sub (hb.mul ((contDiff_norm_sq ℝ).sub contDiff_const))
  have hb0 : ∀ x ∈ closedBall 0 1, 0 < b x := fun x hx ↦
    pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hno x hx).symm)) 2
  have hx1 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖x‖ ^ 2 ≤ 1 := fun x hx ↦
    pow_le_one₀ (norm_nonneg x) (mem_closedBall_zero_iff.1 hx)
  -- `2 a = ‖x‖² - ‖g x‖² + b`, so `a > 0` on the sphere
  have h2a : ∀ x ∈ closedBall 0 1, ‖x‖ ^ 2 - 1 + b x ≤ 2 * a x := fun x hx ↦ by
    have h := pow_le_one₀ (n := 2) (norm_nonneg _) (hmaps x hx)
    simp only [a, b, d, inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real]
    linarith
  have hBU : closedBall 0 1 ⊆ {x | 0 < ρ x} ∩ {x | 0 < b x} := fun x hx ↦ by
    refine ⟨?_, hb0 x hx⟩
    rcases (hx1 x hx).lt_or_eq with h | h
    · exact (mul_pos (hb0 x hx) (sub_pos.2 h)).trans_le (by
        change b x * (1 - ‖x‖ ^ 2) ≤ a x ^ 2 - b x * (‖x‖ ^ 2 - 1)
        linarith [sq_nonneg (a x)])
    · have : 0 < a x := by linarith [h2a x hx, hb0 x hx]
      simpa [ρ, h] using pow_pos this 2
  refine no_C1_retraction (r := fun x ↦ x + ((-a x + Real.sqrt (ρ x)) / b x) • d x)
    ((isOpen_lt continuous_const hρ.continuous).inter (isOpen_lt continuous_const hb.continuous))
    hBU (fun x hx ↦ ?_)
    (fun x hx ↦ norm_retraction_eq_one (hBU (ball_subset_closedBall hx)).2
      (hBU (ball_subset_closedBall hx)).1.le) fun x hx ↦ ?_
  · exact (contDiffAt_id.add (((ha.contDiffAt.neg.add (hρ.contDiffAt.sqrt hx.1.ne')).div
      hb.contDiffAt hx.2.ne').smul hd.contDiffAt)).contDiffWithinAt
  · have hxB := sphere_subset_closedBall hx
    have h1 : ‖x‖ = 1 := by simpa using hx
    have : 0 < a x := by have := h2a x hxB; rw [h1] at this; linarith [hb0 x hxB]
    simp [ρ, h1, Real.sqrt_sq this.le]

/-- **Brouwer's fixed point theorem** for the closed unit ball of `ℝⁿ`. -/
theorem exists_mem_closedBall_fixedPoint_of_mapsTo
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousOn f (closedBall 0 1)) (hmaps : MapsTo f (closedBall 0 1) (closedBall 0 1)) :
    ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f x = x := by
  by_contra! hno
  -- the minimal displacement `‖f x₀ - x₀‖ > 0`
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
    (nonempty_closedBall.mpr zero_le_one) (hf.sub continuousOn_id).norm
  have hpos : 0 < ‖f x₀ - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 (hno x₀ hx₀))
  obtain ⟨η, hη, hη2⟩ : ∃ η > 0, 2 * η < ‖f x₀ - x₀‖ :=
    ⟨‖f x₀ - x₀‖ / 3, by linarith, by linarith⟩
  -- a smooth `η`-approximation `G`; a fixed point of `(1 + η)⁻¹ • G` is moved at most `2 η` by `f`
  obtain ⟨G, hG, hGf⟩ := PDEResLib.exists_contDiff_near (isCompact_closedBall 0 1) hf hη
  have hη1 : 0 < 1 + η := by positivity
  obtain ⟨x, hx, hfix⟩ := exists_fixedPoint_of_contDiff (hG.const_smul (1 + η)⁻¹) fun x hx ↦ by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hη1.le, inv_mul_le_one₀ hη1]
    linarith [norm_le_norm_sub_add (G x) (f x), hGf x hx, mem_closedBall_zero_iff.1 (hmaps hx)]
  have hGx : G x - x = η • x := by
    rw [(inv_smul_eq_iff₀ hη1.ne').1 hfix, add_smul, one_smul, add_sub_cancel_left]
  have h1 : ‖f x - x‖ ≤ ‖G x - f x‖ + ‖η • x‖ := by
    rw [← hGx, norm_sub_rev (G x)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [norm_smul, Real.norm_of_nonneg hη.le] at h1
  have h2 := mul_le_of_le_one_right hη.le (mem_closedBall_zero_iff.1 hx)
  have h3 : ‖f x₀ - x₀‖ ≤ ‖f x - x‖ := hmin hx
  linarith [hGf x hx]

/-- **No continuous retraction of the closed ball onto the sphere.** There is no continuous
`r : B̄ → S` with `r = id` on `S`, for the closed unit ball `B̄` and the unit sphere `S` of `ℝⁿ`.
From Brouwer: `x ↦ −r(x)` maps `B̄` into `S ⊂ B̄`, so it has a fixed point `x = −r(x)`, which
lies on `S`; then `r(x) = x = −x`, so `x = 0 ∉ S`. -/
theorem not_exists_retraction (n : ℕ) :
    ¬ ∃ r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContinuousOn r (closedBall 0 1) ∧ MapsTo r (closedBall 0 1) (sphere 0 1) ∧
        ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, r x = x := by
  rintro ⟨r, hr, hmaps, hid⟩
  obtain ⟨x, hx, hfx⟩ :=
    exists_mem_closedBall_fixedPoint_of_mapsTo (f := fun x ↦ -r x) hr.neg
      fun y hy ↦ by
    have := hmaps hy
    rw [mem_sphere_zero_iff_norm] at this
    rw [mem_closedBall_zero_iff, norm_neg, this]
  have hxs : x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    have := hmaps hx
    rw [mem_sphere_zero_iff_norm] at this ⊢
    rw [← hfx, norm_neg, this]
  have hx0 : x = 0 := by
    have h2 : -x = x := by simpa only [hid x hxs] using hfx
    have h3 : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rewrite 1 [← h2]; exact neg_add_cancel x
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  rw [hx0, mem_sphere_zero_iff_norm, norm_zero] at hxs
  exact zero_ne_one hxs

end FixedPoint.Brouwer
