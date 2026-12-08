import PDEResearchLib.Toolkit.FunctionalAnalysis.FixedPoint.Brouwer.NoRetraction
import PDEResearchLib.Toolkit.Calculus.Cutoffs.SmoothApprox

/-!
# Brouwer's fixed point theorem on the closed unit ball of `ℝⁿ`

This follows Evans §8.1.4(c) (`pde_latex/PDE/Methods/FixedPoint/BrouwerFixedPoint.tex`), with
two changes.

* Step 1 (no smooth retraction) is `FixedPoint.Brouwer.no_C1_retraction`.
* Steps 3–4 are reorganized. We smooth the map `u` rather than the retraction.
  - If `u` has no fixed point, then `‖u x - x‖ ≥ ε > 0` on the ball.
  - A `C^∞` map `g` that is `ε/2`-close to `u` and maps the ball into itself still has no fixed
    point (`PDEResLib.exists_contDiff_near`, `Toolkit/Calculus/Cutoffs/SmoothApprox.lean`).
  - The ray retraction built from `g` is then explicitly `C^∞` near the closed ball. It is
    `r x = x + s(x) (x - g x)`, where `s(x) ≥ 0` is the root of a quadratic.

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

/-- **Brouwer's fixed point theorem** for the closed unit ball of `ℝⁿ`. -/
theorem exists_mem_closedBall_fixedPoint_of_mapsTo
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousOn f (closedBall 0 1)) (hmaps : MapsTo f (closedBall 0 1) (closedBall 0 1)) :
    ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f x = x := by
  by_contra hno
  push Not at hno
  set Bc := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 with hBc
  -- the minimal displacement `ε`
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
    (nonempty_closedBall.mpr zero_le_one) (hf.sub continuousOn_id).norm
  set ε := ‖f x₀ - x₀‖ with hεdef
  have hε : 0 < ε := norm_pos_iff.mpr (sub_ne_zero.mpr (hno x₀ hx₀))
  have hdisp : ∀ x ∈ Bc, ε ≤ ‖f x - x‖ := fun x hx => hmin hx
  -- a smooth approximation of `f` that maps the ball into itself
  obtain ⟨G, hG, hGf⟩ := PDEResLib.exists_contDiff_near (isCompact_closedBall 0 1) hf
    (by positivity : 0 < ε / 4)
  set c : ℝ := (1 + ε / 4)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hcη : 1 - c ≤ ε / 4 := by
    rw [hc, sub_le_iff_le_add, ← sub_le_iff_le_add', inv_eq_one_div,
      le_div_iff₀ (by positivity)]
    nlinarith
  set g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => c • G x with hgdef
  have hgsmooth : ContDiff ℝ ∞ g := hG.const_smul c
  have hfx1 : ∀ x ∈ Bc, ‖f x‖ ≤ 1 := fun x hx => mem_closedBall_zero_iff.mp (hmaps hx)
  have hgnorm : ∀ x ∈ Bc, ‖g x‖ ≤ 1 := by
    intro x hx
    calc ‖g x‖ = c * ‖G x‖ := by rw [hgdef, norm_smul, Real.norm_of_nonneg hc0.le]
      _ ≤ c * (1 + ε / 4) := by
          refine mul_le_mul_of_nonneg_left ?_ hc0.le
          calc ‖G x‖ ≤ ‖G x - f x‖ + ‖f x‖ := norm_le_norm_sub_add _ _
            _ ≤ ε / 4 + 1 := add_le_add (hGf x hx).le (hfx1 x hx)
            _ = 1 + ε / 4 := by ring
      _ = 1 := by rw [hc]; field_simp
  have hgf : ∀ x ∈ Bc, ‖g x - f x‖ ≤ ε / 2 := by
    intro x hx
    have : g x - f x = c • (G x - f x) - (1 - c) • f x := by
      simp only [hgdef, smul_sub, sub_smul, one_smul]
      abel
    rw [this]
    calc ‖c • (G x - f x) - (1 - c) • f x‖ ≤ ‖c • (G x - f x)‖ + ‖(1 - c) • f x‖ :=
          norm_sub_le _ _
      _ = c * ‖G x - f x‖ + (1 - c) * ‖f x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hc0.le,
            Real.norm_of_nonneg (by linarith)]
      _ ≤ 1 * (ε / 4) + ε / 4 * 1 := by
          gcongr
          · exact (hGf x hx).le
          · exact hfx1 x hx
      _ = ε / 2 := by ring
  -- `g` moves every point of the ball by at least `ε / 2`
  have hgdisp : ∀ x ∈ Bc, ε / 2 ≤ ‖x - g x‖ := by
    intro x hx
    have h1 := hdisp x hx
    have h2 := hgf x hx
    have : ‖f x - x‖ ≤ ‖x - g x‖ + ‖g x - f x‖ := by
      calc ‖f x - x‖ = ‖-((x - g x) + (g x - f x))‖ := by congr 1; abel
        _ = ‖(x - g x) + (g x - f x)‖ := norm_neg _
        _ ≤ ‖x - g x‖ + ‖g x - f x‖ := norm_add_le _ _
    linarith
  -- the explicit ray retraction
  set d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => x - g x with hddef
  set a : EuclideanSpace ℝ (Fin n) → ℝ := fun x => inner ℝ (x) (d x) with hadef
  set b : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ‖d x‖ ^ 2 with hbdef
  set ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => a x ^ 2 - b x * (‖x‖ ^ 2 - 1) with hρdef
  set r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => x + ((-a x + Real.sqrt (ρ x)) / b x) • d x with hrdef
  have hdsmooth : ContDiff ℝ ∞ d := contDiff_id.sub hgsmooth
  have hasmooth : ContDiff ℝ ∞ a := contDiff_id.inner ℝ hdsmooth
  have hbsmooth : ContDiff ℝ ∞ b := hdsmooth.norm_sq ℝ
  have hρsmooth : ContDiff ℝ ∞ ρ :=
    (hasmooth.pow 2).sub (hbsmooth.mul ((contDiff_norm_sq ℝ).sub contDiff_const))
  set U : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < ρ x} ∩ {x | 0 < b x} with hUdef
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const hρsmooth.continuous).inter
      (isOpen_lt continuous_const hbsmooth.continuous)
  -- `2 a = ‖x‖² - ‖g x‖² + ‖d‖²`
  have h2a : ∀ x, 2 * a x = ‖x‖ ^ 2 - ‖g x‖ ^ 2 + b x := by
    intro x
    simp only [hadef, hbdef, hddef, inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real]
    ring
  have hBU : Bc ⊆ U := by
    intro x hx
    have hbx : 0 < b x := by
      have := hgdisp x hx
      simp only [hbdef, hddef]
      have : 0 < ‖x - g x‖ := by linarith
      positivity
    refine ⟨?_, hbx⟩
    show 0 < a x ^ 2 - b x * (‖x‖ ^ 2 - 1)
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    rcases hx1.lt_or_eq with hlt | heq
    · have : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
      nlinarith [sq_nonneg (a x)]
    · have hgx := hgnorm x hx
      have hapos : 0 < a x := by
        have := h2a x
        rw [heq] at this
        nlinarith [norm_nonneg (g x)]
      rw [heq]
      nlinarith
  have hrsmooth : ContDiffOn ℝ 1 r U := by
    intro x hx
    refine ContDiffAt.contDiffWithinAt ?_
    have hsqrt : ContDiffAt ℝ 1 (fun y => Real.sqrt (ρ y)) x :=
      (hρsmooth.contDiffAt.of_le (by norm_num)).sqrt hx.1.ne'
    exact contDiffAt_id.add
      (((hasmooth.contDiffAt.of_le (by norm_num)).neg.add hsqrt).div
        (hbsmooth.contDiffAt.of_le (by norm_num)) hx.2.ne' |>.smul
        (hdsmooth.contDiffAt.of_le (by norm_num)))
  have hrnorm : ∀ x ∈ U, ‖r x‖ = 1 := fun x hx =>
    norm_retraction_eq_one (by simpa [hbdef] using hx.2) hx.1.le
  have hrfix : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, r x = x := by
    intro x hx
    have hx1 : ‖x‖ = 1 := by simpa using hx
    have hxB : x ∈ Bc := sphere_subset_closedBall hx
    have hapos : 0 < a x := by
      have := h2a x
      have hbx : 0 < b x := (hBU hxB).2
      rw [hx1] at this
      nlinarith [hgnorm x hxB, norm_nonneg (g x)]
    have hsq : Real.sqrt (ρ x) = a x := by
      simp only [hρdef, hx1]
      rw [show a x ^ 2 - b x * (1 ^ 2 - 1) = a x ^ 2 by ring]
      exact Real.sqrt_sq hapos.le
    simp [hrdef, hsq]
  exact no_C1_retraction hUopen hBU hrsmooth
    (fun x hx => hrnorm x (hBU (ball_subset_closedBall hx))) hrfix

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
    exists_mem_closedBall_fixedPoint_of_mapsTo (f := fun x => -r x) hr.neg
      fun y hy => by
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
