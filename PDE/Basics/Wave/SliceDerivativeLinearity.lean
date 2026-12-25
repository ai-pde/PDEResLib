import PDE.Basics.Wave.WaveGeneralSolution1D

/-!
# Linearity of the slice partial derivatives

`Wave.xderiv`/`Wave.tderiv` of a difference of jointly `C¹` (resp. `C²`) functions is the
difference of the slice derivatives.  These are the bookkeeping facts needed to pass from two
classical solutions of a linear equation to their difference (uniqueness arguments).
-/

namespace Wave

variable {u v : ℝ → ℝ → ℝ}

/-- Slice differentiability in the first variable from joint differentiability. -/
theorem differentiableAt_slice_fst_of_contDiff (hu : ContDiff ℝ 1 (fun p : ℝ × ℝ => u p.1 p.2))
    (x t : ℝ) : DifferentiableAt ℝ (fun ξ => u ξ t) x :=
  ((hu.differentiable one_ne_zero).comp
    ((differentiable_id (𝕜 := ℝ) (E := ℝ)).prodMk (differentiable_const t))) x

/-- Slice differentiability in the second variable from joint differentiability. -/
theorem differentiableAt_slice_snd_of_contDiff (hu : ContDiff ℝ 1 (fun p : ℝ × ℝ => u p.1 p.2))
    (x t : ℝ) : DifferentiableAt ℝ (fun τ => u x τ) t :=
  ((hu.differentiable one_ne_zero).comp
    ((differentiable_const x).prodMk (differentiable_id (𝕜 := ℝ) (E := ℝ)))) t

theorem xderiv_sub (hu : ContDiff ℝ 1 (fun p : ℝ × ℝ => u p.1 p.2))
    (hv : ContDiff ℝ 1 (fun p : ℝ × ℝ => v p.1 p.2)) (x t : ℝ) :
    xderiv (fun x t => u x t - v x t) x t = xderiv u x t - xderiv v x t := by
  unfold xderiv
  exact deriv_sub (differentiableAt_slice_fst_of_contDiff hu x t)
    (differentiableAt_slice_fst_of_contDiff hv x t)

theorem tderiv_sub (hu : ContDiff ℝ 1 (fun p : ℝ × ℝ => u p.1 p.2))
    (hv : ContDiff ℝ 1 (fun p : ℝ × ℝ => v p.1 p.2)) (x t : ℝ) :
    tderiv (fun x t => u x t - v x t) x t = tderiv u x t - tderiv v x t := by
  unfold tderiv
  exact deriv_sub (differentiableAt_slice_snd_of_contDiff hu x t)
    (differentiableAt_slice_snd_of_contDiff hv x t)

theorem xderiv_xderiv_sub (hu : ContDiff ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2))
    (hv : ContDiff ℝ 2 (fun p : ℝ × ℝ => v p.1 p.2)) (x t : ℝ) :
    xderiv (xderiv (fun x t => u x t - v x t)) x t = xderiv (xderiv u) x t - xderiv (xderiv v) x t := by
  have h1 : xderiv (fun x t => u x t - v x t) = fun x t => xderiv u x t - xderiv v x t := by
    funext x t
    exact xderiv_sub (hu.of_le one_le_two) (hv.of_le one_le_two) x t
  rw [h1]
  exact xderiv_sub (contDiff_one_xderiv hu) (contDiff_one_xderiv hv) x t

theorem tderiv_tderiv_sub (hu : ContDiff ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2))
    (hv : ContDiff ℝ 2 (fun p : ℝ × ℝ => v p.1 p.2)) (x t : ℝ) :
    tderiv (tderiv (fun x t => u x t - v x t)) x t = tderiv (tderiv u) x t - tderiv (tderiv v) x t := by
  have h1 : tderiv (fun x t => u x t - v x t) = fun x t => tderiv u x t - tderiv v x t := by
    funext x t
    exact tderiv_sub (hu.of_le one_le_two) (hv.of_le one_le_two) x t
  rw [h1]
  exact tderiv_sub (contDiff_one_tderiv hu) (contDiff_one_tderiv hv) x t

/-- Second-order sum rule for `xderiv` (superposition of jointly `C²` functions). -/
theorem xderiv_xderiv_add (hu : ContDiff ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2))
    (hv : ContDiff ℝ 2 (fun p : ℝ × ℝ => v p.1 p.2)) (x t : ℝ) :
    xderiv (xderiv (fun x t => u x t + v x t)) x t = xderiv (xderiv u) x t + xderiv (xderiv v) x t := by
  have h1 : xderiv (fun x t => u x t + v x t) = fun x t => xderiv u x t + xderiv v x t := by
    funext x t
    exact xderiv_add ((hu.differentiable (by norm_num)) (x, t))
      ((hv.differentiable (by norm_num)) (x, t))
  rw [h1]
  exact xderiv_add (((contDiff_one_xderiv hu).differentiable (by norm_num)) (x, t))
    (((contDiff_one_xderiv hv).differentiable (by norm_num)) (x, t))

/-- Second-order sum rule for `tderiv` (superposition of jointly `C²` functions). -/
theorem tderiv_tderiv_add (hu : ContDiff ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2))
    (hv : ContDiff ℝ 2 (fun p : ℝ × ℝ => v p.1 p.2)) (x t : ℝ) :
    tderiv (tderiv (fun x t => u x t + v x t)) x t = tderiv (tderiv u) x t + tderiv (tderiv v) x t := by
  have h1 : tderiv (fun x t => u x t + v x t) = fun x t => tderiv u x t + tderiv v x t := by
    funext x t
    exact tderiv_add ((hu.differentiable (by norm_num)) (x, t))
      ((hv.differentiable (by norm_num)) (x, t))
  rw [h1]
  exact tderiv_add (((contDiff_one_tderiv hu).differentiable (by norm_num)) (x, t))
    (((contDiff_one_tderiv hv).differentiable (by norm_num)) (x, t))

/-- The wave operator `u_tt − c² u_xx` is additive on jointly `C²` functions. -/
theorem waveOp_add {c : ℝ} (hu : ContDiff ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2))
    (hv : ContDiff ℝ 2 (fun p : ℝ × ℝ => v p.1 p.2)) (x t : ℝ) :
    tderiv (tderiv (fun x t => u x t + v x t)) x t
        - c ^ 2 * xderiv (xderiv (fun x t => u x t + v x t)) x t
      = (tderiv (tderiv u) x t - c ^ 2 * xderiv (xderiv u) x t)
        + (tderiv (tderiv v) x t - c ^ 2 * xderiv (xderiv v) x t) := by
  rw [tderiv_tderiv_add hu hv, xderiv_xderiv_add hu hv]; ring

end Wave
