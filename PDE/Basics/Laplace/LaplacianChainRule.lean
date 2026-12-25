import PDE.Basics.Laplace.LiouvilleHarmonic
import Mathlib.Analysis.Convex.Deriv

/-!
# Chain rule for the Laplacian

`Δ(φ ∘ u) = φ''(u) |∇u|² + φ'(u) Δu` for `φ ∈ C²(ℝ)` and `u ∈ C²`. In particular, if `u` is harmonic
and `φ` is convex, then `φ ∘ u` is subharmonic.
-/

open Set Heat Filter
open scoped Topology

namespace Laplace

variable {n : ℕ}

/-- **Chain rule** `Δ(φ ∘ u)(x) = φ''(u x) ‖∇u(x)‖² + φ'(u x) Δu(x)`. -/
theorem laplacian_comp {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {u : E n → ℝ} {x : E n}
    (hu : ContDiffAt ℝ 2 u x) :
    laplacian (fun y => φ (u y)) x =
      deriv (deriv φ) (u x) * ‖gradient u x‖ ^ 2 + deriv φ (u x) * laplacian u x := by
  -- Regularity setup
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ'_diff : Differentiable ℝ (deriv φ) := hφ.differentiable_deriv_two
  have hu_diff : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  -- gradient u differentiable at x (inline proof from CalculusBasic pattern)
  have hDu : DifferentiableAt ℝ (gradient u) x :=
    ((LinearIsometryEquiv.contDiff (InnerProductSpace.toDual ℝ (E n)).symm).contDiffAt.comp x
      (ContDiffAt.fderiv (f := fun _ y ↦ u y) (g := fun p ↦ p)
        (hu.comp (x, x) contDiffAt_snd) contDiffAt_id (by norm_num) :
        ContDiffAt ℝ 1 _ x)).differentiableAt (by norm_num)
  -- deriv φ ∘ u differentiable at x
  have ha : DifferentiableAt ℝ (fun y => deriv φ (u y)) x :=
    (hφ'_diff (u x)).comp x hu_diff
  -- Gradient chain rule: gradient (φ ∘ u) =ᶠ (deriv φ ∘ u) • gradient u
  have hge : (fun y => gradient (fun z => φ (u z)) y) =ᶠ[𝓝 x]
      (fun y => deriv φ (u y) • gradient u y) := by
    filter_upwards [hu.eventually (by norm_num)] with y hy
    unfold gradient
    change (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ (φ ∘ u) y) = _
    rw [((hφ_diff (u y)).hasDerivAt.comp_hasFDerivAt y
      (hy.differentiableAt (by norm_num)).hasFDerivAt).fderiv, map_smul]
  -- Unfold laplacian = trace ∘ fderiv ∘ gradient on both sides
  unfold Heat.laplacian Heat.div_field
  -- Replace gradient (φ ∘ u) with the smul form via EventuallyEq
  rw [hge.fderiv_eq]
  -- Product rule: fderiv (a • F) = a • fderiv F + (fderiv a).smulRight F
  rw [fderiv_fun_smul ha hDu]
  -- Distribute trace over sum and scalar
  simp only [ContinuousLinearMap.toLinearMap_add, map_add,
    ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul, smul_eq_mul]
  -- trace of smulRight term
  have h_tr : LinearMap.trace ℝ (E n)
      (↑((fderiv ℝ (fun y => deriv φ (u y)) x).smulRight (gradient u x)) : E n →ₗ[ℝ] E n) =
      (fderiv ℝ (fun y => deriv φ (u y)) x) (gradient u x) := by
    change LinearMap.trace ℝ (E n)
      ((↑(fderiv ℝ (fun y => deriv φ (u y)) x) : E n →ₗ[ℝ] ℝ).smulRight (gradient u x)) = _
    exact LinearMap.trace_smulRight _ _
  rw [h_tr]
  -- Compute (fderiv ℝ (fun y => deriv φ (u y)) x) (gradient u x)
  have hchain : (fderiv ℝ (fun y => deriv φ (u y)) x) (gradient u x) =
      deriv (deriv φ) (u x) * ‖gradient u x‖ ^ 2 := by
    have hfderiv : fderiv ℝ (fun y => deriv φ (u y)) x =
        deriv (deriv φ) (u x) • fderiv ℝ u x := by
      change fderiv ℝ (deriv φ ∘ u) x = _
      exact ((hφ'_diff (u x)).hasDerivAt.comp_hasFDerivAt x hu_diff.hasFDerivAt).fderiv
    rw [hfderiv, smul_apply, smul_eq_mul]
    congr 1
    rw [show (fderiv ℝ u x) (gradient u x) =
        @inner ℝ _ _ (gradient u x) (gradient u x) from by
      unfold gradient; rw [InnerProductSpace.toDual_symm_apply],
      real_inner_self_eq_norm_sq]
  rw [hchain, add_comm]

/-- A smooth convex function has nonnegative second derivative. -/
theorem deriv2_nonneg_of_convexOn {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hconv : ConvexOn ℝ univ φ)
    (s : ℝ) : 0 ≤ deriv (deriv φ) s := by
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hm : Monotone (deriv φ) :=
    monotoneOn_univ.mp (hconv.monotoneOn_deriv fun x _ => hdiff x)
  exact hm.deriv_nonneg

/-- **Convex functions of harmonic functions are subharmonic**: `Δ(φ ∘ u) ≥ 0` where `Δu = 0`. -/
theorem laplacian_comp_nonneg_of_convexOn {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hconv : ConvexOn ℝ univ φ) {u : E n → ℝ} {x : E n} (hu : ContDiffAt ℝ 2 u x)
    (hharm : laplacian u x = 0) : 0 ≤ laplacian (fun y => φ (u y)) x := by
  rw [laplacian_comp hφ hu, hharm, mul_zero, add_zero]
  exact mul_nonneg (deriv2_nonneg_of_convexOn hφ hconv _) (sq_nonneg _)

end Laplace
