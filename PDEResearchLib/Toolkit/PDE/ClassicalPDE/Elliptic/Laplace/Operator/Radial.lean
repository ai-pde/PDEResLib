import Mathlib.Analysis.Calculus.Deriv.Inv
import PDEResearchLib.Toolkit.Calculus.Differentiation.NormDerivative
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The Laplacian of radial functions

Let `E` be a finite-dimensional real inner product space of dimension `n` and `Δ` Mathlib's
Laplacian.

## Main results

* `PDEResLib.Laplace.laplacian_eq_trace_fderiv_gradient`: `Δu(x) = tr D(∇u)(x)`
  (unconditionally);
* `PDEResLib.Laplace.hasGradientAt_comp_norm`: the radial chain rule (the derivative of the norm
  is `PDEResLib.hasStrictFDerivAt_norm`)
  `∇(φ(‖·‖))(x) = (φ'(‖x‖)/‖x‖) x`;
* `PDEResLib.Laplace.hasFDerivAt_radial_field`, `PDEResLib.Laplace.trace_radial_field_deriv`: the
  derivative of a radial vector field `y ↦ g(‖y‖) y` and its trace;
* `PDEResLib.Laplace.laplacian_comp_norm`: the **radial Laplacian**
  `Δ(φ ∘ ‖·‖)(x) = φ''(‖x‖) + (n − 1) φ'(‖x‖)/‖x‖` for `x ≠ 0` and `φ` of class `C²` near `‖x‖`.
-/

open InnerProductSpace Filter Topology Module
open scoped ContDiff RealInnerProductSpace Laplacian

namespace PDEResLib.Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The Laplacian is the trace of the derivative of the gradient** (unconditionally):
`Δu(x) = tr D(∇u)(x)`. -/
theorem laplacian_eq_trace_fderiv_gradient (u : E → ℝ) (x : E) :
    Δ u x = LinearMap.trace ℝ E (fderiv ℝ (gradient u) x : E →ₗ[ℝ] E) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis u,
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  have hgrad : gradient u = ⇑(toDual ℝ E).symm ∘ fderiv ℝ u := rfl
  rw [hgrad, LinearIsometryEquiv.comp_fderiv, real_inner_comm]
  exact toDual_symm_apply.symm

/-- **Radial chain rule**: if `φ : ℝ → ℝ` has derivative `φ'` at `‖x‖` and `x ≠ 0`, then
`y ↦ φ ‖y‖` has gradient `(φ' / ‖x‖) • x` at `x`. -/
theorem hasGradientAt_comp_norm {x : E} (hx : x ≠ 0) {φ : ℝ → ℝ} {φ' : ℝ}
    (hφ : HasDerivAt φ φ' ‖x‖) : HasGradientAt (fun y : E => φ ‖y‖) ((φ' / ‖x‖) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hφ.comp_hasFDerivAt x (hasStrictFDerivAt_norm hx).hasFDerivAt).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, smul_smul, div_eq_mul_inv, mul_comm]

omit [FiniteDimensional ℝ E] in
/-- Fréchet derivative of a radial vector field `y ↦ g(‖y‖) • y` at `x ≠ 0`:
`g(‖x‖) • id + (g'(‖x‖)/‖x‖) • (x ⊗ x)`, with `x ⊗ x = (innerSL x).smulRight x`. -/
theorem hasFDerivAt_radial_field {x : E} (hx : x ≠ 0) {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasDerivAt g g' ‖x‖) :
    HasFDerivAt (fun y : E => g ‖y‖ • y)
      (g ‖x‖ • ContinuousLinearMap.id ℝ E + ((g' / ‖x‖) • innerSL ℝ x).smulRight x) x := by
  have hc : HasFDerivAt (fun y : E => g ‖y‖) ((g' / ‖x‖) • innerSL ℝ x) x := by
    refine (hg.comp_hasFDerivAt x (hasStrictFDerivAt_norm hx).hasFDerivAt).congr_fderiv ?_
    rw [smul_smul, div_eq_mul_inv]
  exact hc.smul (hasFDerivAt_id x)

/-- Trace of the derivative of a radial field: `tr (a • id + b • (x ⊗ x)) = a n + b ‖x‖²`. -/
theorem trace_radial_field_deriv (x : E) (a b : ℝ) :
    LinearMap.trace ℝ E ((a • ContinuousLinearMap.id ℝ E + (b • innerSL ℝ x).smulRight x :
      E →L[ℝ] E) : E →ₗ[ℝ] E) = a * finrank ℝ E + b * ‖x‖ ^ 2 := by
  have hadd : ((a • ContinuousLinearMap.id ℝ E + (b • innerSL ℝ x).smulRight x :
      E →L[ℝ] E) : E →ₗ[ℝ] E) =
      a • LinearMap.id + LinearMap.smulRight (b • (innerSL ℝ x : E →ₗ[ℝ] ℝ)) x := rfl
  rw [hadd, map_add, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight]
  simp only [LinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    real_inner_self_eq_norm_sq]

/-- **The radial Laplacian**: for `x ≠ 0` and `φ` of class `C²` near `‖x‖`,
`Δ(φ ∘ ‖·‖)(x) = φ''(‖x‖) + (n − 1) φ'(‖x‖) / ‖x‖`, `n = dim E`. -/
theorem laplacian_comp_norm {φ : ℝ → ℝ} {x : E} (hx : x ≠ 0) (hφ : ContDiffAt ℝ 2 φ ‖x‖) :
    Δ (fun y : E => φ ‖y‖) x =
      deriv (deriv φ) ‖x‖ + ((finrank ℝ E : ℝ) - 1) * deriv φ ‖x‖ / ‖x‖ := by
  have hr : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
  have hφ'_diff : DifferentiableAt ℝ (deriv φ) ‖x‖ :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  set g : ℝ → ℝ := fun r => deriv φ r / r
  have hgrad_eq : gradient (fun y : E => φ ‖y‖) =ᶠ[𝓝 x] fun y : E => g ‖y‖ • y := by
    have hd : ∀ᶠ r in 𝓝 ‖x‖, DifferentiableAt ℝ φ r :=
      (hφ.eventually (by simp)).mono fun r hr => hr.differentiableAt (by norm_num)
    filter_upwards [isOpen_ne.mem_nhds hx, continuous_norm.continuousAt.eventually hd]
      with y hy hyd
    exact (hasGradientAt_comp_norm hy hyd.hasDerivAt).gradient
  have hg_deriv : HasDerivAt g
      ((deriv (deriv φ) ‖x‖ * ‖x‖ - deriv φ ‖x‖ * 1) / ‖x‖ ^ 2) ‖x‖ :=
    hφ'_diff.hasDerivAt.div (hasDerivAt_id ‖x‖) hr.ne'
  rw [laplacian_eq_trace_fderiv_gradient, hgrad_eq.fderiv_eq,
    (hasFDerivAt_radial_field hx hg_deriv).fderiv, trace_radial_field_deriv]
  simp only [g, mul_one]
  field_simp
  ring

end PDEResLib.Laplace
