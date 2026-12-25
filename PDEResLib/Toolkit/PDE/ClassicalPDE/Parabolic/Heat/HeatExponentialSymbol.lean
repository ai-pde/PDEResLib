import PDEResLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatBackwardFourierMode
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Operator.Radial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The heat operator on plane exponentials: principal symbol and the characteristic surface `t = 0`

For the plane exponential `v(x,t) = e^{λ(⟪ξ,x⟫ + τt)}` (`heatExponential ξ τ λ`) one has

    (∂ₜ − Δ) v = (λτ − λ²‖ξ‖²) v            (`hasDerivAt_heatExponential_eq_laplacian_add`),

so the coefficient of `λ²` is the principal symbol `p(ξ,τ) = −‖ξ‖²` of `∂ₜ − Δ` viewed as an
operator of total order two in `(x,t)`. At the conormal `(ξ,τ) = (0,1)` of the hyperplane
`{t = 0}` the `λ²`-term disappears — `(∂ₜ − Δ) e^{λt} = λ e^{λt}`
(`hasDerivAt_heatExponential_conormal`) — which is precisely the statement that `t = 0` is a
characteristic surface for the heat operator.

Auxiliary facts: `gradient_inner_add_const` (`∇(⟪ξ,·⟫ + c) = ξ`), `laplacian_inner_add_const`
(`Δ(⟪ξ,·⟫ + c) = 0`), `deriv_exp_const_mul` (`(e^{λs})' = λ e^{λs}`) and
`laplacian_exp_inner_add_const` (`Δ_x e^{λ(⟪ξ,x⟫ + c)} = λ²‖ξ‖² e^{λ(⟪ξ,x⟫ + c)}`). Everything is
stated on a finite-dimensional real inner product space `V`, with Mathlib's Laplacian `Δ`.
-/

open InnerProductSpace
open scoped Laplacian

namespace Heat

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The plane exponential `e^{λ(⟪ξ,x⟫ + τt)}` with space frequency `ξ`, time frequency `τ` and
scalar parameter `λ` (written `lam`). -/
noncomputable def heatExponential (ξ : V) (τ lam : ℝ) (x : V) (t : ℝ) : ℝ :=
  Real.exp (lam * (inner ℝ ξ x + τ * t))

/-- `∇(⟪ξ, ·⟫ + c) = ξ`. -/
theorem gradient_inner_add_const (ξ : V) (c : ℝ) (x : V) :
    gradient (fun y : V => inner ℝ ξ y + c) x = ξ := by
  have h : HasFDerivAt (fun y : V => inner ℝ ξ y + c) (innerSL ℝ ξ) x :=
    (innerSL ℝ ξ).hasFDerivAt.add_const c
  have hξ : innerSL ℝ ξ = toDual ℝ V ξ := by
    ext y
    simp [toDual_apply_apply]
  show (toDual ℝ V).symm (fderiv ℝ (fun y : V => inner ℝ ξ y + c) x) = ξ
  rw [h.fderiv, hξ, LinearIsometryEquiv.symm_apply_apply]

/-- The affine function `⟪ξ, ·⟫ + c` is harmonic. -/
theorem laplacian_inner_add_const (ξ : V) (c : ℝ) (x : V) :
    Δ (fun y : V => inner ℝ ξ y + c) x = 0 := by
  have hg : gradient (fun y : V => inner ℝ ξ y + c) = fun _ => ξ :=
    funext fun y => gradient_inner_add_const ξ c y
  rw [PDEResLib.Laplace.laplacian_eq_trace_fderiv_gradient, hg, fderiv_fun_const]
  simp

/-- `(e^{λs})' = λ e^{λs}`. -/
theorem deriv_exp_const_mul (lam : ℝ) :
    deriv (fun s : ℝ => Real.exp (lam * s)) = fun s => lam * Real.exp (lam * s) := by
  funext s
  have h : HasDerivAt (fun s : ℝ => Real.exp (lam * s)) (Real.exp (lam * s) * (lam * 1)) s :=
    ((hasDerivAt_id s).const_mul lam).exp
  rw [h.deriv]
  ring

/-- `Δ_x e^{λ(⟪ξ,x⟫ + c)} = λ²‖ξ‖² e^{λ(⟪ξ,x⟫ + c)}`. -/
theorem laplacian_exp_inner_add_const (ξ : V) (c lam : ℝ) (x : V) :
    Δ (fun y : V => Real.exp (lam * (inner ℝ ξ y + c))) x =
      lam ^ 2 * ‖ξ‖ ^ 2 * Real.exp (lam * (inner ℝ ξ x + c)) := by
  have hφ : ContDiff ℝ 2 (fun s : ℝ => Real.exp (lam * s)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hu : ContDiffAt ℝ 2 (fun y : V => inner ℝ ξ y + c) x :=
    ((ContDiff.inner ℝ contDiff_const contDiff_id).add contDiff_const).contDiffAt
  rw [PDEResLib.Laplace.laplacian_comp hφ.contDiffAt hu, gradient_inner_add_const,
    laplacian_inner_add_const, deriv_exp_const_mul]
  have h2 : deriv (fun s : ℝ => lam * Real.exp (lam * s)) =
      fun s => lam * (lam * Real.exp (lam * s)) := by
    funext s
    have h : HasDerivAt (fun s : ℝ => lam * Real.exp (lam * s))
        (lam * (Real.exp (lam * s) * (lam * 1))) s :=
      (((hasDerivAt_id s).const_mul lam).exp).const_mul lam
    rw [h.deriv]
    ring
  rw [h2]
  simp only [mul_zero, add_zero]
  ring

omit [FiniteDimensional ℝ V] in
/-- Time derivative of the plane exponential: `∂ₜ e^{λ(⟪ξ,x⟫ + τt)} = λτ e^{λ(⟪ξ,x⟫ + τt)}`. -/
theorem hasDerivAt_heatExponential (ξ : V) (τ lam : ℝ) (x : V) (t : ℝ) :
    HasDerivAt (heatExponential ξ τ lam x) (lam * τ * heatExponential ξ τ lam x t) t := by
  have h : HasDerivAt (fun s : ℝ => lam * (inner ℝ ξ x + τ * s)) (lam * (τ * 1)) t :=
    (((hasDerivAt_id t).const_mul τ).const_add (inner ℝ ξ x)).const_mul lam
  have h2 := h.exp
  unfold heatExponential
  exact h2.congr_deriv (by ring)

/-- **The heat operator on plane exponentials**: `(∂ₜ − Δ) e^{λ(⟪ξ,x⟫+τt)} = (λτ − λ²‖ξ‖²) e^{…}`,
stated as `∂ₜ v = Δ v + (λτ − λ²‖ξ‖²) v`. The coefficient `−‖ξ‖²` of `λ²` is the principal
symbol of `∂ₜ − Δ` (total order two). -/
theorem hasDerivAt_heatExponential_eq_laplacian_add (ξ : V) (τ lam : ℝ) (x : V) (t : ℝ) :
    HasDerivAt (heatExponential ξ τ lam x)
      (Δ (fun y => heatExponential ξ τ lam y t) x +
        (lam * τ - lam ^ 2 * ‖ξ‖ ^ 2) * heatExponential ξ τ lam x t) t := by
  refine (hasDerivAt_heatExponential ξ τ lam x t).congr_deriv ?_
  unfold heatExponential
  rw [laplacian_exp_inner_add_const]
  ring

/-- **`t = 0` is characteristic for the heat operator**: at the conormal `(ξ,τ) = (0,1)` of
`{t = 0}` the `λ²`-term of `(∂ₜ − Δ) e^{λ(⟪ξ,x⟫+τt)}` vanishes and the operator acts on
`e^{λt}` only to first order in `λ`: `(∂ₜ − Δ) e^{λt} = λ e^{λt}`. -/
theorem hasDerivAt_heatExponential_conormal (lam : ℝ) (x : V) (t : ℝ) :
    HasDerivAt (heatExponential (0 : V) 1 lam x)
      (Δ (fun y => heatExponential (0 : V) 1 lam y t) x +
        lam * heatExponential (0 : V) 1 lam x t) t := by
  have h := hasDerivAt_heatExponential_eq_laplacian_add (0 : V) 1 lam x t
  rwa [norm_zero, mul_one, zero_pow two_ne_zero, mul_zero, sub_zero] at h

end Heat
