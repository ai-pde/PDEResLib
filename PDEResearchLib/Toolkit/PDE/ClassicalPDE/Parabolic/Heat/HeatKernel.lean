import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.MeasureTheory.Integral.Pi
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Operator.Radial
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.Contrib.B12.Ref.Basics_Heat_HeatKernelND
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatKernel.Library.HeatKernel
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatKernelFromPDE
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatKernelGaussianCDF1D
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.Library.HeatKernelEstimatesND

open MeasureTheory Filter InnerProductSpace Measure Set
open scoped Topology ENNReal Interval Laplacian

namespace Heat

/-- The real Euclidean space of dimension `n` used for the heat kernel. -/
abbrev E (n : ℕ) :=
  toolkit_unfold% (_root_.Library.Heat.E n)

variable (α t : ℝ)

/-- The Gaussian heat kernel in dimension `n` with diffusivity `α`. -/
noncomputable def heatKernelND {n : ℕ} (α : ℝ) (x : E n) (t : ℝ) : ℝ :=
  toolkit_formula% (_root_.Library.Heat.heatKernelND α x t) presenting (
    (1 / (Real.sqrt (4 * Real.pi * α * t))^n) * Real.exp (-‖x‖^2 / (4 * α * t)))

/-- The constant $4πα$ in the normalization of the heat kernel. -/
noncomputable def heatKND (α : ℝ) : ℝ :=
  toolkit_formula% (_root_.Heat.heatK α) presenting (
    4 * Real.pi * α)

/-- The inverse scale $1/(4αt)$ multiplying the squared distance in the Gaussian exponent. -/
@[simp]
noncomputable def aND (α : ℝ) (t : ℝ) : ℝ :=
  toolkit_formula% (_root_.Heat.a α t) presenting (
    1 / (4 * α * t))

/-- The normalization factor $(4παt)^{-n/2}$ of the heat kernel. -/
@[simp]
noncomputable def cND (n : ℕ) (α : ℝ) (t : ℝ) : ℝ :=
  toolkit_formula% (_root_.Library.Heat.cND n α t) presenting (
    1 / (Real.sqrt ((heatKND α) * t))^n)

/-- If `α > 0` and `t > 0`, then `cND n α t` is strictly greater than `0`. -/
lemma cND_pos {n : ℕ} {α t : ℝ} (hα : α > 0) (ht : t > 0) : cND n α t > 0 := by
  unfold cND heatKND
  positivity

section Derivatives

/-- If `0 < t` and `0 < α`, then the Fréchet derivative of `fun x' => Real.exp (-‖x'‖^2 / (4 * α *
t))` at `x` is `(-(1 / (2 * α * t)) * Real.exp (-‖x‖^2 / (4 * α * t))) • innerSL ℝ x`. -/
lemma hasFDerivAt_exp_neg_norm_sq {n : ℕ} {α t : ℝ} (x : E n) (ht : 0 < t) (hα : 0 < α) :
    HasFDerivAt (fun x' => Real.exp (-‖x'‖^2 / (4 * α * t)))
      ((-(1 / (2 * α * t)) * Real.exp (-‖x‖^2 / (4 * α * t))) • innerSL ℝ x) x :=
  _root_.Library.Heat.hasFDerivAt_exp_neg_norm_sq x ht hα

end Derivatives

/-- If `0 < α` and `0 < t`, then the derivative of `fun τ => heatKernelND α x τ` at `t` equals
`(-((n : ℝ) / (2 * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) * Real.exp (-‖x‖^2 / (4 * α *
t)) + (1 / (Real.sqrt (4 * Real.pi * α * t))^n) * ((1 / (4 * α)) * (1 / t^2) * ‖x‖^2) * Real.exp
(-‖x‖^2 / (4 * α * t))`. -/
lemma deriv_heatKernelND_t {n : ℕ} {α t : ℝ} {x : E n} (hα : 0 < α) (ht : 0 < t) :
    deriv (fun τ => heatKernelND α x τ) t =
    ((-((n : ℝ) / (2 * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) *
       Real.exp (-‖x‖^2 / (4 * α * t))
     + (1 / (Real.sqrt (4 * Real.pi * α * t))^n) *
       ((1 / (4 * α)) * (1 / t^2) * ‖x‖^2) * Real.exp (-‖x‖^2 / (4 * α * t))) :=
  _root_.Library.Heat.deriv_heatKernelND_t hα ht

/-- If `0 < α` and `0 < t`, then the gradient of `fun (x' : E n) => heatKernelND α x' t` is given
pointwise by `fun (x' : E n) => (-(1 / (2 * α * t)) * Real.exp (-‖x'‖^2 / (4 * α * t)) * (1 /
(Real.sqrt (4 * Real.pi * α * t))^n)) • x'`. -/
lemma gradient_heatKernelND_x {n : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    gradient (fun (x' : E n) => heatKernelND α x' t) =
    fun (x' : E n) => (-(1 / (2 * α * t)) * Real.exp (-‖x'‖^2 / (4 * α * t)) *
      (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • x' :=
  _root_.Library.Heat.gradient_heatKernelND_x hα ht

/-- The spatial Laplacian of the heat kernel, computed as the trace of the derivative of its
gradient. -/
lemma laplacian_heatKernelND_x {n : ℕ} {α t : ℝ} {x : E n} (hα : 0 < α) (ht : 0 < t) :
    Δ (fun x' => heatKernelND α x' t) x =
    ((-((n : ℝ) / (2 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) *
       Real.exp (-‖x‖^2 / (4 * α * t))
     + (1 / (Real.sqrt (4 * Real.pi * α * t))^n) *
       ((1 / (4 * α^2)) * (1 / t^2) * ‖x‖^2) * Real.exp (-‖x‖^2 / (4 * α * t))) := by
  rw [PDEResLib.Laplace.laplacian_eq_trace_fderiv_gradient, gradient_heatKernelND_x hα ht]
  have h_scalar : HasFDerivAt (fun x' => -(1 / (2 * α * t)) * Real.exp (-‖x'‖^2 / (4 * α * t)) *
      (1 / (Real.sqrt (4 * Real.pi * α * t))^n))
    (((1 / (4 * α^2 * t^2)) * Real.exp (-‖x‖^2 / (4 * α * t)) *
        (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • innerSL ℝ x) x := by
    rw [show (fun x' => -(1 / (2 * α * t)) * Real.exp (-‖x'‖^2 / (4 * α * t)) *
        (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) =
      fun x' => (-(1 / (2 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) *
          Real.exp (-‖x'‖^2 / (4 * α * t)) from funext fun x' => by ring]
    apply HasFDerivAt.congr_fderiv ((hasFDerivAt_exp_neg_norm_sq x ht hα).const_mul
        (-(1 / (2 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)))
    ext v
    simp only [_root_.smul_apply, smul_eq_mul]
    ring
  erw [(h_scalar.smul (hasFDerivAt_id (𝕜 := ℝ) x)).fderiv]
  have h_trace_id : LinearMap.trace ℝ (E n) (ContinuousLinearMap.id ℝ (E n)) = n := by aesop
  have h_trace_smulRight : ∀ c : ℝ, LinearMap.trace ℝ (E n) (ContinuousLinearMap.smulRight
      (c • innerSL ℝ x) (id x)) = c * ‖x‖^2 := by
    intro c
    rw [show (ContinuousLinearMap.smulRight (c • innerSL ℝ x) (id x) : E n →ₗ[ℝ] E n) =
        LinearMap.smulRight (c • (innerSL ℝ x : E n →ₗ[ℝ] ℝ)) x from rfl]
    rw [LinearMap.trace_smulRight]
    simp only [LinearMap.smul_apply, smul_eq_mul]
    simp_all only [one_div, mul_inv_rev, neg_mul, ContinuousLinearMap.coe_id, LinearMap.trace_id,
      finrank_euclideanSpace, Fintype.card_fin, ContinuousLinearMap.coe_coe, coe_innerSL_apply,
          mul_eq_mul_left_iff]
    left
    exact real_inner_self_eq_norm_sq x
  simp
  ring_nf

/-- If `0 < α` and `0 < t`, then the derivative of `fun τ => heatKernelND α x τ` at `t` equals `α
* Δ (fun x' => heatKernelND α x' t) x`. -/
theorem heatKernelND_solves_heat_eq {n : ℕ} (hα : 0 < α) {t : ℝ} {x : E n} (ht : 0 < t) :
    deriv (fun τ => heatKernelND α x τ) t = α * Δ (fun x' => heatKernelND α x' t) x := by
  rw [deriv_heatKernelND_t hα ht, laplacian_heatKernelND_x hα ht]
  ring_nf
  field_simp

end Heat
