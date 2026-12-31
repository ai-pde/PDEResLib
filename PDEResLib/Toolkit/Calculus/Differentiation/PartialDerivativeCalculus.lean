import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Regularity.DivergenceForm.InteriorH2Estimate
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.MaximumPrinciples.WeakMaximumPrinciple

/-!
# Calculus of the coordinate partial derivatives `∂ᵢ = Elliptic.pd i`

Pointwise sum/product/power rules for the partial derivatives `pd i f x = Df(x) eᵢ` on
`EuclideanSpace ℝ (Fin d)` (with `DifferentiableAt` side conditions, so that they can be used as
`simp` rewrite rules with `fun_prop` as discharger), congruence of `pd` under local equality of
functions, differentiability of iterated partials of `C^n` functions on open sets, symmetry of
iterated partials on open sets, and the bridge

  `ellipticOp 1 0 0 f x = −Σᵢ ∂ᵢ∂ᵢ f (x)`   (`f` `C²` at `x`),

identifying the library's non-divergence operator with identity coefficients (used in the weak
maximum principle) with minus the sum of the second coordinate partials.
-/

open Filter Topology

namespace Elliptic

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section rules

variable {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (k : Fin d)

/-- The partial derivative of a sum is the sum of the partial derivatives. -/
theorem pd_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd k (fun y ↦ f y + g y) x = pd k f x + pd k g x := by
  unfold pd
  rw [fderiv_fun_add hf hg]
  rfl

/-- The partial derivative of a difference is the difference of the partial derivatives. -/
theorem pd_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd k (fun y ↦ f y - g y) x = pd k f x - pd k g x := by
  unfold pd
  rw [fderiv_fun_sub hf hg]
  rfl

/-- Product rule for partial derivatives. -/
theorem pd_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd k (fun y ↦ f y * g y) x = pd k f x * g x + f x * pd k g x := by
  unfold pd
  rw [fderiv_fun_mul hf hg]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- A constant factor comes out of a partial derivative. -/
theorem pd_const_mul (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    pd k (fun y ↦ c * f y) x = c * pd k f x := by
  unfold pd
  rw [fderiv_const_mul hf]
  simp only [_root_.smul_apply, smul_eq_mul]

/-- The partial derivatives of a constant function vanish. -/
theorem pd_const (c : ℝ) : pd k (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 := by
  unfold pd
  rw [fderiv_fun_const]
  rfl

/-- The partial derivative of `-f` is minus that of `f`. -/
theorem pd_neg : pd k (fun y ↦ -f y) x = -pd k f x := by
  unfold pd
  rw [fderiv_fun_neg]
  rfl

/-- The partial derivative of `f²` is `2 f ∂ₖf`. -/
theorem pd_pow_two (hf : DifferentiableAt ℝ f x) :
    pd k (fun y ↦ f y ^ 2) x = 2 * f x * pd k f x := by
  have h : (fun y ↦ f y ^ 2) = fun y ↦ f y * f y := by funext y; ring
  rw [h, pd_mul k hf hf]
  ring

/-- `pd` only depends on the germ of the function. -/
theorem pd_congr_of_eventuallyEq (h : f =ᶠ[𝓝 x] g) : pd k f x = pd k g x := by
  unfold pd
  rw [h.fderiv_eq]

/-- Functions agreeing on an open set have the same partials there. -/
theorem pd_congr_of_isOpen {U : Set E} (hU : IsOpen U) (hx : x ∈ U) (h : ∀ y ∈ U, f y = g y) :
    pd k f x = pd k g x :=
  pd_congr_of_eventuallyEq k (Filter.eventually_of_mem (hU.mem_nhds hx) h)

end rules

section regularity

variable {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin d) → ℝ}
include hU

/-- A `C^{n+1}` function on an open set is differentiable at its points. -/
theorem differentiableAt_of_contDiffOn {n : ℕ} (hf : ContDiffOn ℝ (n + 1) f U) {x : E}
    (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)

/-- `∂ᵢf` of a `C^{n+2}` function on an open set is differentiable at its points. -/
theorem differentiableAt_pd_of_contDiffOn {n : ℕ} (hf : ContDiffOn ℝ (n + 2) f U) {x : E}
    (hx : x ∈ U) (i : Fin d) : DifferentiableAt ℝ (pd i f) x :=
  differentiableAt_of_contDiffOn hU (contDiffOn_pd_of_isOpen (n := n + 1) hU hf i) hx

/-- Symmetry of second partials of a `C²` function on an open set. -/
theorem pd_comm_on (hf : ContDiffOn ℝ 2 f U) {x : E} (hx : x ∈ U) (i j : Fin d) :
    pd i (pd j f) x = pd j (pd i f) x :=
  pd_comm_of_contDiffAt ((hf x hx).contDiffAt (hU.mem_nhds hx)) i j

end regularity

/-- `∂ᵢ∂ⱼ f (x) = D²f(x)[eᵢ, eⱼ]` for `f` `C²` at `x`. -/
theorem pd_pd_eq_iteratedFDeriv {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (i j : Fin d) :
    pd i (pd j f) x =
      iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [iteratedFDeriv_two_apply]
  unfold pd
  have h : fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x =
      (fderiv ℝ (fderiv ℝ f) x).flip (EuclideanSpace.single j 1) := by
    have := fderiv_clm_apply hd (differentiableAt_const (EuclideanSpace.single j (1 : ℝ)))
    rw [this, fderiv_fun_const]
    simp
  rw [h]
  simp

/-- **The identity-coefficient operator is minus the sum of second partials**:
`ellipticOp 1 0 0 f x = −Σᵢ ∂ᵢ∂ᵢ f (x)` for `f` `C²` at `x`. -/
theorem ellipticOp_identity_eq_neg_sum_pd {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ellipticOp (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ _ ↦ 0) (fun _ ↦ 0) f x =
      -∑ i, pd i (pd i f) x := by
  simp only [ellipticOp, zero_mul, Finset.sum_const_zero, add_zero, Matrix.one_apply, ite_mul,
    one_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hessianEntry]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pd_pd_eq_iteratedFDeriv hf i i]

end Elliptic
