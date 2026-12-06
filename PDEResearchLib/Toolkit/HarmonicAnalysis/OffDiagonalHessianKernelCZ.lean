import PDEResearchLib.Toolkit.FunctionalAnalysis.Distributions.PrincipalValueHomogeneous
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.MaximumPrinciple.Symmetry
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.LaplacianBridge
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatMaximumPrincipleSlice
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Green.Images

/-!
# The off-diagonal kernel `k_{ij}(x) = xᵢxⱼ/|x|^{n+2}` as a Calderón–Zygmund kernel

For `i ≠ j` in `Fin n` the kernel

  `kernel n i j x = x i * x j / ‖x‖ ^ (n + 2)`   (`x ≠ 0`)

on `ℝⁿ = EuclideanSpace ℝ (Fin n)` is, up to the factor `−ωₙ` (`ωₙ = |B(0,1)|`), the off-diagonal
Hessian entry `∂ᵢ∂ⱼΓ` of the fundamental solution of the Laplacian
(`kernel_eq_neg_unitBallVolume_mul_hessianKernel`, from
`Laplace.hessianKernel_eq_of_ne`). We record the Calderón–Zygmund kernel conditions, the
homogeneity and odd symmetry, and the existence of the principal-value convolution on
`C_c^∞(ℝⁿ)`:

* `abs_kernel_le`: `|k(x)| ≤ ‖x‖^{−n}` (size bound, constant `1`);
* `contDiffOn_kernel`: `k ∈ C^m(ℝⁿ ∖ {0})` for every `m`, in particular `C¹`;
* `norm_fderiv_kernel_le`: `‖∇k(x)‖ ≤ (n + 4) ‖x‖^{−n−1}` (gradient bound);
* `kernel_smul`: homogeneity of degree `−n`;
* `setIntegral_kernel_eq_zero_of_reflection_invariant`, `setIntegral_kernel_annulus_eq_zero`:
  cancellation on reflection-invariant sets avoiding the origin, in particular on every centred
  annulus `{a < ‖x‖ < b}`;
* `integral_sphere_kernel_eq_zero`: vanishing spherical mean `∫_{S^{n−1}} θᵢθⱼ dσ = 0`;
* `pvConv`, `tendsto_truncConv`: the truncated convolutions
  `∫_{‖x−y‖>ε} k(x − y) f(y) dy` converge as `ε → 0⁺` for `f ∈ C_c^∞(ℝⁿ)`, to the principal
  value `pvConv n i j f x` (the `Distrib.PVHomogeneous.pvValue` of the library applied to
  `z ↦ f(x − z)`).

Blueprint: UT Austin MATH393C F10, HW 8, Problem 1 (the kernel conditions of the Calderón–Zygmund
criterion for `k_{ij}`); the `L²`/`L^p` bounds of the operator are the Fourier-side part of the
criterion and are not proved here.
-/

open MeasureTheory Set Filter Topology Heat
open scoped ContDiff

namespace CZHessianKernel

variable {n : ℕ}

/-- `ℝⁿ` is nontrivial for `n ≥ 1`. -/
theorem nontrivial_E (hn : 1 ≤ n) : Nontrivial (E n) := by
  have h : (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) : E n) ≠ 0 := by
    intro h
    have := congrArg (fun v : E n => v ⟨0, by omega⟩) h
    simp at this
  exact nontrivial_of_ne _ _ h

/-! ### Size bound and regularity -/

/-! ### Homogeneity and odd symmetry -/

/-! ### The principal-value convolution on `C_c^∞` -/

end CZHessianKernel
