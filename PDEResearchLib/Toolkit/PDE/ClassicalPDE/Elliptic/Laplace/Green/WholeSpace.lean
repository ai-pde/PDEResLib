import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Operator.Basic
import PDEResearchLib.Toolkit.FunctionalAnalysis.Distributions.TestFunctionPairing

/-!
# Green's first identity on the whole space

Let `E` be a finite-dimensional real inner product space and `Δ` Mathlib's Laplacian. The
whole-space integration-by-parts identity

    `∫_E f Δg dx = −∫_E ⟪∇f, ∇g⟫ dx`

holds for `f ∈ C¹(E)` and `g ∈ C²(E)` with compact support (no decay or support assumption on
`f`).

## Main results

* `PDEResLib.Laplace.sum_fderiv_fderiv_eq_laplacian`,
  `PDEResLib.Laplace.sum_fderiv_fderiv_eq_laplacian_of_contDiff`: in an orthonormal basis `b`,
  `Σᵢ ∂ᵢ(∂ᵢ f)(x) = Δf(x)` with `∂ᵢ f(x) = Df(x) bᵢ` (the literal `Σᵢ u_{xᵢxᵢ}`), whenever `Df` is
  differentiable at `x`;
* `PDEResLib.Laplace.integral_mul_laplacian_eq_neg_integral_inner_gradient`: **Green's first
  identity on `E`** for `f ∈ C¹`, `g ∈ C²_c`.

## Implementation notes

The proof is direction by direction: `Δg = Σᵢ ∂ᵢ(∂ᵢ g)`, each `∂ᵢ g` is `C¹` with compact support,
and `∫ f ∂ᵢ(∂ᵢ g) = −∫ (∂ᵢ f)(∂ᵢ g)` is
`PDEResLib.TestFunctionPairing.integral_mul_dirDeriv_eq_neg`.
-/

open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace Laplacian ContDiff
open PDEResLib.TestFunctionPairing

namespace PDEResLib.Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `Σᵢ ∂ᵢ(∂ᵢ f)(x) = Δf(x)` in an orthonormal basis `b`, `∂ᵢ f(x) = Df(x) bᵢ`, when `Df` is
differentiable at `x`. -/
theorem sum_fderiv_fderiv_eq_laplacian {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (b i)) x (b i) = Δ f x := by
  rw [laplacian_eq_sum_fderiv2 b]
  exact Finset.sum_congr rfl fun i _ => fderiv_dirDeriv_eq hf _ _

/-- `Σᵢ ∂ᵢ(∂ᵢ f)(x) = Δf(x)` in an orthonormal basis `b`, for `f ∈ C²`. -/
theorem sum_fderiv_fderiv_eq_laplacian_of_contDiff {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (b i)) x (b i) = Δ f x :=
  sum_fderiv_fderiv_eq_laplacian b
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt

variable [MeasurableSpace E] [BorelSpace E]

/-- **Green's first identity on `E`**: `∫ f Δg = −∫ ⟪∇f, ∇g⟫` for `f ∈ C¹(E)` and `g ∈ C²_c(E)`
(only `g` needs compact support). -/
theorem integral_mul_laplacian_eq_neg_integral_inner_gradient {f g : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    ∫ x, f x * Δ g x = -∫ x, ⟪gradient f x, gradient g x⟫ := by
  set b := stdOrthonormalBasis ℝ E
  set e : Fin (Module.finrank ℝ E) → E := fun i => b i with he
  -- `Δg = Σᵢ ∂ᵢ(∂ᵢ g)`
  have hlap : ∀ x, Δ g x = ∑ i, fderiv ℝ (fun y => fderiv ℝ g y (e i)) x (e i) := fun x =>
    (sum_fderiv_fderiv_eq_laplacian_of_contDiff b hg x).symm
  -- regularity and support of the first directional derivatives of `g`
  have hgi : ∀ i, ContDiff ℝ 1 (fun y => fderiv ℝ g y (e i)) := fun i =>
    contDiff_dirDeriv (n := 1) hg (e i)
  have hgic : ∀ i, HasCompactSupport (fun y => fderiv ℝ g y (e i)) := fun i =>
    hasCompactSupport_dirDeriv hgc (e i)
  -- direction-by-direction integration by parts
  have hibp : ∀ i, ∫ x, f x * fderiv ℝ (fun y => fderiv ℝ g y (e i)) x (e i) =
      -∫ x, fderiv ℝ f x (e i) * fderiv ℝ g x (e i) := fun i =>
    integral_mul_dirDeriv_eq_neg isOpen_univ (contDiffOn_univ.mpr hf) (hgi i) (hgic i)
      (Set.subset_univ _) (e i)
  -- integrability of the summands
  have hint_l : ∀ i, Integrable
      (fun x => f x * fderiv ℝ (fun y => fderiv ℝ g y (e i)) x (e i)) := fun i =>
    (hf.continuous.mul (contDiff_dirDeriv (n := 0) (hgi i) (e i)).continuous)
      |>.integrable_of_hasCompactSupport (hasCompactSupport_dirDeriv (hgic i) (e i)).mul_left
  have hint_r : ∀ i, Integrable (fun x => fderiv ℝ f x (e i) * fderiv ℝ g x (e i)) := fun i =>
    ((contDiff_dirDeriv (n := 0) hf (e i)).continuous.mul (hgi i).continuous)
      |>.integrable_of_hasCompactSupport (hgic i).mul_left
  calc ∫ x, f x * Δ g x
      = ∑ i, ∫ x, f x * fderiv ℝ (fun y => fderiv ℝ g y (e i)) x (e i) := by
        simp_rw [hlap, Finset.mul_sum]
        exact integral_finsetSum _ fun i _ => hint_l i
    _ = -∫ x, ∑ i, fderiv ℝ f x (e i) * fderiv ℝ g x (e i) := by
        simp_rw [hibp, Finset.sum_neg_distrib, integral_finsetSum _ fun i _ => hint_r i]
    _ = -∫ x, ⟪gradient f x, gradient g x⟫ := by
        congr 1
        exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
          sum_fderiv_mul_eq_inner_gradient b f g x)

end PDEResLib.Laplace
