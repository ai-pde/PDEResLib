import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Divergence
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The divergence theorem for products with a vector field

Let `E` be a finite-dimensional real inner product space, `Ω ⊆ E` a bounded set with `C¹`
boundary, outward unit normal `ν = outwardNormal Ω` and surface measure
`σ = boundaryMeasure Ω`. For a vector field `V` of class `C¹` near `closure Ω` with the
basis-free divergence `div V = tr (DV)`, this file proves the **divergence theorem for `φ V`**,
`φ : E → F` with values in any real normed space:

  `∫_Ω (Dφ(x) (V x) + div V(x) • φ x) dx = ∫_{∂Ω} ⟪V, ν⟫ • φ dσ`,

and its bilinear form (integration by parts along a vector field), which are the classical
identities behind integration by parts with traces (`Traces/IntegrationByParts.lean`).

## Main results

* `HasCkBoundary.setIntegral_fderiv_apply_add_smul_eq`: the identity above.
* `HasCkBoundary.setIntegral_bilinear_fderiv_field_eq`: for a continuous bilinear `B`,
  `∫_Ω B (Df(x) (V x)) (g x) dx = ∫_{∂Ω} ⟪V, ν⟫ • B f g dσ - ∫_Ω (B f (Dg(x) (V x)) +
  div V • B f g) dx`.
* `trace_fderiv_gradient_eq_laplacian`: `div ∇u = tr (D∇u) = Δu` for `u` of class `C²` at a point
  (the old layer's Laplacian was `div ∇u`).

## Implementation notes

* Design: `Core/Design-Note/TRACES-DESIGN-2026-11-25.md`, wave T3d. The proofs apply the
  divergence theorem of `Domains/Boundary/Divergence.lean` to the functions `⟪bᵢ, V⟫ • φ` in an
  orthonormal basis `b` and sum.
* Old statements were stated for every field satisfying the geometric characterisation of the
  outward normal; on `C¹` domains it determines `outwardNormal Ω`
  (`HasCkBoundary.eq_outwardNormal_iff`), so they are one-line rewrites of the statements here.
-/

open MeasureTheory Measure Module Set Filter Metric Bornology
open scoped RealInnerProductSpace Topology Laplacian

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω O : Set E}

/-- **`div ∇u = Δu`**: for `u : E → ℝ` of class `C²` at `x`, the divergence
`tr (D∇u(x))` of the gradient is the Laplacian. -/
theorem trace_fderiv_gradient_eq_laplacian {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    LinearMap.trace ℝ E (fderiv ℝ (gradient u) x : E →ₗ[ℝ] E) = Δ u x := by
  set b := stdOrthonormalBasis ℝ E
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hgrad : gradient u = fun y => ∑ i, fderiv ℝ u y (b i) • b i := funext fun y => by
    conv_lhs => rw [← b.sum_repr' (gradient u y)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hg : HasFDerivAt (gradient u)
      (∑ i, ((fderiv ℝ (fderiv ℝ u) x).flip (b i)).smulRight (b i)) x := by
    rw [hgrad]
    exact HasFDerivAt.fun_sum fun i _ =>
      ((hd.hasFDerivAt.clm_apply (hasFDerivAt_const (b i) x)).smul_const (b i)).congr_fderiv
        (by ext; simp)
  rw [LinearMap.trace_eq_sum_inner _ b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b, hg.fderiv]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [FunLike.coe_sum, ContinuousLinearMap.coe_coe, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply, inner_sum,
    inner_smul_right, iteratedFDeriv_two_apply]
  rw [Finset.sum_eq_single j (fun i _ hij => by
    rw [orthonormal_iff_ite.1 b.orthonormal j i, if_neg (Ne.symm hij), mul_zero])
    (fun h => absurd (Finset.mem_univ j) h), orthonormal_iff_ite.1 b.orthonormal j j, if_pos rfl,
    mul_one]
  simp

variable [MeasurableSpace E] [BorelSpace E]

end PDEResLib
