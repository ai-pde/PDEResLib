import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Divergence
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Operator.Radial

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
  divergence theorem for operator fields of `Domains/Boundary/Divergence.lean` to the field
  `x ↦ ⟪V x, ·⟫ φ x`.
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
  have _ := hu
  exact (Laplace.laplacian_eq_trace_fderiv_gradient u x).symm

variable [MeasurableSpace E] [BorelSpace E]


/-- **The divergence theorem for `φ V`**: on a bounded set `Ω` with `C¹` boundary, for
`φ : E → F` and a vector field `V : E → E` of class `C¹` on an open set containing `closure Ω`,
`∫_Ω (Dφ(x) (V x) + div V(x) • φ x) dx = ∫_{∂Ω} ⟪V, ν⟫ • φ dσ`, `div V = tr (DV)`. -/
theorem HasCkBoundary.setIntegral_fderiv_apply_add_smul_eq (h : HasCkBoundary 1 Ω)
    (hb : IsBounded Ω) (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {φ : E → F} {V : E → E}
    (hφ : ContDiffOn ℝ 1 φ O) (hV : ContDiffOn ℝ 1 V O) :
    ∫ x in Ω, (fderiv ℝ φ x (V x) + LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) • φ x) =
      ∫ x, ⟪V x, outwardNormal Ω x⟫ • φ x ∂boundaryMeasure Ω := by
  set b := stdOrthonormalBasis ℝ E
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hB (y z) : B y z = ⟪z, y⟫ := real_inner_comm _ _
  let S := StrongDual.smulRightL ℝ E F

  refine (setIntegral_congr_fun_of_closure_subset hΩO fun x hx ↦ ?_).trans
    (h.setIntegral_sum_fderiv_apply_orthonormalBasis_eq hb hO hΩO b
      (T := fun x ↦ (B (V x)).smulRight (φ x)) ((B.contDiff.comp_contDiffOn hV).smulRight hφ))
  have hd : HasFDerivAt (fun x ↦ (B (V x)).smulRight (φ x)) _ x := S.hasFDerivAt_of_bilinear
    (B.hasFDerivAt.comp x (hasFDerivAt_of_contDiffOn hV hO hx)) (hasFDerivAt_of_contDiffOn hφ hO hx)
  have hφV : fderiv ℝ φ x (V x) = ∑ i, ⟪b i, V x⟫ • fderiv ℝ φ x (b i) := by
    conv_lhs => rw [← b.sum_repr' (V x)]
    simp
  simp [hd.fderiv, hφV, LinearMap.trace_eq_sum_inner _ b, Finset.sum_add_distrib,
    Finset.sum_smul, S, hB]

/-- **Integration by parts along a vector field** on a bounded `C¹` domain, for a continuous
bilinear map `B` and `f`, `g`, `V` of class `C¹` on an open set containing `closure Ω`:
`∫_Ω B (Df(x) (V x)) (g x) dx =
  ∫_{∂Ω} ⟪V, ν⟫ • B f g dσ - ∫_Ω (B (f x) (Dg(x) (V x)) + div V(x) • B (f x) (g x)) dx`. -/
theorem HasCkBoundary.setIntegral_bilinear_fderiv_field_eq (h : HasCkBoundary 1 Ω)
    (hb : IsBounded Ω) (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {G W : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : F →L[ℝ] G →L[ℝ] W) {f : E → F} {g : E → G} {V : E → E} (hf : ContDiffOn ℝ 1 f O)
    (hg : ContDiffOn ℝ 1 g O) (hV : ContDiffOn ℝ 1 V O) :
    ∫ x in Ω, B (fderiv ℝ f x (V x)) (g x) =
      ∫ x, ⟪V x, outwardNormal Ω x⟫ • B (f x) (g x) ∂boundaryMeasure Ω -
        ∫ x in Ω, (B (f x) (fderiv ℝ g x (V x)) +
          LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) • B (f x) (g x)) := by
  have hfg : ContDiffOn ℝ 1 (fun x ↦ B (f x) (g x)) O :=
    (B.contDiff.comp_contDiffOn hf).clm_apply hg
  refine eq_sub_of_add_eq ((integral_add
    (integrableOn_of_continuousOn_of_closure_subset hb hΩO ((B.continuous.comp_continuousOn
      ((hf.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply hV.continuousOn)).clm_apply
        hg.continuousOn))
    (integrableOn_of_continuousOn_of_closure_subset hb hΩO
      (((B.continuous.comp_continuousOn hf.continuousOn).clm_apply
        ((hg.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply hV.continuousOn)).add
          ((hV.continuousOn_trace_fderiv hO).smul
            hfg.continuousOn)))).symm.trans ?_)
  rw [← h.setIntegral_fderiv_apply_add_smul_eq hb hO hΩO hfg hV]
  refine setIntegral_congr_fun_of_closure_subset hΩO fun x hx ↦ ?_
  simp [(B.hasFDerivAt_of_bilinear (hasFDerivAt_of_contDiffOn hf hO hx)
    (hasFDerivAt_of_contDiffOn hg hO hx)).fderiv]
  abel

end PDEResLib
