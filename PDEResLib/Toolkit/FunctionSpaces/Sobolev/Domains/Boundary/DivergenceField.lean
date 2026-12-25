import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Divergence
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

/-- On a bounded set, a function continuous on an open set containing `closure Ω` is integrable
on `Ω`. -/
private theorem integrableOn_of_continuousOn_closure {H : Type*} [NormedAddCommGroup H]
    (hb : IsBounded Ω) (hΩO : closure Ω ⊆ O) {k : E → H} (hk : ContinuousOn k O) :
    IntegrableOn k Ω :=
  ((hk.mono hΩO).integrableOn_compact hb.isCompact_closure).mono_set subset_closure

/-- **The divergence theorem for `φ V`**: on a bounded set `Ω` with `C¹` boundary, for
`φ : E → F` and a vector field `V : E → E` of class `C¹` on an open set containing `closure Ω`,
`∫_Ω (Dφ(x) (V x) + div V(x) • φ x) dx = ∫_{∂Ω} ⟪V, ν⟫ • φ dσ`, `div V = tr (DV)`. -/
theorem HasCkBoundary.setIntegral_fderiv_apply_add_smul_eq (h : HasCkBoundary 1 Ω)
    (hb : IsBounded Ω) (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {φ : E → F} {V : E → E}
    (hφ : ContDiffOn ℝ 1 φ O) (hV : ContDiffOn ℝ 1 V O) :
    ∫ x in Ω, (fderiv ℝ φ x (V x) + LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) • φ x) =
      ∫ x, ⟪V x, outwardNormal Ω x⟫ • φ x ∂boundaryMeasure Ω := by
  set b := stdOrthonormalBasis ℝ E
  have key := h.setIntegral_sum_fderiv_apply_eq hb hO hΩO
    (φ := fun i x => ⟪b i, V x⟫ • φ x) (fun i => (contDiffOn_const.inner ℝ hV).smul hφ)
    fun i => b i
  rw [h.restrict_volume_eq_restrict_interior hb] at key ⊢
  convert key using 1
  · refine setIntegral_congr_fun isOpen_interior.measurableSet fun x hx => ?_
    have hx' : O ∈ 𝓝 x := hO.mem_nhds (hΩO (subset_closure (interior_subset hx)))
    have hVd := ((hV.contDiffAt hx').differentiableAt one_ne_zero).hasFDerivAt
    have hφd := ((hφ.contDiffAt hx').differentiableAt one_ne_zero).hasFDerivAt
    have hi : ∀ i, fderiv ℝ (fun y => ⟪b i, V y⟫ • φ y) x (b i) =
        ⟪b i, fderiv ℝ V x (b i)⟫ • φ x + ⟪b i, V x⟫ • fderiv ℝ φ x (b i) := fun i => by
      have hc : HasFDerivAt (fun y => ⟪b i, V y⟫) ((innerSL ℝ (b i)).comp (fderiv ℝ V x)) x :=
        (innerSL ℝ (b i)).hasFDerivAt.comp x hVd
      rw [show (fun y => ⟪b i, V y⟫ • φ y) = (fun y => ⟪b i, V y⟫) • φ from rfl,
        (hc.smul hφd).fderiv]
      simp [add_comm]
    simp only [hi, Finset.sum_add_distrib, ← Finset.sum_smul]
    rw [LinearMap.trace_eq_sum_inner _ b, add_comm]
    simp only [ContinuousLinearMap.coe_coe]
    congr 1
    conv_lhs => rw [← b.sum_repr' (V x)]
    simp [_root_.map_sum, map_smul]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    simp only [smul_smul, ← Finset.sum_smul]
    congr 1
    rw [← b.sum_inner_mul_inner (V x) (outwardNormal Ω x)]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (V x), mul_comm]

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
  have hfg : ContDiffOn ℝ 1 (fun x => B (f x) (g x)) O :=
    (B.contDiff.comp_contDiffOn hf).clm_apply hg
  have htr : Continuous fun A : E →L[ℝ] E => LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) :=
    (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ).continuous_of_finiteDimensional
  have hi1 : IntegrableOn (fun x => B (fderiv ℝ f x (V x)) (g x)) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO ((B.continuous.comp_continuousOn
      ((hf.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply hV.continuousOn)).clm_apply
        hg.continuousOn)
  have hi2 : IntegrableOn (fun x => B (f x) (fderiv ℝ g x (V x)) +
      LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) • B (f x) (g x)) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO
      (((B.continuous.comp_continuousOn hf.continuousOn).clm_apply
      ((hg.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply hV.continuousOn)).add
      ((htr.comp_continuousOn (hV.continuousOn_fderiv_of_isOpen hO le_rfl)).smul
        hfg.continuousOn))
  rw [eq_sub_iff_add_eq, ← integral_add hi1 hi2,
    ← h.setIntegral_fderiv_apply_add_smul_eq hb hO hΩO hfg hV,
    h.restrict_volume_eq_restrict_interior hb]
  refine setIntegral_congr_fun isOpen_interior.measurableSet fun x hx => ?_
  have hx' : O ∈ 𝓝 x := hO.mem_nhds (hΩO (subset_closure (interior_subset hx)))
  rw [(B.hasFDerivAt_of_bilinear ((hf.contDiffAt hx').differentiableAt one_ne_zero).hasFDerivAt
    ((hg.contDiffAt hx').differentiableAt one_ne_zero).hasFDerivAt).fderiv]
  simp only [_root_.add_apply]
  simp
  abel

end PDEResLib
