import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Normal
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.AreaFormula
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Graph.Flatten
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Atlas.PartitionOfUnity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Trace
import PDEResLib.Toolkit.Calculus.Cutoffs.SmoothCutoffGlobalExtension

/-!
# The divergence theorem on bounded `C¹` domains

Let `E` be a finite-dimensional real inner product space with Lebesgue measure `volume`, and
`Ω ⊆ E` a bounded set with `C¹` boundary (`HasCkBoundary 1 Ω`), with outward unit normal
`ν = outwardNormal Ω` and surface measure `σ = boundaryMeasure Ω = μHE[n-1]|∂Ω`. This file proves
the **divergence theorem** (Gauss–Green): for every function `φ : E → F` (`F` any real normed
space) of class `C¹` on an open set containing `closure Ω` and every `w : E`,

  `∫_Ω Dφ(x) w dx = ∫_{∂Ω} ⟪w, ν⟫ φ dσ`,

and, for a vector field `V` of class `C¹` near `closure Ω`, with the basis-free divergence
`div V = tr (DV)`,

  `∫_Ω div V dx = ∫_{∂Ω} ⟪V, ν⟫ dσ`.

Neither openness of `Ω` nor connectedness is assumed.

## Main results

* `map_kerProdEquivAlong_volume`: **the volume in graph coordinates**: the coordinates
  `x ↦ (π x, ℓ x)` push `volume` forward to `‖ℓ‖⁻¹ • μHE[n-1] ⊗ volume`;
  `integral_eq_inv_norm_smul_integral_integral`: the corresponding Fubini formula.
* `setIntegral_fderiv_apply_eq_zero_of_add_smul_mem_iff`: no boundary term along directions
  that preserve the domain of integration.
* `setIntegral_fderiv_apply_setOf_lt`: the identity over the region above a `C¹` graph.
* `GraphChart.setIntegral_interior_fderiv_apply_eq`: the identity for functions supported in a
  chart.
* `HasCkBoundary.setIntegral_fderiv_apply_eq`: **the divergence theorem**, directional form, for
  `F`-valued functions; `HasCkBoundary.setIntegral_sum_fderiv_apply_eq`: finite sums;
  `HasCkBoundary.setIntegral_fderiv_eq`: operator form `∫_Ω Dφ = ∫_{∂Ω} ν ⊗ φ dσ`.
* `HasCkBoundary.setIntegral_divergence_eq`: **the divergence theorem** for vector fields.
* `HasCkBoundary.setIntegral_bilinear_fderiv_apply_eq`, `setIntegral_fderiv_apply_mul_eq`,
  `setIntegral_fderiv_apply_field_eq`, `setIntegral_inner_gradient_eq`: integration by parts.
* `HasCkBoundary.setIntegral_laplacian_eq`, `setIntegral_laplacian_eq_inner_gradient`: Gauss's
  theorem for the (Mathlib) Laplacian, `∫_Ω Δu = ∫_{∂Ω} ∂_ν u dσ`.
* `HasCkBoundary.setIntegral_smul_laplacian_add_eq`,
  `setIntegral_mul_laplacian_add_inner_gradient_eq`, `setIntegral_mul_laplacian_sub_eq`:
  Green's first and second identities.
* `exists_contDiff_eqOn_of_contDiffOn`: a function `C^k` near a closed set agrees there with a
  `C^k` function on `E`.
* Helpers: `norm_outwardNormal_le_one`, `HasCkBoundary.integrable_inner_outwardNormal_smul`
  (and, from `Domains/Boundary/Measure.lean`, `GraphAtlas.restrict_eq_restrict_interior`).

## Implementation notes

* Design: `Core/Design-Note/TRACES-DESIGN-2026-11-25.md`, wave T3c. The old 4.2k-line
  development (`Toolkit/Calculus/DivergenceTheorem`) is not ported.
* **The volume constant.** For `ℓ v = 1`, the linear map `(y, t) ↦ y + t • v` from
  `ker ℓ × ℝ` to `E` has Jacobian `⟪v, n̂⟫ = ℓ v / ‖ℓ‖ = 1 / ‖ℓ‖`, where `n̂ = ℓ♯ / ‖ℓ‖` is the
  unit normal of `ker ℓ` (only the component of `v` along `n̂` matters). The proof
  composes Mathlib's orthogonal decomposition `E ≃ ker ℓ × (ker ℓ)ᗮ`
  (`Submodule.measurePreserving_measurableEquivProd`), the isometry `(ker ℓ)ᗮ ≃ ℝ`,
  `q ↦ ℓ q / ‖ℓ‖`, and a shear of `ker ℓ × ℝ`.
* **The chart computation.** Over the supergraph `{g ∘ π < ℓ}` the shear `Ψ z = z + g (π z) • v`
  (measure preserving) flattens the region to the half-space `{0 < ℓ}`. With `ψ = φ ∘ Ψ`,
  `Dφ(Ψ z) w = Dψ(z) (π w) + (ℓ w - Dg(π z) (π w)) Dψ(z) v`. The first term integrates to `0`
  over the half-space (Mathlib's integration by parts along `π w`, which preserves the
  half-space); the second is integrated along the transversal lines by the fundamental theorem
  of calculus, giving `‖ℓ‖⁻¹ ∫_{ker ℓ} (Dg(y) (π w) - ℓ w) φ(Φ y) dν`. The boundary side is the
  same by the area formula (`GraphChart.setIntegral_boundaryMeasure_cylinder`) and
  `GraphChart.inner_outwardNormal_graphAlong_mul`.
* **Globalisation**: a smooth partition of unity subordinate to an atlas
  (`GraphAtlas.exists_smooth_partition`); the interior piece contributes nothing on either side.
  Integrals over `Ω` and `interior Ω` agree since the frontier is null.
* Old statements were stated for every field `ν` satisfying the geometric characterisation of the
  outward normal; on `C¹` domains that characterisation determines `outwardNormal Ω`
  (`HasCkBoundary.eq_outwardNormal_iff`, `Domains/Boundary/TangentCone.lean`).
-/

open MeasureTheory Measure Module Set Filter Metric Bornology
open scoped NNReal ENNReal RealInnerProductSpace Topology Manifold

namespace PDEResLib

/-! ### Volume in graph coordinates -/

section Volume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ℓ : E →L[ℝ] ℝ} {v : E}

/-- The Riesz vector of `ℓ` is orthogonal to `ker ℓ`. -/
private theorem toDual_symm_mem_orthogonal (ℓ : E →L[ℝ] ℝ) :
    (InnerProductSpace.toDual ℝ E).symm ℓ ∈ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))ᗮ :=
  (Submodule.mem_orthogonal _ _).2 fun u hu ↦ by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]; exact hu

/-- A vector orthogonal to `ker ℓ` is a multiple of the Riesz vector `a` of `ℓ`:
`q = (ℓ q / ‖ℓ‖ ^ 2) • a`. -/
private theorem eq_smul_toDual_symm_of_mem_orthogonal (hℓ : ℓ ≠ 0) {q : E}
    (hq : q ∈ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))ᗮ) :
    q = (ℓ q / ‖ℓ‖ ^ 2) • (InnerProductSpace.toDual ℝ E).symm ℓ := by
  set a := (InnerProductSpace.toDual ℝ E).symm ℓ
  have ha : ℓ a = ‖ℓ‖ ^ 2 := by
    rw [← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq,
      LinearIsometryEquiv.norm_map]
  have hn : ‖ℓ‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hℓ)
  set r := q - (ℓ q / ‖ℓ‖ ^ 2) • a
  have hr1 : r ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) := by
    change ℓ r = 0
    simp only [r, map_sub, map_smul, ha, smul_eq_mul, div_mul_cancel₀ _ hn, sub_self]
  have hr2 : r ∈ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))ᗮ :=
    Submodule.sub_mem _ hq (Submodule.smul_mem _ _ (toDual_symm_mem_orthogonal ℓ))
  have : r = 0 := inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hr1 hr2)
  exact sub_eq_zero.1 this

/-- The isometry `q ↦ ℓ q / ‖ℓ‖` from the orthogonal complement of `ker ℓ` onto `ℝ`. -/
private noncomputable def orthogonalKerEquiv (hℓ : ℓ ≠ 0) :
    (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))ᗮ ≃ₗᵢ[ℝ] ℝ where
  toFun q := ‖ℓ‖⁻¹ * ℓ q
  invFun t := ⟨(t * ‖ℓ‖⁻¹) • (InnerProductSpace.toDual ℝ E).symm ℓ,
    Submodule.smul_mem _ _ (toDual_symm_mem_orthogonal ℓ)⟩
  map_add' q q' := by simp [mul_add]
  map_smul' t q := by simp; ring
  left_inv q := by
    have hn : ‖ℓ‖ ≠ 0 := norm_ne_zero_iff.2 hℓ
    ext1
    conv_rhs => rw [eq_smul_toDual_symm_of_mem_orthogonal hℓ q.property]
    simp only
    congr 1
    field_simp
  right_inv t := by
    have hn : ‖ℓ‖ ≠ 0 := norm_ne_zero_iff.2 hℓ
    simp only [map_smul, ← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq,
      LinearIsometryEquiv.norm_map, smul_eq_mul]
    field_simp
  norm_map' q := by
    have hn : 0 < ‖ℓ‖ := norm_pos_iff.2 hℓ
    have hq := eq_smul_toDual_symm_of_mem_orthogonal hℓ q.property
    change ‖‖ℓ‖⁻¹ * ℓ q‖ = ‖(q : E)‖
    conv_rhs => rw [hq]
    rw [norm_smul, LinearIsometryEquiv.norm_map, norm_mul, norm_inv, norm_norm, norm_div,
      norm_pow, norm_norm]
    field_simp

variable [MeasurableSpace E] [BorelSpace E]

/-- **Lebesgue measure in graph coordinates**: for `ℓ v = 1`, the coordinates
`x ↦ (π x, ℓ x)` (`kerProdEquivAlong`) push `volume` on `E` forward to
`‖ℓ‖⁻¹ • ν ⊗ volume`, `ν = μHE[n-1]` the Haar measure of the hyperplane `ker ℓ`; that is,
`(y, t) ↦ y + t • v` has Jacobian `1 / ‖ℓ‖`. -/
theorem map_kerProdEquivAlong_volume (hv : ℓ v = 1) :
    (volume : Measure E).map (kerProdEquivAlong ℓ hv) =
      (‖ℓ‖₊⁻¹ : ℝ≥0) • (μHE[finrank ℝ E - 1] : Measure (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))).prod
        volume := by
  have hℓ : ℓ ≠ 0 := fun h ↦ by simp [h] at hv
  have hn : 0 < ‖ℓ‖ := norm_pos_iff.2 hℓ
  set H := LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)
  set e := orthogonalKerEquiv hℓ
  -- `ℓ` on `Hᗮ` pushes volume forward to `‖ℓ‖⁻¹ • volume`
  have hℓ' : MeasurePreserving (fun q : Hᗮ ↦ ℓ q) volume
      (ENNReal.ofReal |‖ℓ‖⁻¹| • volume) := by
    have h1 : (fun q : Hᗮ ↦ ℓ q) = (fun t ↦ ‖ℓ‖ * t) ∘ e := by
      ext q
      change ℓ q = ‖ℓ‖ * (‖ℓ‖⁻¹ * ℓ q)
      field_simp
    rw [h1]
    exact ⟨by fun_prop, by rw [← map_map (by fun_prop) e.continuous.measurable,
      e.measurePreserving.map_eq, Real.map_volume_mul_left hn.ne']⟩
  have hK := hℓ'.skew_product (g := fun (q : Hᗮ) (p : H) ↦ p + kerProjAlong ℓ hv q)
    (μc := (volume : Measure H)) (by fun_prop)
    (Filter.Eventually.of_forall fun q ↦ map_add_right_eq_self _ _)
  have hM := (H.measurePreserving_measurableEquivProd (0 : E))
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at hM
  have hall := (measurePreserving_swap.comp hK).comp (measurePreserving_swap.comp hM)
  have hfun : (kerProdEquivAlong ℓ hv : E → H × ℝ) =
      (Prod.swap ∘ fun p : Hᗮ × H ↦ (ℓ p.1, p.2 + kerProjAlong ℓ hv p.1)) ∘
        (Prod.swap ∘ H.measurableEquivProd (0 : E)) := by
    ext x <;>
    · have h0 : ℓ (H.starProjection x) = 0 := H.starProjection_apply_mem x
      simp [h0]
  rw [hfun, hall.map_eq, prod_smul_right, ← finrank_ker_eq hv,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume, ENNReal.smul_def]
  congr 1
  rw [abs_of_pos (inv_pos.2 hn), ← ENNReal.ofReal_coe_nnreal]
  simp

/-- **Fubini in graph coordinates with the exact constant**: for integrable `f`,
`∫ f = ‖ℓ‖⁻¹ ∫_{ker ℓ} ∫_ℝ f (y + t • v) dt dν(y)`, `ν = μHE[n-1]`. -/
theorem integral_eq_inv_norm_smul_integral_integral (hv : ℓ v = 1) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : Integrable f) :
    ∫ x, f x = ‖ℓ‖⁻¹ • ∫ y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ), ∫ t : ℝ, f ((y : E) + t • v)
      ∂volume ∂μHE[finrank ℝ E - 1] := by
  have := isAddHaarMeasure_euclideanHausdorffMeasure_ker hv
  rw [integral_eq_integral_integral_of_map_eq hv (map_kerProdEquivAlong_volume hv) hf,
    NNReal.smul_def, NNReal.coe_inv, coe_nnNorm]

end Volume

/-! ### The divergence identity over a supergraph -/

section Supergraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **No boundary term along invariant directions**: if `s` is invariant under translations
along `u`, then `∫_s Dφ(x) u dμ = 0` for every compactly supported `C¹` function `φ`. -/
theorem setIntegral_fderiv_apply_eq_zero_of_add_smul_mem_iff (μ : Measure E)
    [μ.IsAddHaarMeasure] {s : Set E} (hs : MeasurableSet s) {u : E}
    (hsu : ∀ (x : E) (t : ℝ), x + t • u ∈ s ↔ x ∈ s) {φ : E → F} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) : ∫ x in s, fderiv ℝ φ x u ∂μ = 0 := by
  have hD : Continuous fun x ↦ fderiv ℝ φ x u :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := μ)
    (f := s.indicator fun _ ↦ (1 : ℝ)) (f' := fun _ ↦ 0) (g := φ)
    (g' := fun x ↦ fderiv ℝ φ x u) (v := u) (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (by simp) ?_ ?_ ?_ ?_
  · rw [← integral_indicator hs]
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans (key.trans (by simp))
    by_cases hx : x ∈ s <;> simp [hx]
  · refine ((hD.integrable_of_hasCompactSupport (hφc.fderiv_apply ℝ u)).indicator hs).congr
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ s <;> simp [hx]
  · refine ((hφ.continuous.integrable_of_hasCompactSupport hφc).indicator hs).congr
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ s <;> simp [hx]
  · intro x _
    change HasDerivAt _ _ _
    have : (fun t : ℝ ↦ s.indicator (fun _ ↦ (1 : ℝ)) (x + t • u)) =
        fun _ ↦ s.indicator (fun _ ↦ (1 : ℝ)) x := by
      ext t
      by_cases hx : x ∈ s <;> simp [hsu, hx]
    rw [this]
    exact hasDerivAt_const _ _
  · exact fun x _ ↦ ((hφ.differentiable one_ne_zero) x).hasFDerivAt.hasLineDerivAt u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] {ℓ : E →L[ℝ] ℝ} {v : E}

/-- **The divergence identity over a supergraph**, directional form: for the region
`{x | g (π x) < ℓ x}` above the graph of a `C¹` function `g` over `ker ℓ` (along `v`, `ℓ v = 1`),
every compactly supported `C¹` function `φ : E → F` and every `w : E`,
`∫_{g ∘ π < ℓ} Dφ(x) w dx = ‖ℓ‖⁻¹ ∫_{ker ℓ} (Dg(y) (π w) - ℓ w) φ (y + g y • v) dν(y)`,
`ν = μHE[n-1]`. -/
theorem setIntegral_fderiv_apply_setOf_lt (hv : ℓ v = 1)
    {g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ} (hg : ContDiff ℝ 1 g) {φ : E → F}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (w : E) :
    ∫ x in {x | g (kerProjAlong ℓ hv x) < ℓ x}, fderiv ℝ φ x w =
      ‖ℓ‖⁻¹ • ∫ y, (fderiv ℝ g y (kerProjAlong ℓ hv w) - ℓ w) • φ (graphAlong ℓ v g y)
        ∂μHE[finrank ℝ E - 1] := by
  set π := kerProjAlong ℓ hv
  -- the flattening map `Ψ z = z + g (π z) • v` and `ψ = φ ∘ Ψ`
  set Ψ : E → E := fun z ↦ z + g (π z) • v with hΨ_def
  have hΨS : Ψ = (shearAlong ℓ hv g 0).symm := by ext z; simp [Ψ, π]
  have hΨmp : MeasurePreserving Ψ volume volume := by
    rw [hΨS]; exact measurePreserving_shearAlong_symm ℓ hv volume hg.continuous.measurable
  have hΨme : MeasurableEmbedding Ψ := by
    rw [hΨS, ← coe_shearAlongHomeomorph_symm ℓ hv hg.continuous]
    exact (shearAlongHomeomorph ℓ hv hg.continuous).symm.measurableEmbedding
  have hgd : ∀ y, HasFDerivAt g (fderiv ℝ g y) y :=
    fun y ↦ ((hg.differentiable one_ne_zero) y).hasFDerivAt
  have hΨd : ∀ z, HasFDerivAt Ψ (ContinuousLinearMap.id ℝ E +
      (fderiv ℝ g (π z) ∘L (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))).smulRight v) z := by
    intro z
    exact (hasFDerivAt_id z).add (((hgd (π z)).comp z π.hasFDerivAt).smul_const v)
  set ψ := φ ∘ Ψ
  have hΨc : ContDiff ℝ 1 Ψ := contDiff_id.add ((hg.comp π.contDiff).smul contDiff_const)
  have hψ : ContDiff ℝ 1 ψ := hφ.comp hΨc
  have hψc : HasCompactSupport ψ := by
    have := hφc.comp_homeomorph (shearAlongHomeomorph ℓ hv (c := 0) hg.continuous).symm
    rwa [coe_shearAlongHomeomorph_symm, ← hΨS] at this
  have hφd : ∀ x, HasFDerivAt φ (fderiv ℝ φ x) x :=
    fun x ↦ ((hφ.differentiable one_ne_zero) x).hasFDerivAt
  have hψd : ∀ z, fderiv ℝ ψ z = fderiv ℝ φ (Ψ z) ∘L (ContinuousLinearMap.id ℝ E +
      (fderiv ℝ g (π z) ∘L (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))).smulRight v) :=
    fun z ↦ ((hφd (Ψ z)).comp z (hΨd z)).fderiv
  have hπv : π v = 0 := by ext1; simp [π]
  -- the pointwise splitting of the integrand
  set a : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ := fun y ↦ ℓ w - fderiv ℝ g y (π w)
  have hsplit : ∀ z, fderiv ℝ φ (Ψ z) w =
      fderiv ℝ ψ z (π w) + a (π z) • fderiv ℝ ψ z v := by
    intro z
    rw [hψd]
    simp only [ContinuousLinearMap.comp_apply, _root_.add_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, hπv, map_zero,
      zero_smul, add_zero, a]
    rw [show π (π w : E) = π w from kerProjAlong_coe ℓ hv _, ← map_smul, ← map_add]
    congr 1
    calc w = (π w : E) + ℓ w • v := (coe_kerProjAlong_add_smul ℓ hv w).symm
      _ = _ := by module
  -- flatten the region with `Ψ`
  have hpre : Ψ ⁻¹' {x | g (π x) < ℓ x} = {z | 0 < ℓ z} := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, Ψ, π]
    rw [kerProjAlong_add_smul, map_add, map_smul, hv, smul_eq_mul, mul_one]
    constructor <;> intro h <;> linarith
  have hH : MeasurableSet {z : E | 0 < ℓ z} := measurableSet_lt measurable_const ℓ.measurable
  rw [← hΨmp.setIntegral_preimage_emb hΨme, hpre]
  simp_rw [hsplit]
  have hDψ : ∀ u, Continuous fun z ↦ fderiv ℝ ψ z u :=
    fun u ↦ (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint1 : Integrable (fun z ↦ fderiv ℝ ψ z (π w)) :=
    (hDψ _).integrable_of_hasCompactSupport (hψc.fderiv_apply ℝ _)
  have hac : Continuous a := continuous_const.sub
    ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hint2 : Integrable (fun z ↦ a (π z) • fderiv ℝ ψ z v) :=
    ((hac.comp π.continuous).smul (hDψ v)).integrable_of_hasCompactSupport
      (hψc.fderiv_apply ℝ v).smul_left
  rw [integral_add hint1.integrableOn hint2.integrableOn,
    setIntegral_fderiv_apply_eq_zero_of_add_smul_mem_iff volume hH (u := (π w : E))
      (fun x t ↦ by simp) hψ hψc, zero_add, ← integral_indicator hH,
    integral_eq_inv_norm_smul_integral_integral hv (hint2.indicator hH)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  -- the fundamental theorem of calculus along the transversal line through `y`
  have hind : ∀ t : ℝ, {z | 0 < ℓ z}.indicator (fun z ↦ a (π z) • fderiv ℝ ψ z v)
      ((y : E) + t • v) = (Ioi 0).indicator (fun t ↦ a y • fderiv ℝ ψ ((y : E) + t • v) v) t := by
    intro t
    by_cases ht : 0 < t <;> simp [ht, hv, π]
  have hv0 : v ≠ 0 := ne_zero_of_apply_eq_one hv
  have hemb : Topology.IsClosedEmbedding fun t : ℝ ↦ (y : E) + t • v :=
    (Homeomorph.addLeft (y : E)).isClosedEmbedding.comp (isClosedEmbedding_smul_left hv0)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ ψ ((y : E) + t • v))
      (fderiv ℝ ψ ((y : E) + t • v) v) t := fun t _ ↦ by
    have h1 := ((hasDerivAt_id t).smul_const v).const_add (y : E)
    simp only [id, one_smul] at h1
    exact ((hψ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t h1
  have hint3 : IntegrableOn (fun t : ℝ ↦ fderiv ℝ ψ ((y : E) + t • v) v) (Ioi 0) :=
    ((hDψ v).comp hemb.continuous).integrable_of_hasCompactSupport
      ((hψc.fderiv_apply ℝ v).comp_isClosedEmbedding hemb) |>.integrableOn
  have hlim : Tendsto (fun t : ℝ ↦ ψ ((y : E) + t • v)) atTop (𝓝 0) :=
    ((hψc.comp_isClosedEmbedding hemb).is_zero_at_infty).mono_left atTop_le_cocompact
  simp_rw [hind]
  rw [integral_indicator measurableSet_Ioi, integral_smul,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint3 hlim]
  simp only [zero_smul, add_zero, zero_sub, smul_neg, ← neg_smul, neg_sub, a, ψ,
    Function.comp_apply, Ψ, π, kerProjAlong_coe, graphAlong_apply]

end Supergraph

/-! ### The divergence identity in a chart -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Set E}

/-- **The divergence identity in a chart**: for a chart with `C¹` graph function and a `C¹`
function `φ : E → F` supported in the chart's cylinder,
`∫_{interior Ω} Dφ(x) w dx = ∫_{∂Ω} ⟪w, ν⟫ φ dσ`. -/
theorem GraphChart.setIntegral_interior_fderiv_apply_eq (c : GraphChart R Ω)
    (hg : ContDiff ℝ 1 c.g) {φ : E → F} (hφ : ContDiff ℝ 1 φ)
    (hφs : tsupport φ ⊆ c.cylinder c.r c.h) (w : E) :
    ∫ x in interior Ω, fderiv ℝ φ x w =
      ∫ x, ⟪w, outwardNormal Ω x⟫ • φ x ∂boundaryMeasure Ω := by
  set π := kerProjAlong c.ℓ c.hv
  have hφc : HasCompactSupport φ :=
    isCompact_of_isClosed_isBounded (isClosed_tsupport φ)
      ((c.isBounded_cylinder _ _).subset hφs)
  have hD0 : ∀ x ∉ c.cylinder c.r c.h, fderiv ℝ φ x = 0 := fun x hx ↦
    Function.notMem_support.1 fun h ↦ hx (hφs (support_fderiv_subset ℝ h))
  have h0 : ∀ x ∉ c.cylinder c.r c.h, φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφs h)
  -- the volume side: `interior Ω` may be replaced by the supergraph
  have hL : ∫ x in interior Ω, fderiv ℝ φ x w =
      ∫ x in {x | c.g (π x) < c.ℓ x}, fderiv ℝ φ x w := by
    rw [← integral_indicator isOpen_interior.measurableSet,
      ← integral_indicator (show MeasurableSet {x | c.g (π x) < c.ℓ x} from
        measurableSet_lt (c.continuous_g.comp π.continuous).measurable c.ℓ.measurable)]
    congr 1
    ext x
    by_cases hx : x ∈ c.cylinder c.r c.h
    · have hiff : x ∈ interior Ω ↔ c.g (π x) < c.ℓ x := by
        have h := Set.ext_iff.1 (c.interior_inter_cylinder le_rfl le_rfl) x
        simp only [mem_inter_iff, mem_ofPred_eq, hx, and_true, true_and] at h
        exact h
      by_cases hxi : x ∈ interior Ω
      · simp [indicator_of_mem hxi, indicator_of_mem (show x ∈ {x | c.g (π x) < c.ℓ x} from
          hiff.1 hxi)]
      · rw [indicator_of_notMem hxi, indicator_of_notMem (show x ∉ {x | c.g (π x) < c.ℓ x} from
          fun h ↦ hxi (hiff.2 h))]
    · simp [Set.indicator_apply, hD0 x hx]
  -- the boundary side: the area formula and the chart formula for the normal
  have hR : ∫ x, ⟪w, outwardNormal Ω x⟫ • φ x ∂boundaryMeasure Ω =
      ‖c.ℓ‖⁻¹ • ∫ y, (fderiv ℝ c.g y (π w) - c.ℓ w) • φ (graphAlong c.ℓ c.v c.g y)
        ∂μHE[finrank ℝ E - 1] := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := c.cylinder c.r c.h)
      fun x hx ↦ by simp [h0 x hx],
      c.setIntegral_boundaryMeasure_cylinder le_rfl c.h_pos le_rfl
        (fun y _ ↦ (hg.differentiable one_ne_zero) y),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := ball (π c.center) c.r) (μ := μHE[finrank ℝ E - 1]), ← integral_smul]
    · refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
      have := c.inner_outwardNormal_graphAlong_mul hy
        ((hg.differentiable one_ne_zero) y).hasFDerivAt w
      rw [smul_smul, smul_smul, mul_comm, this, div_eq_inv_mul]
    · intro y hy
      have : graphAlong c.ℓ c.v c.g y ∉ c.cylinder c.r c.h := by
        intro h
        apply hy
        have h1 := h.1
        rw [map_sub, kerProjAlong_graphAlong c.hv] at h1
        exact mem_ball_iff_norm.2 h1
      simp [h0 _ this]
  rw [hL, hR, setIntegral_fderiv_apply_setOf_lt c.hv hg hφ hφc w]

end Chart

/-! ### The divergence identity on bounded `C¹` domains -/

section Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Set E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The outward normal field has norm at most `1` (it is a unit vector or `0`). -/
theorem norm_outwardNormal_le_one (x : E) : ‖outwardNormal Ω x‖ ≤ 1 := by
  by_cases hx : ∃ n, IsOutwardNormal Ω x n
  · exact (isOutwardNormal_outwardNormal_iff.2 hx).norm_eq_one.le
  · simp [outwardNormal, hx]

omit [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Extension of `C^k` functions from a neighbourhood of a closed set**: a function `C^k` on
an open set `O` agrees on every closed `s ⊆ O` with a `C^k` function on `E` (a smooth cutoff
equal to `1` on `s` and supported in `O` times the function). -/
theorem exists_contDiff_eqOn_of_contDiffOn [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ∞} {s O : Set E} (hs : IsClosed s)
    (hO : IsOpen O) (hsO : s ⊆ O) {φ : E → F} (hφ : ContDiffOn ℝ k φ O) :
    ∃ G : E → F, ContDiff ℝ k G ∧ EqOn G φ s := by
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) hs
    (fun _ : Unit ↦ O) (fun _ ↦ hO) fun x hx ↦ mem_iUnion.2 ⟨(), hsO hx⟩
  have hχ : ContDiff ℝ k (f ()) :=
    (contMDiff_iff_contDiff.1 (f ()).contMDiff).of_le (by exact_mod_cast le_top)
  refine ⟨_, contDiff_smul_of_tsupport_subset hχ hO (hf ()) hφ, fun x hx ↦ ?_⟩
  have := f.sum_eq_one hx
  rw [finsum_eq_sum_of_fintype, Fintype.sum_unique] at this
  simp [this]

/-- On a bounded set, a function continuous on an open set containing `closure Ω` is integrable
on `Ω`. -/
private theorem integrableOn_of_continuousOn {G : Type*} [NormedAddCommGroup G]
    (hb : IsBounded Ω) {O : Set E} (hΩO : closure Ω ⊆ O) {f : E → G} (hf : ContinuousOn f O) :
    IntegrableOn f Ω :=
  ((hf.mono hΩO).integrableOn_compact hb.isCompact_closure).mono_set subset_closure

/-- On a bounded `C¹` domain, `⟪w, ν⟫ f` is integrable for the boundary measure for every `f`
continuous on `∂Ω`. -/
theorem HasCkBoundary.integrable_inner_outwardNormal_smul (h : HasCkBoundary 1 Ω)
    (hb : IsBounded Ω) {f : E → F} (hf : ContinuousOn f (frontier Ω)) (w : E) :
    Integrable (fun x ↦ ⟪w, outwardNormal Ω x⟫ • f x) (boundaryMeasure Ω) := by
  have hνm : Measurable (outwardNormal Ω) := h.measurable_outwardNormal le_rfl
  refine (memLp_one_iff_integrable.1 ((h.hasLipschitzBoundary le_rfl).memLp_boundaryMeasure hb
    hf 1)).bdd_smul ‖w‖ (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_outwardNormal_le_one x))

/-- **The divergence identity** (Gauss–Green), directional form: on a bounded set `Ω` with `C¹`
boundary in a finite-dimensional inner product space, with outward unit normal `ν` and surface
measure `σ = boundaryMeasure Ω`, for every function `φ : E → F` of class `C¹` on an open set
containing `closure Ω` and every `w : E`,
`∫_Ω Dφ(x) w dx = ∫_{∂Ω} ⟪w, ν⟫ φ dσ`. -/
theorem HasCkBoundary.setIntegral_fderiv_apply_eq (h : HasCkBoundary 1 Ω) (hb : IsBounded Ω)
    {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {φ : E → F} (hφ : ContDiffOn ℝ 1 φ O)
    (w : E) :
    ∫ x in Ω, fderiv ℝ φ x w = ∫ x, ⟪w, outwardNormal Ω x⟫ • φ x ∂boundaryMeasure Ω := by
  by_cases hF : CompleteSpace F
  swap
  · simp [integral, hF]
  obtain ⟨A⟩ := HasGraphBoundary.nonempty_graphAtlas h hb.isCompact_closure
  obtain ⟨ψ, hψ, hψc, -, hsum, hnone, hsome⟩ := A.exists_smooth_partition hO hΩO
  have hψO : ∀ i, tsupport (ψ i) ⊆ O := by
    rintro (_ | i)
    · exact hnone.trans (interior_subset.trans (subset_closure.trans hΩO))
    · exact (hsome i).trans inter_subset_right
  set φi : Option A.ι → E → F := fun i x ↦ ψ i x • φ x
  have hφi : ∀ i, ContDiff ℝ 1 (φi i) := fun i ↦
    contDiff_smul_of_tsupport_subset ((hψ i).of_le (by exact_mod_cast le_top)) hO (hψO i) hφ
  have hφis : ∀ i, tsupport (φi i) ⊆ tsupport (ψ i) := fun i ↦ tsupport_smul_subset_left _ _
  have hφic : ∀ i, HasCompactSupport (φi i) := fun i ↦ (hψc i).smul_right
  have hsumφ : ∀ x ∈ closure Ω, ∑ i, φi i x = φ x := fun x hx ↦ by
    simp only [φi, ← Finset.sum_smul, hsum x hx, one_smul]
  -- the volume side
  have hL : ∫ x in Ω, fderiv ℝ φ x w = ∑ i, ∫ x in interior Ω, fderiv ℝ (φi i) x w := by
    rw [A.restrict_eq_restrict_interior volume, ← integral_finsetSum _ fun i _ ↦
      (((hφi i).continuous_fderiv one_ne_zero).clm_apply continuous_const
        ).integrable_of_hasCompactSupport ((hφic i).fderiv_apply ℝ w) |>.integrableOn]
    refine setIntegral_congr_fun isOpen_interior.measurableSet fun x hx ↦ ?_
    have hev : (fun y ↦ ∑ i, φi i y) =ᶠ[𝓝 x] φ := by
      filter_upwards [isOpen_interior.mem_nhds hx] with y hy
      exact hsumφ y (subset_closure (interior_subset hy))
    rw [← hev.fderiv_eq, fderiv_fun_sum fun i _ ↦ (hφi i).differentiable one_ne_zero x]
    simp only [FunLike.coe_sum, Finset.sum_apply]
  -- the boundary side
  have hint : ∀ i, Integrable (fun x ↦ ⟪w, outwardNormal Ω x⟫ • φi i x)
      (boundaryMeasure Ω) := fun i ↦
    h.integrable_inner_outwardNormal_smul hb (hφi i).continuous.continuousOn w
  have hR : ∫ x, ⟪w, outwardNormal Ω x⟫ • φ x ∂boundaryMeasure Ω =
      ∑ i, ∫ x, ⟪w, outwardNormal Ω x⟫ • φi i x ∂boundaryMeasure Ω := by
    rw [← integral_finsetSum _ fun i _ ↦ hint i]
    refine integral_congr_ae (ae_mem_frontier_boundaryMeasure.mono fun x hx ↦ ?_)
    simp only [← Finset.smul_sum, hsumφ x (frontier_subset_closure hx)]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases i with _ | j
  · -- the interior piece: both sides vanish
    have hz : ∀ x ∉ interior Ω, φi none x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hnone (hφis none h'))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [Function.notMem_support.1 fun h' ↦ hx (hnone (hφis none
          (support_fderiv_subset ℝ h'))), zero_apply],
      ← setIntegral_univ, setIntegral_fderiv_apply_eq_zero_of_add_smul_mem_iff volume
        MeasurableSet.univ (fun _ _ ↦ by simp) (hφi none) (hφic none)]
    refine (integral_eq_zero_of_ae (ae_mem_frontier_boundaryMeasure.mono fun x hx ↦ ?_)).symm
    simp [hz x hx.2]
  · -- a chart piece
    have hcyl : tsupport (φi (some j)) ⊆ (A.chart j).cylinder (A.chart j).r (A.chart j).h := by
      refine (hφis _).trans ((hsome j).trans (inter_subset_left.trans
        ((A.chart j).cylinder_mono ?_ ?_)))
      · rw [A.chart_r]; linarith [A.r_pos]
      · rw [A.chart_h]; linarith [A.h_pos]
    have hgj : ContDiff ℝ 1 (A.chart j).g := by exact_mod_cast (A.chart j).mem_class
    exact (A.chart j).setIntegral_interior_fderiv_apply_eq hgj (hφi _) hcyl w

end Domain

/-! ### Consequences: vector fields, integration by parts, Green's identities -/

section Consequences

open scoped Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω O : Set E}

/-- On a bounded set with `C¹` boundary, integrals over `Ω` and over `interior Ω` agree. -/
theorem HasCkBoundary.restrict_volume_eq_restrict_interior (h : HasCkBoundary 1 Ω)
    (hb : IsBounded Ω) : (volume : Measure E).restrict Ω = volume.restrict (interior Ω) := by
  obtain ⟨A⟩ := HasGraphBoundary.nonempty_graphAtlas h hb.isCompact_closure
  exact A.restrict_eq_restrict_interior volume

/-- **The divergence identity for finitely many functions and directions**:
`∫_Ω ∑ᵢ Dφᵢ(x) wᵢ dx = ∫_{∂Ω} ∑ᵢ ⟪wᵢ, ν⟫ φᵢ dσ`. -/
theorem HasCkBoundary.setIntegral_sum_fderiv_apply_eq (h : HasCkBoundary 1 Ω)
    (hb : IsBounded Ω) (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {ι : Type*} [Fintype ι]
    {φ : ι → E → F} (hφ : ∀ i, ContDiffOn ℝ 1 (φ i) O) (w : ι → E) :
    ∫ x in Ω, ∑ i, fderiv ℝ (φ i) x (w i) =
      ∫ x, ∑ i, ⟪w i, outwardNormal Ω x⟫ • φ i x ∂boundaryMeasure Ω := by
  rw [integral_finsetSum _ fun i _ ↦ integrableOn_of_continuousOn hb hΩO
      (((hφ i).continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const),
    integral_finsetSum _ fun i _ ↦ h.integrable_inner_outwardNormal_smul hb
      ((hφ i).continuousOn.mono (frontier_subset_closure.trans hΩO)) (w i)]
  exact Finset.sum_congr rfl fun i _ ↦ h.setIntegral_fderiv_apply_eq hb hO hΩO (hφ i) (w i)

/-- **The divergence identity**, operator form: on a bounded `C¹` domain, for `φ : E → F` of
class `C¹` on an open set containing `closure Ω`, `∫_Ω Dφ dx = ∫_{∂Ω} ν ⊗ φ dσ`, where
`(ν ⊗ φ) w = ⟪ν, w⟫ φ`. -/
theorem HasCkBoundary.setIntegral_fderiv_eq (h : HasCkBoundary 1 Ω)
    (hb : IsBounded Ω) (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {φ : E → F}
    (hφ : ContDiffOn ℝ 1 φ O) :
    ∫ x in Ω, fderiv ℝ φ x =
      ∫ x, (innerSL ℝ (outwardNormal Ω x)).smulRight (φ x) ∂boundaryMeasure Ω := by
  have hφf : ContinuousOn φ (frontier Ω) :=
    hφ.continuousOn.mono (frontier_subset_closure.trans hΩO)
  have hφi : Integrable φ (boundaryMeasure Ω) :=
    memLp_one_iff_integrable.1 ((h.hasLipschitzBoundary le_rfl).memLp_boundaryMeasure hb hφf 1)
  have hνm : Measurable (outwardNormal Ω) := h.measurable_outwardNormal le_rfl
  have hint : Integrable (fun x ↦ (innerSL ℝ (outwardNormal Ω x)).smulRight (φ x))
      (boundaryMeasure Ω) := by
    refine hφi.norm.mono' ((StrongDual.smulRightL ℝ E F).aestronglyMeasurable_comp₂
      ((innerSL ℝ).continuous.comp_aestronglyMeasurable hνm.aestronglyMeasurable)
      hφi.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_outwardNormal_le_one x)
  ext w
  rw [ContinuousLinearMap.integral_apply (integrableOn_of_continuousOn hb hΩO
      (hφ.continuousOn_fderiv_of_isOpen hO le_rfl)),
    ContinuousLinearMap.integral_apply hint, h.setIntegral_fderiv_apply_eq hb hO hΩO hφ w]
  congr 1
  ext x
  simp [real_inner_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- Points of `Ω` are points of `O` where a function `C^k` on `O` is `C^k`. -/
private theorem contDiffAt_of_mem [NormedSpace ℝ E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : WithTop ℕ∞} (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {f : E → G}
    (hf : ContDiffOn ℝ k f O) {x : E} (hx : x ∈ interior Ω) : ContDiffAt ℝ k f x :=
  hf.contDiffAt (hO.mem_nhds (hΩO (subset_closure (interior_subset hx))))

/-- **The divergence theorem** (Gauss–Green), vector field form: on a bounded set `Ω` with `C¹`
boundary, for every vector field `V` of class `C¹` on an open set containing `closure Ω`,
`∫_Ω div V dx = ∫_{∂Ω} ⟪V, ν⟫ dσ`, with the basis-free divergence `div V = tr (DV)`. -/
theorem HasCkBoundary.setIntegral_divergence_eq (h : HasCkBoundary 1 Ω) (hb : IsBounded Ω)
    (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {V : E → E} (hV : ContDiffOn ℝ 1 V O) :
    ∫ x in Ω, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) =
      ∫ x, ⟪V x, outwardNormal Ω x⟫ ∂boundaryMeasure Ω := by
  set b := stdOrthonormalBasis ℝ E
  have key := h.setIntegral_sum_fderiv_apply_eq hb hO hΩO
    (φ := fun i x ↦ ⟪b i, V x⟫) (fun i ↦ contDiffOn_const.inner ℝ hV) fun i ↦ b i
  rw [h.restrict_volume_eq_restrict_interior hb] at key ⊢
  convert key using 1
  · refine setIntegral_congr_fun isOpen_interior.measurableSet fun x hx ↦ ?_
    have hVd := ((contDiffAt_of_mem hO hΩO hV hx).differentiableAt one_ne_zero).hasFDerivAt
    rw [LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc : HasFDerivAt (fun y ↦ ⟪b i, V y⟫) ((innerSL ℝ (b i)).comp (fderiv ℝ V x)) x :=
      (innerSL ℝ (b i)).hasFDerivAt.comp x hVd
    rw [hc.fderiv]
    simp [b]
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← b.sum_inner_mul_inner (V x) (outwardNormal Ω x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul, real_inner_comm (b i) (V x), mul_comm]

/-- **Integration by parts against a vector field**: on a bounded `C¹` domain, for `w : E → ℝ`
and `G : E → E` of class `C¹` on an open set containing `closure Ω`,
`∫_Ω Dw(x) (G x) dx = ∫_{∂Ω} w ⟪G, ν⟫ dσ - ∫_Ω w div G dx`, `div G = tr (DG)`. -/
theorem HasCkBoundary.setIntegral_fderiv_apply_field_eq (h : HasCkBoundary 1 Ω)
    (hb : IsBounded Ω) (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {w : E → ℝ} {G : E → E}
    (hw : ContDiffOn ℝ 1 w O) (hG : ContDiffOn ℝ 1 G O) :
    ∫ x in Ω, fderiv ℝ w x (G x) =
      ∫ x, w x * ⟪G x, outwardNormal Ω x⟫ ∂boundaryMeasure Ω -
        ∫ x in Ω, w x * LinearMap.trace ℝ E (fderiv ℝ G x : E →ₗ[ℝ] E) := by
  have htr : Continuous fun A : E →L[ℝ] E ↦ LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) :=
    (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ).continuous_of_finiteDimensional
  have hi1 : IntegrableOn (fun x ↦ fderiv ℝ w x (G x)) Ω :=
    integrableOn_of_continuousOn hb hΩO
      ((hw.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply hG.continuousOn)
  have hi2 : IntegrableOn (fun x ↦ w x * LinearMap.trace ℝ E (fderiv ℝ G x : E →ₗ[ℝ] E)) Ω :=
    integrableOn_of_continuousOn hb hΩO
      (hw.continuousOn.mul (htr.comp_continuousOn (hG.continuousOn_fderiv_of_isOpen hO le_rfl)))
  have key := h.setIntegral_divergence_eq hb hO hΩO (hw.smul hG)
  rw [eq_sub_iff_add_eq, ← integral_add hi1 hi2]
  convert key using 1
  · rw [h.restrict_volume_eq_restrict_interior hb]
    refine setIntegral_congr_fun isOpen_interior.measurableSet fun x hx ↦ ?_
    have hx' : O ∈ 𝓝 x := hO.mem_nhds (hΩO (subset_closure (interior_subset hx)))
    rw [fderiv_smul ((hw.contDiffAt hx').differentiableAt one_ne_zero)
      ((hG.contDiffAt hx').differentiableAt one_ne_zero)]
    simp [add_comm]
  · simp [real_inner_smul_left]

/-- **Integration by parts** on a bounded `C¹` domain, for a continuous bilinear pairing `B`:
`∫_Ω B (Df(x) w) (g x) dx = ∫_{∂Ω} ⟪w, ν⟫ B f g dσ - ∫_Ω B (f x) (Dg(x) w) dx`, for `f`, `g` of
class `C¹` on an open set containing `closure Ω`. -/
theorem HasCkBoundary.setIntegral_bilinear_fderiv_apply_eq (h : HasCkBoundary 1 Ω)
    (hb : IsBounded Ω) (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {G W : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : F →L[ℝ] G →L[ℝ] W) {f : E → F} {g : E → G} (hf : ContDiffOn ℝ 1 f O)
    (hg : ContDiffOn ℝ 1 g O) (w : E) :
    ∫ x in Ω, B (fderiv ℝ f x w) (g x) =
      ∫ x, ⟪w, outwardNormal Ω x⟫ • B (f x) (g x) ∂boundaryMeasure Ω -
        ∫ x in Ω, B (f x) (fderiv ℝ g x w) := by
  have hfg : ContDiffOn ℝ 1 (fun x ↦ B (f x) (g x)) O :=
    (B.contDiff.comp_contDiffOn hf).clm_apply hg
  have hi1 : IntegrableOn (fun x ↦ B (fderiv ℝ f x w) (g x)) Ω :=
    integrableOn_of_continuousOn hb hΩO ((B.continuous.comp_continuousOn
      ((hf.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const)).clm_apply
        hg.continuousOn)
  have hi2 : IntegrableOn (fun x ↦ B (f x) (fderiv ℝ g x w)) Ω :=
    integrableOn_of_continuousOn hb hΩO ((B.continuous.comp_continuousOn hf.continuousOn).clm_apply
      ((hg.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const))
  rw [eq_sub_iff_add_eq, ← integral_add hi1 hi2, ← h.setIntegral_fderiv_apply_eq hb hO hΩO hfg w,
    h.restrict_volume_eq_restrict_interior hb]
  refine setIntegral_congr_fun isOpen_interior.measurableSet fun x hx ↦ ?_
  rw [(B.hasFDerivAt_of_bilinear
    ((contDiffAt_of_mem hO hΩO hf hx).differentiableAt one_ne_zero).hasFDerivAt
    ((contDiffAt_of_mem hO hΩO hg hx).differentiableAt one_ne_zero).hasFDerivAt).fderiv]
  simp [add_comm]

/-- **Integration by parts** on a bounded `C¹` domain, scalar form:
`∫_Ω (Du(x) w) v dx = ∫_{∂Ω} u v ⟪ν, w⟫ dσ - ∫_Ω u (Dv(x) w) dx`. -/
theorem HasCkBoundary.setIntegral_fderiv_apply_mul_eq (h : HasCkBoundary 1 Ω)
    (hb : IsBounded Ω) (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {u v : E → ℝ}
    (hu : ContDiffOn ℝ 1 u O) (hv : ContDiffOn ℝ 1 v O) (w : E) :
    ∫ x in Ω, fderiv ℝ u x w * v x =
      ∫ x, u x * v x * ⟪outwardNormal Ω x, w⟫ ∂boundaryMeasure Ω -
        ∫ x in Ω, u x * fderiv ℝ v x w := by
  have := h.setIntegral_bilinear_fderiv_apply_eq hb hO hΩO (ContinuousLinearMap.mul ℝ ℝ) hu hv w
  simp only [ContinuousLinearMap.mul_apply', smul_eq_mul] at this
  rw [this]
  congr 2
  ext x
  rw [real_inner_comm]
  ring

/-- **The divergence identity, gradient form**: `∫_Ω ⟪∇u, w⟫ dx = ∫_{∂Ω} u ⟪ν, w⟫ dσ`. -/
theorem HasCkBoundary.setIntegral_inner_gradient_eq (h : HasCkBoundary 1 Ω) (hb : IsBounded Ω)
    (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 1 u O) (w : E) :
    ∫ x in Ω, ⟪gradient u x, w⟫ = ∫ x, u x * ⟪outwardNormal Ω x, w⟫ ∂boundaryMeasure Ω := by
  simp only [gradient, InnerProductSpace.toDual_symm_apply]
  rw [h.setIntegral_fderiv_apply_eq hb hO hΩO hu w]
  congr 1
  ext x
  rw [smul_eq_mul, real_inner_comm, mul_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- `D(Du(·) a)(x) b = D²u(x)(b, a)`. -/
private theorem fderiv_fderiv_apply_eq_iteratedFDeriv [NormedSpace ℝ E] {u : E → F} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (a b : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ u y a) x b = iteratedFDeriv ℝ 2 u x ![b, a] := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [iteratedFDeriv_two_apply, (hd.hasFDerivAt.clm_apply (hasFDerivAt_const a x)).fderiv]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Laplacian in the standard orthonormal basis `b`: `Δu(x) = ∑ᵢ D(Du(·) bᵢ)(x) bᵢ`. -/
private theorem laplacian_apply_eq_sum {u : E → F} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    Δ u x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ u y (stdOrthonormalBasis ℝ E i)) x
      (stdOrthonormalBasis ℝ E i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (stdOrthonormalBasis ℝ E)]
  exact Finset.sum_congr rfl fun i _ ↦ (fderiv_fderiv_apply_eq_iteratedFDeriv hu _ _).symm

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Laplacian of a function `C²` on an open set is continuous there. -/
private theorem continuousOn_laplacian (hO : IsOpen O) {u : E → F} (hu : ContDiffOn ℝ 2 u O) :
    ContinuousOn (Δ u) O := by
  have hc : ∀ i, ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ u x (stdOrthonormalBasis ℝ E i)) O :=
    fun i ↦ (hu.fderiv_of_isOpen hO (by norm_num)).clm_apply contDiffOn_const
  exact (continuousOn_finsetSum _ fun i _ ↦
    ((hc i).continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const).congr
      fun x hx ↦ laplacian_apply_eq_sum (hu.contDiffAt (hO.mem_nhds hx))

/-- **Gauss's theorem for the Laplacian**: on a bounded `C¹` domain, for `u : E → F` of class
`C²` on an open set containing `closure Ω`, `∫_Ω Δu dx = ∫_{∂Ω} ∂_ν u dσ`, `∂_ν u = Du(x) ν`. -/
theorem HasCkBoundary.setIntegral_laplacian_eq (h : HasCkBoundary 1 Ω) (hb : IsBounded Ω)
    (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {u : E → F} (hu : ContDiffOn ℝ 2 u O) :
    ∫ x in Ω, Δ u x = ∫ x, fderiv ℝ u x (outwardNormal Ω x) ∂boundaryMeasure Ω := by
  set b := stdOrthonormalBasis ℝ E
  have key := h.setIntegral_sum_fderiv_apply_eq hb hO hΩO
    (φ := fun i x ↦ fderiv ℝ u x (b i))
    (fun i ↦ (hu.fderiv_of_isOpen hO (by norm_num)).clm_apply contDiffOn_const) fun i ↦ b i
  rw [h.restrict_volume_eq_restrict_interior hb] at key ⊢
  convert key using 1
  · exact setIntegral_congr_fun isOpen_interior.measurableSet fun x hx ↦
      laplacian_apply_eq_sum (contDiffAt_of_mem hO hΩO hu hx)
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    conv_lhs => rw [← b.sum_repr' (outwardNormal Ω x)]
    simp [_root_.map_sum, map_smul]

/-- **Gauss's theorem for the Laplacian**, gradient form: `∫_Ω Δu dx = ∫_{∂Ω} ⟪∇u, ν⟫ dσ`. -/
theorem HasCkBoundary.setIntegral_laplacian_eq_inner_gradient (h : HasCkBoundary 1 Ω)
    (hb : IsBounded Ω) (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O) :
    ∫ x in Ω, Δ u x = ∫ x, ⟪gradient u x, outwardNormal Ω x⟫ ∂boundaryMeasure Ω := by
  simp only [gradient, InnerProductSpace.toDual_symm_apply]
  exact h.setIntegral_laplacian_eq hb hO hΩO hu

/-- **Green's first identity**: on a bounded `C¹` domain, for `u : E → ℝ` of class `C¹` and
`v : E → F` of class `C²` on an open set containing `closure Ω`,
`∫_Ω (u Δv + Dv(∇u)) dx = ∫_{∂Ω} u ∂_ν v dσ`. -/
theorem HasCkBoundary.setIntegral_smul_laplacian_add_eq (h : HasCkBoundary 1 Ω)
    (hb : IsBounded Ω) (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {u : E → ℝ} {v : E → F}
    (hu : ContDiffOn ℝ 1 u O) (hv : ContDiffOn ℝ 2 v O) :
    ∫ x in Ω, (u x • Δ v x + fderiv ℝ v x (gradient u x)) =
      ∫ x, u x • fderiv ℝ v x (outwardNormal Ω x) ∂boundaryMeasure Ω := by
  set b := stdOrthonormalBasis ℝ E
  have hc : ∀ i, ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ v x (b i)) O :=
    fun i ↦ (hv.fderiv_of_isOpen hO (by norm_num)).clm_apply contDiffOn_const
  have key := h.setIntegral_sum_fderiv_apply_eq hb hO hΩO
    (φ := fun i x ↦ u x • fderiv ℝ v x (b i)) (fun i ↦ hu.smul (hc i)) fun i ↦ b i
  rw [h.restrict_volume_eq_restrict_interior hb] at key ⊢
  convert key using 1
  · refine setIntegral_congr_fun isOpen_interior.measurableSet fun x hx ↦ ?_
    have hud := ((contDiffAt_of_mem hO hΩO hu hx).differentiableAt one_ne_zero).hasFDerivAt
    have hcd : ∀ i, HasFDerivAt (fun x ↦ fderiv ℝ v x (b i))
        (fderiv ℝ (fun x ↦ fderiv ℝ v x (b i)) x) x := fun i ↦
      ((contDiffAt_of_mem hO hΩO (hc i) hx).differentiableAt one_ne_zero).hasFDerivAt
    have hsm : ∀ i, fderiv ℝ (fun x ↦ u x • fderiv ℝ v x (b i)) x (b i) =
        fderiv ℝ u x (b i) • fderiv ℝ v x (b i) +
          u x • fderiv ℝ (fun x ↦ fderiv ℝ v x (b i)) x (b i) := fun i ↦ by
      rw [show (fun x ↦ u x • fderiv ℝ v x (b i)) = u • fun x ↦ fderiv ℝ v x (b i) from rfl,
        (hud.smul (hcd i)).fderiv]
      simp [add_comm]
    have hgrad : fderiv ℝ v x (gradient u x) = ∑ i, fderiv ℝ u x (b i) • fderiv ℝ v x (b i) := by
      conv_lhs => rw [← b.sum_repr' (gradient u x)]
      simp only [_root_.map_sum, map_smul, gradient]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    simp only [hsm, Finset.sum_add_distrib, ← Finset.smul_sum, hgrad,
      laplacian_apply_eq_sum (contDiffAt_of_mem hO hΩO hv hx), add_comm]
    rfl
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    conv_lhs => rw [← b.sum_repr' (outwardNormal Ω x)]
    simp [_root_.map_sum, map_smul, Finset.smul_sum, smul_comm (u x)]

/-- **Green's first identity**, scalar form: for `u` of class `C¹` and `v` of class `C²` on an
open set containing `closure Ω`, `∫_Ω (u Δv + ⟪∇u, ∇v⟫) dx = ∫_{∂Ω} u ⟪∇v, ν⟫ dσ`. -/
theorem HasCkBoundary.setIntegral_mul_laplacian_add_inner_gradient_eq (h : HasCkBoundary 1 Ω)
    (hb : IsBounded Ω) (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {u v : E → ℝ}
    (hu : ContDiffOn ℝ 1 u O) (hv : ContDiffOn ℝ 2 v O) :
    ∫ x in Ω, (u x * Δ v x + ⟪gradient u x, gradient v x⟫) =
      ∫ x, u x * ⟪gradient v x, outwardNormal Ω x⟫ ∂boundaryMeasure Ω := by
  have := h.setIntegral_smul_laplacian_add_eq hb hO hΩO hu hv
  simp only [smul_eq_mul] at this
  convert this using 3 with x x
  · rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  · rw [gradient, InnerProductSpace.toDual_symm_apply]

/-- **Green's second identity**: for `u`, `v` of class `C²` on an open set containing
`closure Ω`, `∫_Ω (u Δv - v Δu) dx = ∫_{∂Ω} u ⟪∇v, ν⟫ dσ - ∫_{∂Ω} v ⟪∇u, ν⟫ dσ`. -/
theorem HasCkBoundary.setIntegral_mul_laplacian_sub_eq (h : HasCkBoundary 1 Ω)
    (hb : IsBounded Ω) (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {u v : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hv : ContDiffOn ℝ 2 v O) :
    ∫ x in Ω, (u x * Δ v x - v x * Δ u x) =
      ∫ x, u x * ⟪gradient v x, outwardNormal Ω x⟫ ∂boundaryMeasure Ω -
        ∫ x, v x * ⟪gradient u x, outwardNormal Ω x⟫ ∂boundaryMeasure Ω := by
  have hgrad : ∀ {f : E → ℝ}, ContDiffOn ℝ 2 f O → ContinuousOn (gradient f) O := fun hf ↦
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen hO (by norm_num))
  have hi1 : IntegrableOn (fun x ↦ u x * Δ v x + ⟪gradient u x, gradient v x⟫) Ω :=
    integrableOn_of_continuousOn hb hΩO ((hu.continuousOn.mul (continuousOn_laplacian hO hv)).add
      ((hgrad hu).inner (hgrad hv)))
  have hi2 : IntegrableOn (fun x ↦ v x * Δ u x + ⟪gradient v x, gradient u x⟫) Ω :=
    integrableOn_of_continuousOn hb hΩO ((hv.continuousOn.mul (continuousOn_laplacian hO hu)).add
      ((hgrad hv).inner (hgrad hu)))
  rw [← h.setIntegral_mul_laplacian_add_inner_gradient_eq hb hO hΩO (hu.of_le (by norm_num)) hv,
    ← h.setIntegral_mul_laplacian_add_inner_gradient_eq hb hO hΩO (hv.of_le (by norm_num)) hu,
    ← integral_sub hi1 hi2]
  congr 1
  ext x
  rw [real_inner_comm (gradient v x)]
  ring

end Consequences

end PDEResLib
