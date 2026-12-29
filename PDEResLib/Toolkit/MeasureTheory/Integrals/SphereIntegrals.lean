import PDEResLib.Toolkit.MeasureTheory.Integrals.PolarCoordinates
import PDEResLib.Toolkit.Calculus.Integration.UnitBallVolumeSphereArea
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Integrals over the unit sphere of a finite-dimensional inner product space

Let `E` be a finite-dimensional real inner product space of dimension `n` and `σ = volume.toSphere`
Mathlib's polar surface measure on the unit sphere `S = sphere 0 1` (normalised so that
`σ S = n · vol (ball 0 1) = |S^{n−1}|`).

## Main results

* `PDEResLib.sphereMeasurableEquiv A`: the restriction of a linear isometry equivalence `A` to the
  unit spheres; it sends `μ.toSphere` to `ν.toSphere` when `A` sends `μ` to `ν`
  (`PDEResLib.measurePreserving_sphereMeasurableEquiv`); integral forms
  `PDEResLib.integral_toSphere_comp_linearIsometryEquiv`,
  `PDEResLib.lintegral_toSphere_comp_linearIsometryEquiv`.
* `PDEResLib.integral_toSphere_inner_inner_swap`: the **exchange identity** (Bobylev's remark)
  `∫ F(⟪k, σ⟫, ⟪ℓ, σ⟫) dσ = ∫ F(⟪ℓ, σ⟫, ⟪k, σ⟫) dσ` for `‖k‖ = ‖ℓ‖` (lower-integral form
  `PDEResLib.lintegral_toSphere_inner_inner_swap`); in particular `∫ F(⟪k, σ⟫) dσ` depends only
  on `‖k‖` (`PDEResLib.integral_toSphere_comp_inner_of_norm_eq`).
* `PDEResLib.integral_toSphere_smul_coe_eq`: **azimuthal symmetry**,
  `∫ F(⟪e, σ⟫) σ dσ = (∫ F(⟪e, σ⟫) ⟪e, σ⟫ dσ) e` for a unit vector `e`; the cancellation
  `∫ F(⟪e, σ⟫)(σ − ⟪e, σ⟫e) dσ = 0` for **every** `F` (no integrability,
  `PDEResLib.integral_toSphere_smul_sub_inner_smul_eq_zero`) and the weighted form
  `∫ F(⟪e, σ⟫)(e − σ) dσ = (∫ F(⟪e, σ⟫)(1 − ⟪e, σ⟫) dσ) e`
  (`PDEResLib.integral_toSphere_smul_sub_eq`).
* `PDEResLib.lintegral_lintegral_toSphere_swap`: the **polar exchange**
  `∫∫ F(u, σ) dσ du = ∫∫ F(|u|σ, û) dσ du`; as an identity of measures
  (`PDEResLib.map_prod_toSphere_swap`) and for Bochner integrals
  (`PDEResLib.integral_prod_toSphere_swap`, integrable `F`).
* `PDEResLib.lintegral_toSphere_comp_inner`: the **zonal formula**, for `n ≥ 2` and unit `e`,
  `∫_S F(⟪e, σ⟫) dσ = |S^{n−2}| ∫_0^π F(cos θ) sinⁿ⁻² θ dθ`, with
  `|S^{n−2}| = UnitSphereArea.unitSphereArea (n − 1)`; the push-forward form
  `PDEResLib.map_toSphere_inner` and the Bochner form `PDEResLib.integral_toSphere_comp_inner`.

## Implementation notes

The exchange identity and the azimuthal symmetry follow from the invariance of `σ` under the
reflections `(ℝ ∙ (k − ℓ))ᗮ.reflection` (exchanging `k` and `ℓ`) and `(ℝ ∙ w)ᗮ.reflection`,
`w ⊥ e` (fixing `e`). The zonal formula compares two evaluations of `∫_E F(⟪e, x⟫/‖x‖) 1_{‖x‖<1}`:
polar coordinates in `E`, and the splitting `E ≅ ℝ × ℝⁿ⁻¹` along an orthonormal basis, followed by
polar coordinates in `ℝⁿ⁻¹` and planar polar coordinates (`polarCoord`) in the remaining
two variables.
-/

open MeasureTheory Measure Set Metric Module Real
open scoped ENNReal Pointwise RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ### Linear isometries act on the unit sphere preserving `toSphere` -/

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
/-- `A σ` belongs to `sphere (0 : F) 1`. -/
private theorem linearIsometryEquiv_mem_sphere [NormedSpace ℝ F] [NormedSpace ℝ E]
    (A : E ≃ₗᵢ[ℝ] F) (σ : sphere (0 : E) 1) :
    A σ ∈ sphere (0 : F) 1 := by
  rw [mem_sphere_zero_iff_norm, A.norm_map, norm_eq_of_mem_sphere]

/-- The restriction of a linear isometry equivalence to the unit spheres, as a measurable
equivalence. -/
def sphereMeasurableEquiv (A : E ≃ₗᵢ[ℝ] F) : sphere (0 : E) 1 ≃ᵐ sphere (0 : F) 1 where
  toFun σ := ⟨A σ, linearIsometryEquiv_mem_sphere A σ⟩
  invFun σ := ⟨A.symm σ, linearIsometryEquiv_mem_sphere A.symm σ⟩
  left_inv σ := Subtype.ext (A.symm_apply_apply σ)
  right_inv σ := Subtype.ext (A.apply_symm_apply σ)
  measurable_toFun := ((A.continuous.comp continuous_subtypeVal).subtype_mk _).measurable
  measurable_invFun := ((A.symm.continuous.comp continuous_subtypeVal).subtype_mk _).measurable

/-- `((sphereMeasurableEquiv A σ : sphere (0 : F) 1) : F)` equals `A σ`. -/
@[simp] theorem sphereMeasurableEquiv_apply_coe (A : E ≃ₗᵢ[ℝ] F) (σ : sphere (0 : E) 1) :
    ((sphereMeasurableEquiv A σ : sphere (0 : F) 1) : F) = A σ := rfl

/-- `(((sphereMeasurableEquiv A).symm σ : sphere (0 : E) 1) : E)` equals `A.symm σ`. -/
@[simp] theorem sphereMeasurableEquiv_symm_apply_coe (A : E ≃ₗᵢ[ℝ] F) (σ : sphere (0 : F) 1) :
    (((sphereMeasurableEquiv A).symm σ : sphere (0 : E) 1) : E) = A.symm σ := rfl

/-- A linear isometry equivalence sending `μ` to `ν` sends `μ.toSphere` to `ν.toSphere`. -/
theorem measurePreserving_sphereMeasurableEquiv (A : E ≃ₗᵢ[ℝ] F) {μ : Measure E}
    {ν : Measure F} (hA : MeasurePreserving A μ ν) :
    MeasurePreserving (sphereMeasurableEquiv A) μ.toSphere ν.toSphere := by
  refine ⟨(sphereMeasurableEquiv A).measurable, ?_⟩
  ext s hs
  have hs' := (sphereMeasurableEquiv A).measurable hs
  have hset : Ioo (0 : ℝ) 1 • ((↑) '' (sphereMeasurableEquiv A ⁻¹' s) : Set E) =
      A ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x
    simp only [Set.mem_smul, mem_image, mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right]
    constructor
    · rintro ⟨t, ht, y, ⟨hy, hys⟩, rfl⟩
      refine ⟨t, ht, A y, ⟨linearIsometryEquiv_mem_sphere A ⟨y, hy⟩, ?_⟩, ?_⟩
      · exact hys
      · rw [map_smul]
    · rintro ⟨t, ht, y, ⟨hy, hys⟩, hx⟩
      refine ⟨t, ht, A.symm y, ⟨?_, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, A.symm.norm_map]; exact mem_sphere_zero_iff_norm.1 hy
      · convert hys; exact A.apply_symm_apply y
      · rw [← map_smul, hx, A.symm_apply_apply]
  rw [Measure.map_apply (sphereMeasurableEquiv A).measurable hs, toSphere_apply' _ hs',
    toSphere_apply' _ hs, hset, A.toLinearEquiv.finrank_eq]
  have hA' : MeasurePreserving A.toHomeomorph.toMeasurableEquiv μ ν := hA
  exact congrArg _ (hA'.measure_preimage_equiv _)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Integrals over the unit sphere are invariant under linear isometry equivalences. -/
theorem integral_toSphere_comp_linearIsometryEquiv (A : E ≃ₗᵢ[ℝ] F) (g : F → G) :
    ∫ σ : sphere (0 : E) 1, g (A σ) ∂(volume : Measure E).toSphere =
      ∫ σ : sphere (0 : F) 1, g σ ∂(volume : Measure F).toSphere :=
  (measurePreserving_sphereMeasurableEquiv A A.measurePreserving).integral_comp'
    (fun σ ↦ g σ)

/-- Lower integrals over the unit sphere are invariant under linear isometry equivalences. -/
theorem lintegral_toSphere_comp_linearIsometryEquiv (A : E ≃ₗᵢ[ℝ] F) (g : F → ℝ≥0∞) :
    ∫⁻ σ : sphere (0 : E) 1, g (A σ) ∂(volume : Measure E).toSphere =
      ∫⁻ σ : sphere (0 : F) 1, g σ ∂(volume : Measure F).toSphere :=
  (measurePreserving_sphereMeasurableEquiv A A.measurePreserving).lintegral_comp_emb
    (sphereMeasurableEquiv A).measurableEmbedding (fun σ ↦ g σ)

/-! ### The exchange identity -/

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The reflection in `(ℝ ∙ (k − ℓ))ᗮ` exchanges `k` and `ℓ` when `‖k‖ = ‖ℓ‖`. -/
private theorem inner_reflection_swap {k l : E} (h : ‖k‖ = ‖l‖) (σ : E) :
    ⟪k, (ℝ ∙ (k - l))ᗮ.reflection σ⟫ = ⟪l, σ⟫ ∧ ⟪l, (ℝ ∙ (k - l))ᗮ.reflection σ⟫ = ⟪k, σ⟫ := by
  set R := (ℝ ∙ (k - l))ᗮ.reflection
  have hk : R k = l := Submodule.reflection_sub h
  have hl : R l = k := by rw [← hk, Submodule.reflection_reflection]
  constructor
  · rw [← R.inner_map_map, Submodule.reflection_reflection, hk]
  · rw [← R.inner_map_map, Submodule.reflection_reflection, hl]

/-- **Exchange identity** (Bobylev's remark): for `‖k‖ = ‖ℓ‖`,
`∫ F(⟪k, σ⟫, ⟪ℓ, σ⟫) dσ = ∫ F(⟪ℓ, σ⟫, ⟪k, σ⟫) dσ`. -/
theorem integral_toSphere_inner_inner_swap {k l : E} (h : ‖k‖ = ‖l‖) (F : ℝ → ℝ → G) :
    ∫ σ : sphere (0 : E) 1, F ⟪k, σ⟫ ⟪l, σ⟫ ∂(volume : Measure E).toSphere =
      ∫ σ : sphere (0 : E) 1, F ⟪l, σ⟫ ⟪k, σ⟫ ∂(volume : Measure E).toSphere := by
  rw [← integral_toSphere_comp_linearIsometryEquiv (ℝ ∙ (k - l))ᗮ.reflection
    (fun x ↦ F ⟪k, x⟫ ⟪l, x⟫)]
  simp only [(inner_reflection_swap h _).1, (inner_reflection_swap h _).2]

/-- **Exchange identity** for lower integrals: for `‖k‖ = ‖ℓ‖`,
`∫⁻ F(⟪k, σ⟫, ⟪ℓ, σ⟫) dσ = ∫⁻ F(⟪ℓ, σ⟫, ⟪k, σ⟫) dσ`. -/
theorem lintegral_toSphere_inner_inner_swap {k l : E} (h : ‖k‖ = ‖l‖) (F : ℝ → ℝ → ℝ≥0∞) :
    ∫⁻ σ : sphere (0 : E) 1, F ⟪k, σ⟫ ⟪l, σ⟫ ∂(volume : Measure E).toSphere =
      ∫⁻ σ : sphere (0 : E) 1, F ⟪l, σ⟫ ⟪k, σ⟫ ∂(volume : Measure E).toSphere := by
  rw [← lintegral_toSphere_comp_linearIsometryEquiv (ℝ ∙ (k - l))ᗮ.reflection
    (fun x ↦ F ⟪k, x⟫ ⟪l, x⟫)]
  simp only [(inner_reflection_swap h _).1, (inner_reflection_swap h _).2]

/-- `∫ F(⟪k, σ⟫) dσ` depends only on `‖k‖`. -/
theorem integral_toSphere_comp_inner_of_norm_eq {k l : E} (h : ‖k‖ = ‖l‖) (F : ℝ → G) :
    ∫ σ : sphere (0 : E) 1, F ⟪k, σ⟫ ∂(volume : Measure E).toSphere =
      ∫ σ : sphere (0 : E) 1, F ⟪l, σ⟫ ∂(volume : Measure E).toSphere :=
  integral_toSphere_inner_inner_swap h fun a _ ↦ F a

/-- `∫⁻ F(⟪k, σ⟫) dσ` depends only on `‖k‖`. -/
theorem lintegral_toSphere_comp_inner_of_norm_eq {k l : E} (h : ‖k‖ = ‖l‖) (F : ℝ → ℝ≥0∞) :
    ∫⁻ σ : sphere (0 : E) 1, F ⟪k, σ⟫ ∂(volume : Measure E).toSphere =
      ∫⁻ σ : sphere (0 : E) 1, F ⟪l, σ⟫ ∂(volume : Measure E).toSphere :=
  lintegral_toSphere_inner_inner_swap h fun a _ ↦ F a

/-! ### Azimuthal symmetry -/

/-- **Azimuthal symmetry**: for a unit vector `e` and `F(⟪e, ·⟫)` integrable on the sphere,
`∫ F(⟪e, σ⟫) σ dσ = (∫ F(⟪e, σ⟫) ⟪e, σ⟫ dσ) e`. -/
theorem integral_toSphere_smul_coe_eq {e : E} (he : ‖e‖ = 1) {F : ℝ → ℝ}
    (hF : Integrable (fun σ : sphere (0 : E) 1 ↦ F ⟪e, σ⟫) (volume : Measure E).toSphere) :
    ∫ σ : sphere (0 : E) 1, F ⟪e, σ⟫ • (σ : E) ∂(volume : Measure E).toSphere =
      (∫ σ : sphere (0 : E) 1, F ⟪e, σ⟫ * ⟪e, σ⟫ ∂(volume : Measure E).toSphere) • e := by
  set v := ∫ σ : sphere (0 : E) 1, F ⟪e, σ⟫ • (σ : E) ∂(volume : Measure E).toSphere
  have hint : Integrable (fun σ : sphere (0 : E) 1 ↦ F ⟪e, σ⟫ • (σ : E))
      (volume : Measure E).toSphere :=
    hF.norm.mono' (hF.aestronglyMeasurable.smul continuous_subtypeVal.aestronglyMeasurable)
      (ae_of_all _ fun σ ↦ by rw [norm_smul, norm_eq_of_mem_sphere, mul_one])
  -- `v` is orthogonal to every `w ⊥ e`, by the reflection in `(ℝ ∙ w)ᗮ`.
  have hperp : ∀ w : E, ⟪w, e⟫ = 0 → ⟪w, v⟫ = 0 := by
    intro w hw
    set R := (ℝ ∙ w)ᗮ.reflection
    have hRe : R e = e := Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hw)
    have hRv : R v = v := by
      calc R v = ∫ σ : sphere (0 : E) 1, R (F ⟪e, σ⟫ • (σ : E)) ∂(volume : Measure E).toSphere :=
            (R.toLinearIsometry.integral_comp_comm _).symm
        _ = ∫ σ : sphere (0 : E) 1, F ⟪e, R σ⟫ • R σ ∂(volume : Measure E).toSphere := by
            refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
            simp only [map_smul]
            rw [← R.inner_map_map e σ, hRe]
        _ = v := integral_toSphere_comp_linearIsometryEquiv R (fun x ↦ F ⟪e, x⟫ • x)
    have h : ⟪w, v⟫ = -⟪w, v⟫ := by
      conv_lhs => rw [← hRv, ← R.inner_map_map, Submodule.reflection_reflection]
      rw [Submodule.reflection_orthogonalComplement_singleton_eq_neg, inner_neg_left]
    linarith
  -- hence `v = ⟪e, v⟫ e`.
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hv : v = ⟪e, v⟫ • e := by
    set w := v - ⟪e, v⟫ • e
    have hwe : ⟪w, e⟫ = 0 := by
      rw [inner_sub_left, inner_smul_left, hee, real_inner_comm]; simp
    have hww : ⟪w, w⟫ = 0 := by
      rw [inner_sub_right, inner_smul_right, hperp w hwe, hwe, mul_zero, sub_zero]
    exact (sub_eq_zero.1 (inner_self_eq_zero.1 hww))
  rw [hv]
  congr 1
  refine (integral_inner hint e).symm.trans (integral_congr_ae (ae_of_all _ fun σ ↦ ?_))
  simp only [inner_smul_right, mul_comm]

/-- **Azimuthal cancellation**: for a unit vector `e` and **any** `F`, the component of `σ`
orthogonal to `e` averages to zero against `F(⟪e, σ⟫)`:
`∫ F(⟪e, σ⟫) (σ − ⟪e, σ⟫ e) dσ = 0`. No integrability is needed: the reflection in the line
`ℝ e` preserves the integrand up to sign. -/
theorem integral_toSphere_smul_sub_inner_smul_eq_zero {e : E} (he : ‖e‖ = 1) (F : ℝ → ℝ) :
    ∫ σ : sphere (0 : E) 1, F ⟪e, σ⟫ • ((σ : E) - ⟪e, σ⟫ • e) ∂(volume : Measure E).toSphere =
      0 := by
  set R := (ℝ ∙ e).reflection
  have hR : ∀ x : E, R x = (2 * ⟪e, x⟫) • e - x := fun x ↦ by
    rw [Submodule.reflection_singleton_apply, he]
    simp only [RCLike.ofReal_real_eq_id, id, one_pow, div_one]
    module
  have hRe : ∀ x : E, ⟪e, R x⟫ = ⟪e, x⟫ := fun x ↦ by
    rw [hR, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    ring
  have h := integral_toSphere_comp_linearIsometryEquiv R
    (fun x ↦ F ⟪e, x⟫ • (x - ⟪e, x⟫ • e))
  have hneg : ∀ x : E, F ⟪e, R x⟫ • (R x - ⟪e, R x⟫ • e) = -(F ⟪e, x⟫ • (x - ⟪e, x⟫ • e)) :=
    fun x ↦ by
      rw [hRe, hR]
      module
  simp only [hneg, integral_neg] at h
  set I := ∫ σ : sphere (0 : E) 1, F ⟪e, σ⟫ • ((σ : E) - ⟪e, σ⟫ • e) ∂(volume : Measure E).toSphere
  have h2 : (2 : ℝ) • I = 0 := by
    rw [two_smul]
    nth_rw 1 [← h]
    exact neg_add_cancel I
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **Azimuthal symmetry, weighted form**: for a unit vector `e` and `F` with
`σ ↦ F(⟪e, σ⟫)(e − σ)` integrable,
`∫ F(⟪e, σ⟫) (e − σ) dσ = (∫ F(⟪e, σ⟫)(1 − ⟪e, σ⟫) dσ) e`.
Only the integrability of the left side is assumed (it implies that of the right side, since
`1 − ⟪e, σ⟫ = |e − σ|²/2 ≤ |e − σ|`). -/
theorem integral_toSphere_smul_sub_eq {e : E} (he : ‖e‖ = 1) {F : ℝ → ℝ}
    (hF : Integrable (fun σ : sphere (0 : E) 1 ↦ F ⟪e, σ⟫ • (e - σ))
      (volume : Measure E).toSphere) :
    ∫ σ : sphere (0 : E) 1, F ⟪e, σ⟫ • (e - σ) ∂(volume : Measure E).toSphere =
      (∫ σ : sphere (0 : E) 1, F ⟪e, σ⟫ * (1 - ⟪e, σ⟫) ∂(volume : Measure E).toSphere) • e := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hin : ∀ σ : E, ⟪F ⟪e, σ⟫ • (e - σ), e⟫ = F ⟪e, σ⟫ * (1 - ⟪e, σ⟫) := fun σ ↦ by
    rw [real_inner_smul_left, inner_sub_left, hee, real_inner_comm]
  have h1 : Integrable (fun σ : sphere (0 : E) 1 ↦ (F ⟪e, σ⟫ * (1 - ⟪e, σ⟫)) • e)
      (volume : Measure E).toSphere := by
    simp only [← hin]
    exact (hF.inner_const e).smul_const e
  have hsplit : ∀ σ : E, F ⟪e, σ⟫ • (e - σ) =
      (F ⟪e, σ⟫ * (1 - ⟪e, σ⟫)) • e - F ⟪e, σ⟫ • (σ - ⟪e, σ⟫ • e) := fun σ ↦ by
    module
  have h2 : Integrable (fun σ : sphere (0 : E) 1 ↦ F ⟪e, σ⟫ • ((σ : E) - ⟪e, σ⟫ • e))
      (volume : Measure E).toSphere := by
    have h : (fun σ : sphere (0 : E) 1 ↦ F ⟪e, σ⟫ • ((σ : E) - ⟪e, σ⟫ • e)) =
        fun σ : sphere (0 : E) 1 ↦ (F ⟪e, (σ : E)⟫ * (1 - ⟪e, (σ : E)⟫)) • e -
          F ⟪e, (σ : E)⟫ • (e - σ) := funext fun σ ↦ by
      module
    rw [h]
    exact h1.sub hF
  simp only [hsplit]
  rw [integral_sub h1 h2, integral_toSphere_smul_sub_inner_smul_eq_zero he, sub_zero,
    integral_smul_const]

/-! ### Exchanging the direction of `u` and the sphere variable -/

/-- **Polar exchange**: for measurable `F ≥ 0`, `∫∫ F(u, σ) dσ du = ∫∫ F(|u|σ, û) dσ du` with
`û = u/|u|`; in polar coordinates `u = rω` the substitution exchanges `ω` and `σ`. -/
theorem lintegral_lintegral_toSphere_swap [Nontrivial E] {F : E → E → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ u, ∫⁻ σ : sphere (0 : E) 1, F u σ ∂(volume : Measure E).toSphere =
      ∫⁻ u, ∫⁻ σ : sphere (0 : E) 1, F (‖u‖ • (σ : E)) (‖u‖⁻¹ • u)
        ∂(volume : Measure E).toSphere := by
  have hc : Measurable fun p : E × sphere (0 : E) 1 ↦ (p.2 : E) :=
    measurable_subtypeVal.comp measurable_snd
  have hm1 : Measurable fun u : E ↦
      ∫⁻ σ : sphere (0 : E) 1, F u σ ∂(volume : Measure E).toSphere :=
    (hF.comp (measurable_fst.prodMk hc)).lintegral_prod_right'
  have hm2 : Measurable fun u : E ↦ ∫⁻ σ : sphere (0 : E) 1,
      F (‖u‖ • (σ : E)) (‖u‖⁻¹ • u) ∂(volume : Measure E).toSphere :=
    (hF.comp ((measurable_fst.norm.smul hc).prodMk
      (measurable_fst.norm.inv.smul measurable_fst))).lintegral_prod_right'
  rw [lintegral_eq_lintegral_Ioi_lintegral_toSphere volume hm1,
    lintegral_eq_lintegral_Ioi_lintegral_toSphere volume hm2]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  congr 1
  have key : ∀ ω σ : sphere (0 : E) 1, F (‖r • (ω : E)‖ • (σ : E)) (‖r • (ω : E)‖⁻¹ • r • (ω : E))
      = F (r • (σ : E)) ω := fun ω σ ↦ by
    rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere ω, mul_one, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul]
  simp only [key]
  exact lintegral_lintegral_swap (hF.comp ((measurable_const.smul
    (measurable_subtypeVal.comp measurable_fst)).prodMk
      (measurable_subtypeVal.comp measurable_snd))).aemeasurable

/-- **Polar exchange**, measure form: the map `(u, σ) ↦ (|u|σ, û)` sends `du dσ` to the image
of `du dσ` in `E × E`. -/
theorem map_prod_toSphere_swap [Nontrivial E] :
    ((volume : Measure E).prod (volume : Measure E).toSphere).map
        (fun p : E × sphere (0 : E) 1 ↦ (‖p.1‖ • (p.2 : E), ‖p.1‖⁻¹ • p.1)) =
      ((volume : Measure E).prod (volume : Measure E).toSphere).map
        (fun p : E × sphere (0 : E) 1 ↦ (p.1, (p.2 : E))) := by
  have hc : Measurable fun p : E × sphere (0 : E) 1 ↦ (p.2 : E) :=
    measurable_subtypeVal.comp measurable_snd
  have hT : Measurable fun p : E × sphere (0 : E) 1 ↦ (‖p.1‖ • (p.2 : E), ‖p.1‖⁻¹ • p.1) :=
    (measurable_fst.norm.smul hc).prodMk (measurable_fst.norm.inv.smul measurable_fst)
  have hι : Measurable fun p : E × sphere (0 : E) 1 ↦ (p.1, (p.2 : E)) :=
    measurable_fst.prodMk hc
  ext s hs
  rw [map_apply hT hs, map_apply hι hs, ← lintegral_indicator_one (hT hs),
    ← lintegral_indicator_one (hι hs), lintegral_prod _
      (measurable_one.indicator (hT hs)).aemeasurable,
    lintegral_prod _ (measurable_one.indicator (hι hs)).aemeasurable]
  have := lintegral_lintegral_toSphere_swap (E := E) (F := fun u x ↦ s.indicator 1 (u, x))
    ((measurable_one.indicator hs).comp (by fun_prop))
  exact this.symm

/-- **Polar exchange**, Bochner form: for `(u, σ) ↦ F(u, σ)` almost everywhere strongly measurable
on `E × S`, `∫∫ F(|u|σ, û) du dσ = ∫∫ F(u, σ) du dσ` (product measure). -/
theorem integral_prod_toSphere_swap [Nontrivial E] {F : E → E → G}
    (hF : AEStronglyMeasurable (fun p : E × sphere (0 : E) 1 ↦ F p.1 p.2)
    ((volume : Measure E).prod (volume : Measure E).toSphere)) :
    ∫ p : E × sphere (0 : E) 1, F (‖p.1‖ • (p.2 : E)) (‖p.1‖⁻¹ • p.1)
        ∂(volume : Measure E).prod (volume : Measure E).toSphere =
      ∫ p : E × sphere (0 : E) 1, F p.1 p.2
        ∂(volume : Measure E).prod (volume : Measure E).toSphere := by
  have hι : MeasurableEmbedding fun p : E × sphere (0 : E) 1 ↦ (p.1, (p.2 : E)) :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet)
  have hT : Measurable fun p : E × sphere (0 : E) 1 ↦ (‖p.1‖ • (p.2 : E), ‖p.1‖⁻¹ • p.1) :=
    (measurable_fst.norm.smul (measurable_subtypeVal.comp measurable_snd)).prodMk
      (measurable_fst.norm.inv.smul measurable_fst)
  have hm : AEStronglyMeasurable (Function.uncurry F)
      (((volume : Measure E).prod (volume : Measure E).toSphere).map
        (fun p : E × sphere (0 : E) 1 ↦ (p.1, (p.2 : E)))) :=
    hι.aestronglyMeasurable_map_iff.2 hF
  rw [← map_prod_toSphere_swap] at hm
  have h1 := integral_map hT.aemeasurable hm
  rw [map_prod_toSphere_swap] at h1
  rw [show (∫ p : E × sphere (0 : E) 1, F p.1 p.2
      ∂(volume : Measure E).prod (volume : Measure E).toSphere) =
      ∫ p : E × sphere (0 : E) 1, Function.uncurry F (p.1, (p.2 : E))
        ∂(volume : Measure E).prod (volume : Measure E).toSphere from rfl,
    ← hι.integral_map (Function.uncurry F), h1]
  rfl

/-! ### The zonal formula -/

/-- Splitting `E ≅ ℝ × ℝᵐ` along an orthonormal basis `b`: for `g(t, r)` measurable,
`∫⁻_E g(⟪b₀, x⟫, ‖x‖) dx = ∫⁻_{ℝ × ℝᵐ} g(t, √(t² + ‖y‖²)) d(t, y)`. -/
private theorem lintegral_inner_basis_norm {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {g : ℝ → ℝ → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    ∫⁻ x : E, g ⟪b 0, x⟫ ‖x‖ =
      ∫⁻ p : ℝ × EuclideanSpace ℝ (Fin m), g p.1 √(p.1 ^ 2 + ‖p.2‖ ^ 2) := by
  have hT : MeasurePreserving (Prod.map id (WithLp.toLp 2) ∘
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0 ∘ WithLp.ofLp ∘ b.repr)
      volume volume :=
    ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin m))).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).comp
        ((PiLp.volume_preserving_ofLp (Fin (m + 1))).comp b.measurePreserving_repr))
  rw [← hT.lintegral_comp (f := fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
    g p.1 √(p.1 ^ 2 + ‖p.2‖ ^ 2)) (by fun_prop)]
  refine lintegral_congr fun x ↦ ?_
  have hx : ‖x‖ ^ 2 = ⟪b 0, x⟫ ^ 2 + ∑ j : Fin m, ⟪b j.succ, x⟫ ^ 2 := by
    rw [← b.repr.norm_map, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    simp only [b.repr_apply_apply]
  simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply, Prod.map_fst,
    Prod.map_snd, id, Fin.insertNthEquiv_symm_apply, EuclideanSpace.real_norm_sq_eq,
    Fin.removeNth, Fin.succAbove_zero, b.repr_apply_apply]
  rw [← hx, Real.sqrt_sq (norm_nonneg x)]

/-- Polar coordinates in `ℝᵐ` followed by planar polar coordinates `(t, s) = (r cos θ, r sin θ)`:
`∫⁻_{ℝ × ℝᵐ} g(t, √(t² + ‖y‖²)) = |Sᵐ⁻¹| ∫⁻_{r > 0, |θ| < π} rᵐ 1_{(0,π)}(θ) sinᵐ⁻¹ θ
g(r cos θ, r)`. -/
private theorem lintegral_prod_euclideanSpace_eq {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℝ → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    ∫⁻ p : ℝ × EuclideanSpace ℝ (Fin m), g p.1 √(p.1 ^ 2 + ‖p.2‖ ^ 2) =
      (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere univ *
        ∫⁻ q in polarCoord.target, ENNReal.ofReal (q.1 ^ m) *
          (Ioo 0 π).indicator (fun θ ↦ ENNReal.ofReal (sin θ ^ (m - 1))) q.2 *
            g (q.1 * cos q.2) q.1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  set H : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (p.2 ^ (m - 1)) * g p.1 √(p.1 ^ 2 + p.2 ^ 2)
  have hH : Measurable H := by fun_prop
  have hinner : ∀ t : ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin m), g t √(t ^ 2 + ‖y‖ ^ 2) =
      (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere univ *
        ∫⁻ s in Ioi (0 : ℝ), H (t, s) := fun t ↦ by
    rw [lintegral_fun_norm_eq_toSphere_mul volume (f := fun s ↦ g t √(t ^ 2 + s ^ 2))
      (by fun_prop), finrank_euclideanSpace_fin]
  have hprod : (volume : Measure ℝ).prod (volume.restrict (Ioi 0)) =
      (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioi 0) := by
    rw [volume_eq_prod, ← prod_restrict, restrict_univ]
  rw [volume_eq_prod, lintegral_prod _ (by fun_prop), lintegral_congr hinner,
    lintegral_const_mul _ hH.lintegral_prod_right', ← lintegral_prod _ ?_, hprod,
    ← lintegral_indicator (MeasurableSet.univ.prod measurableSet_Ioi),
    ← lintegral_comp_polarCoord_symm]
  · congr 1
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun q hq ↦ ?_
    obtain ⟨hr, hθ⟩ := hq
    have hr : 0 < q.1 := hr
    simp only [polarCoord_symm_apply, smul_eq_mul]
    by_cases h : q.2 ∈ Ioo 0 π
    · have hs : 0 < q.1 * sin q.2 := mul_pos hr (sin_pos_of_pos_of_lt_pi h.1 h.2)
      have hsq : √((q.1 * cos q.2) ^ 2 + (q.1 * sin q.2) ^ 2) = q.1 := by
        rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hr.le]
      rw [indicator_of_mem (s := univ ×ˢ Ioi 0) (mk_mem_prod (mem_univ _) hs),
        indicator_of_mem h]
      simp only [H, hsq]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity), mul_pow,
        ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
    · have hs : q.1 * sin q.2 ∉ Ioi 0 := by
        refine not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hr.le ?_)
        refine sin_nonpos_of_nonpos_of_neg_pi_le ?_ hθ.1.le
        by_contra h'
        exact h ⟨lt_of_not_ge h', hθ.2⟩
      rw [indicator_of_notMem (fun h' ↦ hs (mem_prod.1 h').2), indicator_of_notMem h]
      simp
  · exact (hH.comp measurable_id).aemeasurable

/-- The zonal formula for the first vector of an orthonormal basis indexed by `Fin (m + 1)`. -/
private theorem lintegral_toSphere_comp_inner_basis {m : ℕ} (hm : 1 ≤ m)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ E) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ σ : sphere (0 : E) 1, F ⟪b 0, σ⟫ ∂(volume : Measure E).toSphere =
      (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere univ *
        ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ ^ (m - 1)) * F (cos θ) := by
  have hE : finrank ℝ E = m + 1 := by rw [finrank_eq_card_basis b.toBasis, Fintype.card_fin]
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  -- the test function `g(t, r) = 1_{r < 1} F(t / r)`, evaluated at `(⟪b₀, x⟫, ‖x‖)`
  set g : ℝ → ℝ → ℝ≥0∞ := fun t r ↦ (Iio (1 : ℝ)).indicator 1 r * F (t / r)
  have hg : Measurable (Function.uncurry g) :=
    ((measurable_one.indicator measurableSet_Iio).comp measurable_snd).mul
      (hF.comp (measurable_fst.div measurable_snd))
  have ha : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ m) * (Iio (1 : ℝ)).indicator 1 r :=
    (by fun_prop : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ m)).mul
      (measurable_one.indicator measurableSet_Iio)
  -- polar coordinates in `E`
  have h1 : ∫⁻ x : E, g ⟪b 0, x⟫ ‖x‖ =
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m) * (Iio (1 : ℝ)).indicator 1 r) *
        ∫⁻ σ : sphere (0 : E) 1, F ⟪b 0, σ⟫ ∂(volume : Measure E).toSphere := by
    rw [lintegral_eq_lintegral_Ioi_lintegral_toSphere volume (f := fun x ↦ g ⟪b 0, x⟫ ‖x‖)
      (hg.comp ((continuous_const.inner continuous_id).measurable.prodMk measurable_norm)), hE,
      Nat.add_sub_cancel,
      ← lintegral_mul_const _ ha]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    simp only [g, inner_smul_right, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg hr.le, mul_div_cancel_left₀ _ hr.ne']
    rw [lintegral_const_mul _ (f := fun σ : sphere (0 : E) 1 ↦ F ⟪b 0, σ⟫)
      (hF.comp (continuous_const.inner continuous_subtypeVal).measurable), mul_assoc]
  -- splitting `E ≅ ℝ × ℝᵐ` and planar polar coordinates
  have h2 : ∫⁻ x : E, g ⟪b 0, x⟫ ‖x‖ =
      (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere univ *
        ((∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m) * (Iio (1 : ℝ)).indicator 1 r) *
          ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ ^ (m - 1)) * F (cos θ)) := by
    rw [lintegral_inner_basis_norm b hg, lintegral_prod_euclideanSpace_eq hm hg]
    congr 1
    have hsplit : ∀ q ∈ polarCoord.target, ENNReal.ofReal (q.1 ^ m) *
        (Ioo 0 π).indicator (fun θ ↦ ENNReal.ofReal (sin θ ^ (m - 1))) q.2 *
          g (q.1 * cos q.2) q.1 =
        (ENNReal.ofReal (q.1 ^ m) * (Iio (1 : ℝ)).indicator 1 q.1) *
          (Ioo 0 π).indicator (fun θ ↦ ENNReal.ofReal (sin θ ^ (m - 1)) * F (cos θ)) q.2 := by
      rintro q ⟨hr, -⟩
      have hr : 0 < q.1 := hr
      simp only [g, mul_div_cancel_left₀ _ hr.ne']
      by_cases h : q.2 ∈ Ioo 0 π
      · rw [indicator_of_mem h, indicator_of_mem h]; ring
      · rw [indicator_of_notMem h, indicator_of_notMem h]; ring
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hsplit, polarCoord_target,
      volume_eq_prod, ← prod_restrict]
    have hb : Measurable fun θ ↦ ENNReal.ofReal (sin θ ^ (m - 1)) * F (cos θ) := by fun_prop
    refine (lintegral_prod_mul ha.aemeasurable
      (hb.indicator measurableSet_Ioo).aemeasurable).trans ?_
    rw [lintegral_indicator measurableSet_Ioo, restrict_restrict measurableSet_Ioo,
      inter_eq_left.2 (Ioo_subset_Ioo (by linarith [pi_pos]) le_rfl)]
  -- the radial factor is `1 / (m + 1) ∈ (0, ∞)`
  have hc : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m) * (Iio (1 : ℝ)).indicator 1 r =
      ENNReal.ofReal (1 / (m + 1)) := by
    have hind : (fun r : Ioi (0 : ℝ) ↦ (Iio (1 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) r) =
        (Iio (⟨1, mem_Ioi.2 one_pos⟩ : Ioi (0 : ℝ))).indicator 1 := by
      ext r
      simp only [indicator_apply, mem_Iio, ← Subtype.coe_lt_coe, Pi.one_apply]
    rw [← lintegral_volumeIoiPow m (measurable_one.indicator measurableSet_Iio), hind,
      lintegral_indicator_one measurableSet_Iio, volumeIoiPow_apply_Iio, one_pow]
  rw [h1, mul_left_comm, hc] at h2
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_ne_zero_iff.2 (by positivity))
    ENNReal.ofReal_ne_top).1 h2

/-- **Zonal formula**: for `n = dim E ≥ 2`, a unit vector `e` and measurable `F`,
`∫_{S^{n−1}} F(⟪e, σ⟫) dσ = |S^{n−2}| ∫_0^π F(cos θ) sinⁿ⁻² θ dθ`, where
`|S^{n−2}| = UnitSphereArea.unitSphereArea (n − 1)` is the area of the unit sphere of `ℝⁿ⁻¹`. -/
theorem lintegral_toSphere_comp_inner (hn : 2 ≤ finrank ℝ E) {e : E} (he : ‖e‖ = 1)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ σ : sphere (0 : E) 1, F ⟪e, σ⟫ ∂(volume : Measure E).toSphere =
      ENNReal.ofReal (UnitSphereArea.unitSphereArea (finrank ℝ E - 1)) *
        ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ ^ (finrank ℝ E - 2)) * F (cos θ) := by
  set m := finrank ℝ E - 1
  have hm : finrank ℝ E = m + 1 := by omega
  set b := (stdOrthonormalBasis ℝ E).reindex (finCongr hm)
  rw [lintegral_toSphere_comp_inner_of_norm_eq (l := b 0) (by rw [he, b.orthonormal.1 0]) F,
    lintegral_toSphere_comp_inner_basis (by omega) b hF, UnitSphereArea.unitSphereArea,
    ENNReal.ofReal_toReal (measure_ne_top _ _), show m - 1 = finrank ℝ E - 2 by omega]

/-- **Zonal formula**, push-forward form: for `n = dim E ≥ 2` and a unit vector `e`, the image of
`σ` under `σ ↦ ⟪e, σ⟫` is `|S^{n−2}|` times the image of `sinⁿ⁻² θ dθ` on `(0, π)` under `cos`. -/
theorem map_toSphere_inner (hn : 2 ≤ finrank ℝ E) {e : E} (he : ‖e‖ = 1) :
    (volume : Measure E).toSphere.map (fun σ : sphere (0 : E) 1 ↦ ⟪e, (σ : E)⟫) =
      ENNReal.ofReal (UnitSphereArea.unitSphereArea (finrank ℝ E - 1)) •
        ((volume.restrict (Ioo 0 π)).withDensity
          fun θ ↦ ENNReal.ofReal (sin θ ^ (finrank ℝ E - 2))).map cos := by
  have hmeas : Measurable fun σ : sphere (0 : E) 1 ↦ ⟪e, (σ : E)⟫ :=
    (continuous_const.inner continuous_subtypeVal).measurable
  ext s hs
  rw [map_apply hmeas hs, smul_apply, map_apply measurable_cos hs,
    withDensity_apply _ (measurable_cos hs), smul_eq_mul, ← lintegral_indicator_one (hmeas hs),
    ← lintegral_indicator (measurable_cos hs)]
  convert lintegral_toSphere_comp_inner hn he
    ((measurable_one.indicator hs : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)))) using 2
  · ext σ
    by_cases h : ⟪e, (σ : E)⟫ ∈ s <;> simp [h]
  · refine lintegral_congr fun θ ↦ ?_
    by_cases h : cos θ ∈ s <;> simp [h]

/-- **Zonal formula**, Bochner form: for `n = dim E ≥ 2`, a unit vector `e` and strongly
measurable `F`, `∫_{S^{n−1}} F(⟪e, σ⟫) dσ = |S^{n−2}| ∫_0^π sinⁿ⁻² θ F(cos θ) dθ`. -/
theorem integral_toSphere_comp_inner (hn : 2 ≤ finrank ℝ E) {e : E} (he : ‖e‖ = 1)
    {F : ℝ → G} (hF : StronglyMeasurable F) :
    ∫ σ : sphere (0 : E) 1, F ⟪e, σ⟫ ∂(volume : Measure E).toSphere =
      UnitSphereArea.unitSphereArea (finrank ℝ E - 1) •
        ∫ θ in 0..π, sin θ ^ (finrank ℝ E - 2) • F (cos θ) := by
  have hmeas : Measurable fun σ : sphere (0 : E) 1 ↦ ⟪e, (σ : E)⟫ :=
    (continuous_const.inner continuous_subtypeVal).measurable
  rw [← integral_map hmeas.aemeasurable hF.aestronglyMeasurable, map_toSphere_inner hn he,
    integral_smul_measure, integral_map measurable_cos.aemeasurable hF.aestronglyMeasurable,
    ENNReal.toReal_ofReal (UnitSphereArea.unitSphereArea_nonneg _),
    intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo]
  congr 1
  refine (integral_withDensity_eq_integral_smul (f := fun θ ↦ (sin θ ^ (finrank ℝ E - 2)).toNNReal)
    (by fun_prop) _).trans (setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_)
  rw [NNReal.smul_def, Real.coe_toNNReal _
    (pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le) _)]

end PDEResLib
