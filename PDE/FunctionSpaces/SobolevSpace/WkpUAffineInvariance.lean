import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Determinant
import PDE.FunctionSpaces.SobolevSpace.SobolevExtensionBall

/-!
# Affine invariance of the Sobolev classes `W^{k,p}(U)`

For `x₀ : ℝᵈ` and `r : Fin d → ℝ` with all `rᵢ > 0`, let `A x = x₀ + (rᵢ xᵢ)ᵢ` be the diagonal
affine map (`Sobolev.Affine.affMap x₀ r`; the isotropic dilation `x ↦ x₀ + R • x` is the case
`r = fun _ ↦ R`, `Sobolev.Affine.affMap_const`). For an open set `U` and `V = A⁻¹(U)` the pullback
`u ↦ u ∘ A` maps

* `L¹_loc(U) → L¹_loc(V)` (`Sobolev.Affine.pullbackClass`),
* `W^{k,p}(U) → W^{k,p}(V)` (`Sobolev.Affine.pullback`), with weak derivatives
  `D^s(u ∘ A) = (∏ⱼ r_{sⱼ}) (D^s u) ∘ A` (`Sobolev.Affine.weakDeriv_pullback_ae`),
* norms: `‖g ∘ A‖_{L^p(V)} = (∏ᵢ rᵢ)^{-1/p} ‖g‖_{L^p(U)}` (`Sobolev.Affine.eLpNorm_comp_affMap`),
  componentwise `Sobolev.Affine.derivELpNorm_pullback`, and the operator bound
  `‖u ∘ A‖_{W^{k,p}(V)} ≤ (max 1 ‖r‖)^k (∏ᵢ rᵢ)^{-1/p} ‖u‖_{W^{k,p}(U)}`
  (`Sobolev.Affine.norm_pullback_le`),
* `W₀^{k,p}(U) → W₀^{k,p}(V)` (`Sobolev.Affine.pullback_mem_WkpU0`), since test functions pull
  back to test functions (`Sobolev.Affine.comp_affMap_mem_Cc_inftyU`).

The inverse map `A⁻¹ y = ((yᵢ − x₀ᵢ)/rᵢ)ᵢ` is again of the same form
(`Sobolev.Affine.affInv_eq_affMap`, `Sobolev.Affine.preimage_affInv`), so every statement transports
in both directions. The basic tool is the Jacobian identity
`A_* (vol|_V) = (∏ᵢ rᵢ)⁻¹ · vol|_U` (`Sobolev.Affine.map_affMap_muU`).
-/

open MeasureTheory ENNReal Filter Topology Set

namespace Sobolev.Affine

variable {d : ℕ+}

/-! ## The affine maps -/

/-- The diagonal linear map `x ↦ (rᵢ xᵢ)ᵢ`. -/
noncomputable def affLin (r : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ r i • ContinuousLinearMap.proj i

@[simp] theorem affLin_apply (r x : Fin d → ℝ) (i : Fin d) : affLin r x i = r i * x i := by
  simp [affLin]

theorem affLin_single (r : Fin d → ℝ) (i : Fin d) :
    affLin r (Pi.single i 1) = r i • Pi.single i 1 := by
  funext j
  simp only [affLin_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h <;> simp [h]

theorem affLin_toLinearMap (r : Fin d → ℝ) :
    ((affLin r : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
      = Matrix.toLin' (Matrix.diagonal r) := by
  apply LinearMap.ext
  intro x
  funext i
  simp [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]

theorem det_affLin (r : Fin d → ℝ) :
    LinearMap.det ((affLin r : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
      = ∏ i, r i := by
  rw [affLin_toLinearMap, Matrix.toLin'_apply', Matrix.det_mulVecLin, Matrix.det_diagonal]

/-- The diagonal affine map `A x = x₀ + (rᵢ xᵢ)ᵢ`. -/
noncomputable def affMap (x₀ r : Fin d → ℝ) (x : Fin d → ℝ) : Fin d → ℝ := x₀ + affLin r x

theorem affMap_apply (x₀ r x : Fin d → ℝ) (i : Fin d) : affMap x₀ r x i = x₀ i + r i * x i := by
  simp [affMap]

/-- The isotropic case: `affMap x₀ (fun _ ↦ R) x = x₀ + R • x`. -/
theorem affMap_const (x₀ : Fin d → ℝ) (R : ℝ) (x : Fin d → ℝ) :
    affMap x₀ (fun _ ↦ R) x = x₀ + R • x := by
  funext i; simp [affMap_apply]

/-- The inverse affine map `A⁻¹ y = ((yᵢ − x₀ᵢ)/rᵢ)ᵢ`. -/
noncomputable def affInv (x₀ r : Fin d → ℝ) (y : Fin d → ℝ) : Fin d → ℝ :=
  affLin (fun i ↦ (r i)⁻¹) (y - x₀)

theorem affInv_apply (x₀ r y : Fin d → ℝ) (i : Fin d) :
    affInv x₀ r y i = (r i)⁻¹ * (y i - x₀ i) := by
  simp [affInv]

theorem affInv_affMap {x₀ r : Fin d → ℝ} (hr : ∀ i, r i ≠ 0) (x : Fin d → ℝ) :
    affInv x₀ r (affMap x₀ r x) = x := by
  funext i
  rw [affInv_apply, affMap_apply, add_sub_cancel_left, inv_mul_cancel_left₀ (hr i)]

theorem affMap_affInv {x₀ r : Fin d → ℝ} (hr : ∀ i, r i ≠ 0) (y : Fin d → ℝ) :
    affMap x₀ r (affInv x₀ r y) = y := by
  funext i
  rw [affMap_apply, affInv_apply, mul_inv_cancel_left₀ (hr i)]
  ring

/-- `A⁻¹` is itself a diagonal affine map. -/
theorem affInv_eq_affMap (x₀ r : Fin d → ℝ) :
    affInv x₀ r = affMap (affInv x₀ r 0) (fun i ↦ (r i)⁻¹) := by
  funext y i
  rw [affInv_apply, affMap_apply, affInv_apply, Pi.zero_apply]
  ring

theorem continuous_affMap (x₀ r : Fin d → ℝ) : Continuous (affMap x₀ r) :=
  continuous_const.add (affLin r).continuous

theorem continuous_affInv (x₀ r : Fin d → ℝ) : Continuous (affInv x₀ r) :=
  (affLin _).continuous.comp (continuous_id.sub continuous_const)

theorem contDiff_affMap (x₀ r : Fin d → ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (affMap x₀ r) :=
  contDiff_const.add (affLin r).contDiff

theorem contDiff_affInv (x₀ r : Fin d → ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (affInv x₀ r) :=
  (affLin _).contDiff.comp (contDiff_id.sub contDiff_const)

theorem measurable_affMap (x₀ r : Fin d → ℝ) : Measurable (affMap x₀ r) :=
  (continuous_affMap x₀ r).measurable

theorem injective_affMap {x₀ r : Fin d → ℝ} (hr : ∀ i, r i ≠ 0) :
    Function.Injective (affMap x₀ r) :=
  Function.LeftInverse.injective (affInv_affMap hr)

/-- `A` as a homeomorphism of `ℝᵈ`. -/
noncomputable def affHomeo (x₀ : Fin d → ℝ) {r : Fin d → ℝ} (hr : ∀ i, r i ≠ 0) :
    (Fin d → ℝ) ≃ₜ (Fin d → ℝ) where
  toFun := affMap x₀ r
  invFun := affInv x₀ r
  left_inv := affInv_affMap hr
  right_inv := affMap_affInv hr
  continuous_toFun := continuous_affMap x₀ r
  continuous_invFun := continuous_affInv x₀ r

theorem affHomeo_apply (x₀ : Fin d → ℝ) {r : Fin d → ℝ} (hr : ∀ i, r i ≠ 0) (x : Fin d → ℝ) :
    affHomeo x₀ hr x = affMap x₀ r x := rfl

theorem affHomeo_symm_apply (x₀ : Fin d → ℝ) {r : Fin d → ℝ} (hr : ∀ i, r i ≠ 0) (y : Fin d → ℝ) :
    (affHomeo x₀ hr).symm y = affInv x₀ r y := rfl

theorem isOpen_preimage_affMap (x₀ r : Fin d → ℝ) {U : Set (Fin d → ℝ)} (hU : IsOpen U) :
    IsOpen (affMap x₀ r ⁻¹' U) :=
  hU.preimage (continuous_affMap x₀ r)

/-- `A⁻¹` maps `V = A⁻¹(U)` back onto `U`: `(A⁻¹)⁻¹(V) = U`. -/
theorem preimage_affInv {x₀ r : Fin d → ℝ} (hr : ∀ i, r i ≠ 0) {U V : Set (Fin d → ℝ)}
    (hVeq : affMap x₀ r ⁻¹' U = V) : affInv x₀ r ⁻¹' V = U := by
  rw [← hVeq]
  ext y
  simp [affMap_affInv hr]

theorem prod_pos_of_pos {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) : 0 < ∏ i, r i :=
  Finset.prod_pos fun i _ ↦ hr i

/-! ## The Jacobian identity -/

/-- `A_* vol = (∏ᵢ rᵢ)⁻¹ • vol`. -/
theorem map_affMap_volume (x₀ : Fin d → ℝ) {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) :
    Measure.map (affMap x₀ r) (volume : Measure (Fin d → ℝ))
      = ENNReal.ofReal (∏ i, r i)⁻¹ • volume := by
  haveI : (volume : Measure (Fin d → ℝ)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi (Fin d)
  have hprod : 0 < ∏ i, r i := prod_pos_of_pos hr
  have hdet : LinearMap.det
      ((affLin r : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ≠ 0 := by
    rw [det_affLin]; exact hprod.ne'
  have h1 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin d → ℝ)) hdet
  have h2 : affMap x₀ r = (fun y : Fin d → ℝ ↦ x₀ + y) ∘
      ⇑((affLin r : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) := rfl
  have hmeas : Measurable
      ⇑((affLin r : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) :=
    (affLin r).continuous.measurable
  rw [h2, ← Measure.map_map (measurable_const_add x₀) hmeas, h1,
    Measure.map_smul _ (measurable_const_add x₀).aemeasurable, map_add_left_eq_self, det_affLin, abs_of_pos (inv_pos.mpr hprod)]

/-- `A_* (vol|_V) = (∏ᵢ rᵢ)⁻¹ • vol|_U` for `V = A⁻¹(U)`. -/
theorem map_affMap_muU (x₀ : Fin d → ℝ) {r : Fin d → ℝ} (hr : ∀ i, 0 < r i)
    {U V : Set (Fin d → ℝ)} (hU : MeasurableSet U) (hVeq : affMap x₀ r ⁻¹' U = V) :
    Measure.map (affMap x₀ r) (μU d V) = ENNReal.ofReal (∏ i, r i)⁻¹ • μU d U := by
  simp only [μU]
  rw [← hVeq, ← Measure.restrict_map (measurable_affMap x₀ r) hU, map_affMap_volume x₀ hr,
    Measure.restrict_smul]

theorem ofReal_prod_inv_ne_zero {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) :
    ENNReal.ofReal (∏ i, r i)⁻¹ ≠ 0 := by
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  exact inv_pos.mpr (prod_pos_of_pos hr)

/-! ## Transport of a.e. statements, measurability, `L^p` norms and integrals -/

variable {x₀ r : Fin d → ℝ} {U V : Set (Fin d → ℝ)}

theorem ae_comp_affMap (hr : ∀ i, 0 < r i) (hU : MeasurableSet U)
    (hVeq : affMap x₀ r ⁻¹' U = V) {P : (Fin d → ℝ) → Prop} (h : ∀ᵐ y ∂(μU d U), P y) :
    ∀ᵐ x ∂(μU d V), P (affMap x₀ r x) := by
  refine ae_of_ae_map (measurable_affMap x₀ r).aemeasurable ?_
  rw [map_affMap_muU x₀ hr hU hVeq]
  exact Measure.ae_smul_measure h _

theorem aestronglyMeasurable_map (hr : ∀ i, 0 < r i) (hU : MeasurableSet U)
    (hVeq : affMap x₀ r ⁻¹' U = V) {g : (Fin d → ℝ) → ℝ} (hg : AEStronglyMeasurable g (μU d U)) :
    AEStronglyMeasurable g (Measure.map (affMap x₀ r) (μU d V)) := by
  rw [map_affMap_muU x₀ hr hU hVeq]
  exact hg.smul_measure _

theorem aestronglyMeasurable_comp_affMap (hr : ∀ i, 0 < r i) (hU : MeasurableSet U)
    (hVeq : affMap x₀ r ⁻¹' U = V) {g : (Fin d → ℝ) → ℝ} (hg : AEStronglyMeasurable g (μU d U)) :
    AEStronglyMeasurable (g ∘ affMap x₀ r) (μU d V) :=
  (aestronglyMeasurable_map hr hU hVeq hg).comp_aemeasurable
    (measurable_affMap x₀ r).aemeasurable

/-- **`L^p` scaling**: `‖g ∘ A‖_{L^p(V)} = (∏ᵢ rᵢ)^{-1/p} ‖g‖_{L^p(U)}`. -/
theorem eLpNorm_comp_affMap (hr : ∀ i, 0 < r i) (hU : MeasurableSet U)
    (hVeq : affMap x₀ r ⁻¹' U = V) {g : (Fin d → ℝ) → ℝ} (hg : AEStronglyMeasurable g (μU d U))
    (p : ℝ≥0∞) :
    eLpNorm (g ∘ affMap x₀ r) p (μU d V)
      = ENNReal.ofReal (∏ i, r i)⁻¹ ^ (1 / p).toReal * eLpNorm g p (μU d U) := by
  rw [← eLpNorm_map_measure (aestronglyMeasurable_map hr hU hVeq hg)
    (measurable_affMap x₀ r).aemeasurable, map_affMap_muU x₀ hr hU hVeq,
    eLpNorm_smul_measure_of_ne_zero (ofReal_prod_inv_ne_zero hr), smul_eq_mul]

theorem memLp_comp_affMap (hr : ∀ i, 0 < r i) (hU : MeasurableSet U)
    (hVeq : affMap x₀ r ⁻¹' U = V) {g : (Fin d → ℝ) → ℝ} {p : ℝ≥0∞} (hg : MemLp g p (μU d U)) :
    MemLp (g ∘ affMap x₀ r) p (μU d V) := by
  have hg' : MemLp g p (Measure.map (affMap x₀ r) (μU d V)) := by
    rw [map_affMap_muU x₀ hr hU hVeq]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  exact hg'.comp_of_map (measurable_affMap x₀ r).aemeasurable

/-- **Change of variables**: `∫_V g(Ax) dx = (∏ᵢ rᵢ)⁻¹ ∫_U g(y) dy`. -/
theorem integral_comp_affMap (hr : ∀ i, 0 < r i) (hU : MeasurableSet U)
    (hVeq : affMap x₀ r ⁻¹' U = V) {g : (Fin d → ℝ) → ℝ} (hg : AEStronglyMeasurable g (μU d U)) :
    ∫ x, g (affMap x₀ r x) ∂(μU d V) = (∏ i, r i)⁻¹ * ∫ y, g y ∂(μU d U) := by
  rw [← integral_map (measurable_affMap x₀ r).aemeasurable (aestronglyMeasurable_map hr hU hVeq hg),
    map_affMap_muU x₀ hr hU hVeq, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (prod_pos_of_pos hr).le)]

/-- `|V| = (∏ᵢ rᵢ)⁻¹ |U|`. -/
theorem measure_univ_muU_eq (hr : ∀ i, 0 < r i) (hU : MeasurableSet U)
    (hVeq : affMap x₀ r ⁻¹' U = V) :
    μU d V univ = ENNReal.ofReal (∏ i, r i)⁻¹ * μU d U univ := by
  have h := congrArg (fun μ : Measure (Fin d → ℝ) ↦ μ univ) (map_affMap_muU x₀ hr hU hVeq)
  simp only [Measure.map_apply (measurable_affMap x₀ r) MeasurableSet.univ, preimage_univ,
    smul_apply, smul_eq_mul] at h
  exact h

/-- **Averages are affine invariant**: `⨍_V g ∘ A = ⨍_U g`. -/
theorem average_comp_affMap (hr : ∀ i, 0 < r i) (hU : MeasurableSet U)
    (hVeq : affMap x₀ r ⁻¹' U = V) {g : (Fin d → ℝ) → ℝ} (hg : AEStronglyMeasurable g (μU d U)) :
    ⨍ x, g (affMap x₀ r x) ∂(μU d V) = ⨍ y, g y ∂(μU d U) := by
  rw [average_eq, average_eq, integral_comp_affMap hr hU hVeq hg, smul_eq_mul, smul_eq_mul,
    measureReal_def, measureReal_def, measure_univ_muU_eq hr hU hVeq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (prod_pos_of_pos hr).le)]
  have hprod : (∏ i, r i) ≠ 0 := (prod_pos_of_pos hr).ne'
  rw [mul_inv, inv_inv]
  field_simp

/-! ## Transport in the inverse direction -/

theorem inv_pos_of_pos {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) : ∀ i, 0 < (r i)⁻¹ :=
  fun i ↦ inv_pos.mpr (hr i)

theorem preimage_affInv' (hr : ∀ i, 0 < r i) (hVeq : affMap x₀ r ⁻¹' U = V) :
    affMap (affInv x₀ r 0) (fun i ↦ (r i)⁻¹) ⁻¹' V = U := by
  rw [← affInv_eq_affMap]
  exact preimage_affInv (fun i ↦ (hr i).ne') hVeq

theorem memLp_comp_affInv (hr : ∀ i, 0 < r i) (hV : MeasurableSet V)
    (hVeq : affMap x₀ r ⁻¹' U = V) {g : (Fin d → ℝ) → ℝ} {p : ℝ≥0∞} (hg : MemLp g p (μU d V)) :
    MemLp (g ∘ affInv x₀ r) p (μU d U) := by
  rw [affInv_eq_affMap]
  exact memLp_comp_affMap (inv_pos_of_pos hr) hV (preimage_affInv' hr hVeq) hg

theorem aestronglyMeasurable_comp_affInv (hr : ∀ i, 0 < r i) (hV : MeasurableSet V)
    (hVeq : affMap x₀ r ⁻¹' U = V) {g : (Fin d → ℝ) → ℝ}
    (hg : AEStronglyMeasurable g (μU d V)) :
    AEStronglyMeasurable (g ∘ affInv x₀ r) (μU d U) := by
  rw [affInv_eq_affMap]
  exact aestronglyMeasurable_comp_affMap (inv_pos_of_pos hr) hV (preimage_affInv' hr hVeq) hg

/-! ## Pullback of `L¹_loc` classes -/

/-- The pullback `f ∘ A ∈ L¹_loc(V)` of `f ∈ L¹_loc(U)`, `V = A⁻¹(U)`. -/
noncomputable def pullbackClass (hr : ∀ i, 0 < r i) (hU : IsOpen U)
    (hVeq : affMap x₀ r ⁻¹' U = V) (f : Lp_locU d 1 U) : Lp_locU d 1 V :=
  ⟨AEEqFun.mk ((f : (Fin d → ℝ) → ℝ) ∘ affMap x₀ r)
      (aestronglyMeasurable_comp_affMap hr hU.measurableSet hVeq
        (f : (Fin d → ℝ) →ₘ[μU d U] ℝ).aestronglyMeasurable), by
    intro C hC hCV
    have hAC : IsCompact (affMap x₀ r '' C) := hC.image (continuous_affMap x₀ r)
    have hACU : affMap x₀ r '' C ⊆ U := by
      rw [image_subset_iff, hVeq]; exact hCV
    have hpre : affMap x₀ r ⁻¹' (affMap x₀ r '' C) = C :=
      preimage_image_eq C (injective_affMap fun i ↦ (hr i).ne')
    have h1 : MemLp ((f : (Fin d → ℝ) → ℝ) ∘ affMap x₀ r) 1 (μU d C) :=
      memLp_comp_affMap hr hAC.isClosed.measurableSet hpre (f.2 _ hAC hACU)
    refine (memLp_congr_ae ?_).mpr h1
    exact ae_mono (Measure.restrict_mono hCV le_rfl) (AEEqFun.coeFn_mk _ _)⟩

theorem pullbackClass_coe (hr : ∀ i, 0 < r i) (hU : IsOpen U)
    (hVeq : affMap x₀ r ⁻¹' U = V) (f : Lp_locU d 1 U) :
    ((pullbackClass hr hU hVeq f : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] (f : (Fin d → ℝ) → ℝ) ∘ affMap x₀ r :=
  AEEqFun.coeFn_mk _ _

theorem pullbackClass_sub (hr : ∀ i, 0 < r i) (hU : IsOpen U)
    (hVeq : affMap x₀ r ⁻¹' U = V) (f g : Lp_locU d 1 U) :
    pullbackClass hr hU hVeq (f - g) = pullbackClass hr hU hVeq f - pullbackClass hr hU hVeq g := by
  apply Subtype.ext
  apply AEEqFun.ext
  have h1 : (((f - g : Lp_locU d 1 U) : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] ((f : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
        - ((g : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) := AEEqFun.coeFn_sub _ _
  have h2 := ae_comp_affMap hr hU.measurableSet hVeq h1
  have h3 : (((pullbackClass hr hU hVeq f - pullbackClass hr hU hVeq g : Lp_locU d 1 V) :
        (Fin d → ℝ) →ₘ[μU d V] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] ((pullbackClass hr hU hVeq f : (Fin d → ℝ) →ₘ[μU d V] ℝ) : (Fin d → ℝ) → ℝ)
        - ((pullbackClass hr hU hVeq g : (Fin d → ℝ) →ₘ[μU d V] ℝ) : (Fin d → ℝ) → ℝ) :=
    AEEqFun.coeFn_sub _ _
  filter_upwards [pullbackClass_coe hr hU hVeq (f - g), h2, h3, pullbackClass_coe hr hU hVeq f,
    pullbackClass_coe hr hU hVeq g] with x hx1 hx2 hx3 hx4 hx5
  rw [hx1, hx3, Pi.sub_apply, hx4, hx5, Function.comp_apply, Function.comp_apply,
    Function.comp_apply, hx2, Pi.sub_apply]

/-! ## Test functions pull back to test functions -/

theorem comp_affMap_mem_Cc_inftyU (hr : ∀ i, 0 < r i) (hVeq : affMap x₀ r ⁻¹' U = V)
    {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) : φ ∘ affMap x₀ r ∈ Cc_inftyU d V := by
  have hr' : ∀ i, r i ≠ 0 := fun i ↦ (hr i).ne'
  refine ⟨hφ.1.comp_homeomorph (affHomeo x₀ hr'), ?_, hφ.2.2.comp (contDiff_affMap x₀ r)⟩
  intro x hx
  have hx' : x ∈ (affHomeo x₀ hr') ⁻¹' tsupport φ := by
    rw [tsupport, Homeomorph.preimage_closure, ← Function.support_comp_eq_preimage]
    exact hx
  rw [← hVeq]
  exact hφ.2.1 hx'

theorem comp_affInv_mem_Cc_inftyU (hr : ∀ i, 0 < r i) (hVeq : affMap x₀ r ⁻¹' U = V)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : ψ ∈ Cc_inftyU d V) : ψ ∘ affInv x₀ r ∈ Cc_inftyU d U := by
  have hr' : ∀ i, r i ≠ 0 := fun i ↦ (hr i).ne'
  refine ⟨hψ.1.comp_homeomorph (affHomeo x₀ hr').symm, ?_, hψ.2.2.comp (contDiff_affInv x₀ r)⟩
  intro y hy
  have hy' : y ∈ (affHomeo x₀ hr').symm ⁻¹' tsupport ψ := by
    rw [tsupport, Homeomorph.preimage_closure, ← Function.support_comp_eq_preimage]
    exact hy
  rw [← preimage_affInv hr' hVeq]
  exact hψ.2.1 hy'

/-! ## The chain rule for iterated derivatives along coordinate directions -/

/-- `∂ˢ(φ ∘ A)(x) = (∏ⱼ r_{sⱼ}) ∂ˢφ(Ax)` for the coordinate multi-index `s`. -/
theorem iteratedFDeriv_comp_affMap {n : ℕ} {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ n φ)
    (x : Fin d → ℝ) (s : Fin n → Fin d) :
    iteratedFDeriv ℝ n (φ ∘ affMap x₀ r) x (unitSeq s)
      = (∏ j, r (s j)) • iteratedFDeriv ℝ n φ (affMap x₀ r x) (unitSeq s) := by
  have hφ' : ContDiff ℝ n (fun z ↦ φ (x₀ + z)) := hφ.comp (contDiff_const.add contDiff_id)
  have h1 : φ ∘ affMap x₀ r = (fun z ↦ φ (x₀ + z)) ∘ (affLin r) := rfl
  rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right (affLin r) hφ' x le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  have h2 : (fun j ↦ affLin r (unitSeq s j)) = fun j ↦ r (s j) • unitSeq s j := by
    funext j; exact affLin_single r (s j)
  rw [h2, ContinuousMultilinearMap.map_smul_univ]
  rfl

/-! ## Weak derivatives pull back -/

/-- **Weak derivatives commute with affine pullback**: if `Df = D^s f` weakly on `U`, then
`(∏ⱼ r_{sⱼ}) Df ∘ A = D^s (f ∘ A)` weakly on `V = A⁻¹(U)`. -/
theorem isWeakMultiDerivU_pullbackClass (hr : ∀ i, 0 < r i) (hU : IsOpen U)
    (hVeq : affMap x₀ r ⁻¹' U = V) {n : ℕ} (s : Fin n → Fin d)
    {f Df : Lp_locU d 1 U} (h : IsWeakMultiDerivU U s f Df) :
    IsWeakMultiDerivU V s (pullbackClass hr hU hVeq f)
      ((∏ j, r (s j)) • pullbackClass hr hU hVeq Df) := by
  intro ψ hψ
  have hr' : ∀ i, r i ≠ 0 := fun i ↦ (hr i).ne'
  set c : ℝ := ∏ j, r (s j) with hc
  set φ : (Fin d → ℝ) → ℝ := ψ ∘ affInv x₀ r with hφdef
  have hφ : φ ∈ Cc_inftyU d U := comp_affInv_mem_Cc_inftyU hr hVeq hψ
  have hψeq : ψ = φ ∘ affMap x₀ r := by
    funext x; simp only [hφdef, Function.comp_apply, affInv_affMap hr']
  have hD : ∀ x, iteratedFDeriv ℝ n ψ x (unitSeq s)
      = c • iteratedFDeriv ℝ n φ (affMap x₀ r x) (unitSeq s) := by
    intro x
    conv_lhs => rw [hψeq]
    exact iteratedFDeriv_comp_affMap (hφ.2.2.of_le (WithTop.coe_le_coe.mpr le_top)) x s
  have hφc : Continuous fun y ↦ iteratedFDeriv ℝ n φ y (unitSeq s) :=
    (FderivCcinfty s hφ).2.2.continuous
  have hm1 : AEStronglyMeasurable
      (fun y ↦ (f : (Fin d → ℝ) → ℝ) y • iteratedFDeriv ℝ n φ y (unitSeq s)) (μU d U) :=
    (f : (Fin d → ℝ) →ₘ[μU d U] ℝ).aestronglyMeasurable.smul hφc.aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun y ↦ φ y • (Df : (Fin d → ℝ) → ℝ) y) (μU d U) :=
    hφ.2.2.continuous.aestronglyMeasurable.smul
      (Df : (Fin d → ℝ) →ₘ[μU d U] ℝ).aestronglyMeasurable
  have hL : ∫ x, ((pullbackClass hr hU hVeq f : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ) x •
        iteratedFDeriv ℝ n ψ x (unitSeq s) ∂(μU d V)
      = c * ((∏ i, r i)⁻¹ * ∫ y, (f : (Fin d → ℝ) → ℝ) y •
          iteratedFDeriv ℝ n φ y (unitSeq s) ∂(μU d U)) := by
    rw [← integral_comp_affMap hr hU.measurableSet hVeq hm1, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [pullbackClass_coe hr hU hVeq f] with x hx
    rw [hx, hD x]
    simp only [Function.comp_apply, smul_eq_mul]
    ring
  have hsm : (((c • pullbackClass hr hU hVeq Df : Lp_locU d 1 V) : (Fin d → ℝ) →ₘ[μU d V] ℝ) :
        (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] c • ((pullbackClass hr hU hVeq Df : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ) :=
    AEEqFun.coeFn_smul c _
  have hR : ∫ x, ψ x • (((c • pullbackClass hr hU hVeq Df : Lp_locU d 1 V) :
        (Fin d → ℝ) →ₘ[μU d V] ℝ) : (Fin d → ℝ) → ℝ) x ∂(μU d V)
      = c * ((∏ i, r i)⁻¹ * ∫ y, φ y • (Df : (Fin d → ℝ) → ℝ) y ∂(μU d U)) := by
    rw [← integral_comp_affMap hr hU.measurableSet hVeq hm2, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hsm, pullbackClass_coe hr hU hVeq Df] with x hx1 hx2
    rw [hx1, Pi.smul_apply, hx2]
    simp only [hφdef, Function.comp_apply, affInv_affMap hr', smul_eq_mul]
    ring
  rw [hL, hR, h φ hφ]
  simp only [smul_eq_mul]
  ring

/-! ## The pullback on `W^{k,p}` -/

/-- **Affine pullback** `u ↦ u ∘ A : W^{k,p}(U) → W^{k,p}(V)`, `V = A⁻¹(U)`. -/
noncomputable def pullback (hr : ∀ i, 0 < r i) (hU : IsOpen U) (hV : IsOpen V)
    (hVeq : affMap x₀ r ⁻¹' U = V) {k : ℕ} {p : ℝ≥0∞} (u : WkpU d k p U hU) :
    WkpU d k p V hV :=
  ⟨pullbackClass hr hU hVeq u.val, by
    refine ⟨?_, fun n hn s ↦ ?_⟩
    · exact (memLp_congr_ae (pullbackClass_coe hr hU hVeq u.val)).mpr
        (memLp_comp_affMap hr hU.measurableSet hVeq (WkpU.memLp u))
    · have hIs := isWeakMultiDerivU_pullbackClass hr hU hVeq s
        (WeakmultiderivU_spec U u.val s (WkpU.hasWeakDeriv u n hn s))
      refine ⟨⟨_, hIs⟩, ?_⟩
      have huniq := WeakmultiderivU_unique hV s (pullbackClass hr hU hVeq u.val) ⟨_, hIs⟩ _ hIs
      refine (memLp_congr_ae huniq).mpr ?_
      have hsm : ((((∏ j, r (s j)) • pullbackClass hr hU hVeq
            (WeakmultiderivU U u.val s (WkpU.hasWeakDeriv u n hn s)) : Lp_locU d 1 V) :
            (Fin d → ℝ) →ₘ[μU d V] ℝ) : (Fin d → ℝ) → ℝ)
          =ᵐ[μU d V] (∏ j, r (s j)) • ((pullbackClass hr hU hVeq
            (WeakmultiderivU U u.val s (WkpU.hasWeakDeriv u n hn s)) : Lp_locU d 1 V) :
            (Fin d → ℝ) → ℝ) :=
        AEEqFun.coeFn_smul _ _
      refine (memLp_congr_ae hsm).mpr ?_
      exact ((memLp_congr_ae (pullbackClass_coe hr hU hVeq _)).mpr
        (memLp_comp_affMap hr hU.measurableSet hVeq (WkpU.weakDeriv_memLp u n hn s))).const_smul _⟩

variable {k : ℕ} {p : ℝ≥0∞}

theorem pullback_coe (hr : ∀ i, 0 < r i) (hU : IsOpen U) (hV : IsOpen V)
    (hVeq : affMap x₀ r ⁻¹' U = V) (u : WkpU d k p U hU) :
    ⇑(pullback hr hU hV hVeq u) =ᵐ[μU d V] (⇑u : (Fin d → ℝ) → ℝ) ∘ affMap x₀ r :=
  pullbackClass_coe hr hU hVeq u.val

theorem pullback_coe' (hr : ∀ i, 0 < r i) (hU : IsOpen U) (hV : IsOpen V)
    (hVeq : affMap x₀ r ⁻¹' U = V) (u : WkpU d k p U hU) :
    ⇑(pullback hr hU hV hVeq u) =ᵐ[μU d V] fun x ↦ u (affMap x₀ r x) :=
  pullbackClass_coe hr hU hVeq u.val

/-- `D^s(u ∘ A) = (∏ⱼ r_{sⱼ}) (D^s u) ∘ A` a.e. -/
theorem weakDeriv_pullback_ae (hr : ∀ i, 0 < r i) (hU : IsOpen U) (hV : IsOpen V)
    (hVeq : affMap x₀ r ⁻¹' U = V) (u : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k)
    (s : Fin n → Fin d) :
    (WkpU.weakDeriv (pullback hr hU hV hVeq u) n hn s : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] (∏ j, r (s j)) •
        ((WkpU.weakDeriv u n hn s : (Fin d → ℝ) → ℝ) ∘ affMap x₀ r) := by
  have hIs := isWeakMultiDerivU_pullbackClass hr hU hVeq s
    (WeakmultiderivU_spec U u.val s (WkpU.hasWeakDeriv u n hn s))
  have huniq := WeakmultiderivU_unique hV s (pullbackClass hr hU hVeq u.val)
    (WkpU.hasWeakDeriv (pullback hr hU hV hVeq u) n hn s) _ hIs
  have hsm : ((((∏ j, r (s j)) • pullbackClass hr hU hVeq
        (WeakmultiderivU U u.val s (WkpU.hasWeakDeriv u n hn s)) : Lp_locU d 1 V) :
        (Fin d → ℝ) →ₘ[μU d V] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] (∏ j, r (s j)) • ((pullbackClass hr hU hVeq
        (WeakmultiderivU U u.val s (WkpU.hasWeakDeriv u n hn s)) : Lp_locU d 1 V) :
        (Fin d → ℝ) → ℝ) :=
    AEEqFun.coeFn_smul _ _
  have h4 := (pullbackClass_coe hr hU hVeq
    (WeakmultiderivU U u.val s (WkpU.hasWeakDeriv u n hn s))).const_smul (∏ j, r (s j))
  exact (huniq.trans hsm).trans h4

/-- Pointwise form of `weakDeriv_pullback_ae`. -/
theorem weakDeriv_pullback_ae' (hr : ∀ i, 0 < r i) (hU : IsOpen U) (hV : IsOpen V)
    (hVeq : affMap x₀ r ⁻¹' U = V) (u : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k)
    (s : Fin n → Fin d) :
    (WkpU.weakDeriv (pullback hr hU hV hVeq u) n hn s : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] fun x ↦ (∏ j, r (s j)) *
        (WkpU.weakDeriv u n hn s : (Fin d → ℝ) → ℝ) (affMap x₀ r x) :=
  weakDeriv_pullback_ae hr hU hV hVeq u n hn s

theorem pullback_sub (hr : ∀ i, 0 < r i) (hU : IsOpen U) (hV : IsOpen V)
    (hVeq : affMap x₀ r ⁻¹' U = V) (a b : WkpU d k p U hU) :
    pullback hr hU hV hVeq (a - b) = pullback hr hU hV hVeq a - pullback hr hU hV hVeq b :=
  Subtype.ext (pullbackClass_sub hr hU hVeq a.val b.val)

/-- **Componentwise scaling**: `‖D^s(u ∘ A)‖_{L^p(V)} = (∏ⱼ r_{sⱼ}) (∏ᵢ rᵢ)^{-1/p} ‖D^s u‖_{L^p(U)}`
(for every order `n`; both sides vanish for `n > k`). -/
theorem derivELpNorm_pullback (hr : ∀ i, 0 < r i) (hU : IsOpen U) (hV : IsOpen V)
    (hVeq : affMap x₀ r ⁻¹' U = V) (u : WkpU d k p U hU) (n : ℕ) (s : Fin n → Fin d) :
    WkpU.derivELpNorm (pullback hr hU hV hVeq u) n s
      = ‖∏ j, r (s j)‖ₑ *
        (ENNReal.ofReal (∏ i, r i)⁻¹ ^ (1 / p).toReal * WkpU.derivELpNorm u n s) := by
  cases n with
  | zero =>
    simp only [WkpU.derivELpNorm, Finset.univ_eq_empty, Finset.prod_empty, eNorm_one, one_mul]
    rw [eLpNorm_congr_ae (pullback_coe hr hU hV hVeq u)]
    exact eLpNorm_comp_affMap hr hU.measurableSet hVeq (WkpU.aestronglyMeasurable u) p
  | succ m =>
    simp only [WkpU.derivELpNorm]
    split_ifs with hn
    · rw [eLpNorm_congr_ae (weakDeriv_pullback_ae hr hU hV hVeq u ⟨m + 1, Nat.succ_pos m⟩ hn s),
        eLpNorm_const_smul, eLpNorm_comp_affMap hr hU.measurableSet hVeq
        (WkpU.weakDeriv_memLp u _ hn s).aestronglyMeasurable]
      rfl
    · simp

theorem enorm_prod_eq_ofReal (hr : ∀ i, 0 < r i) {n : ℕ} (s : Fin n → Fin d) :
    ‖∏ j, r (s j)‖ₑ = ENNReal.ofReal (∏ j, r (s j)) :=
  Real.eNorm_eq_ofReal (Finset.prod_nonneg fun j _ ↦ (hr (s j)).le)

/-- **Operator bound**: `‖u ∘ A‖_{W^{k,p}(V)} ≤ (max 1 ‖r‖)^k (∏ᵢ rᵢ)^{-1/p} ‖u‖_{W^{k,p}(U)}`. -/
theorem norm_pullback_le [Fact (1 ≤ p)] (hr : ∀ i, 0 < r i) (hU : IsOpen U) (hV : IsOpen V)
    (hVeq : affMap x₀ r ⁻¹' U = V) (u : WkpU d k p U hU) :
    ‖pullback hr hU hV hVeq u‖
      ≤ (max 1 ‖r‖) ^ k * (∏ i, r i)⁻¹ ^ (1 / p).toReal * ‖u‖ := by
  have hprod : 0 < ∏ i, r i := prod_pos_of_pos hr
  have hK : 0 ≤ (max 1 ‖r‖) ^ k * (∏ i, r i)⁻¹ ^ (1 / p).toReal := by positivity
  refine WkpU.norm_le_of_derivELpNorm_le _ _ hK fun n s ↦ ?_
  rw [derivELpNorm_pullback hr hU hV hVeq u n s, enorm_prod_eq_ofReal hr s]
  by_cases hnk : n ≤ k
  · have h1 : ∏ j, r (s j) ≤ (max 1 ‖r‖) ^ k := by
      calc ∏ j, r (s j) ≤ ∏ _j : Fin n, max 1 ‖r‖ :=
            Finset.prod_le_prod₀ (fun j _ ↦ (hr (s j)).le) (fun j _ ↦
              (le_abs_self _).trans ((norm_le_pi_norm r (s j)).trans (le_max_right _ _)))
        _ = (max 1 ‖r‖) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ (max 1 ‖r‖) ^ k := pow_le_pow_right₀ (le_max_left _ _) hnk
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hprod.le) ENNReal.toReal_nonneg, mul_assoc]
    gcongr
  · have h0 : WkpU.derivELpNorm u n s = 0 := by
      cases n with
      | zero => omega
      | succ m =>
        simp only [WkpU.derivELpNorm]
        rw [dite_eq_right]
        exact fun h ↦ hnk h
    simp [h0]

/-- The pullback is Lipschitz: `‖u ∘ A − w ∘ A‖ ≤ K ‖u − w‖`. -/
theorem norm_pullback_sub_le [Fact (1 ≤ p)] (hr : ∀ i, 0 < r i) (hU : IsOpen U) (hV : IsOpen V)
    (hVeq : affMap x₀ r ⁻¹' U = V) (u w : WkpU d k p U hU) :
    ‖pullback hr hU hV hVeq u - pullback hr hU hV hVeq w‖
      ≤ (max 1 ‖r‖) ^ k * (∏ i, r i)⁻¹ ^ (1 / p).toReal * ‖u - w‖ := by
  rw [← pullback_sub]
  exact norm_pullback_le hr hU hV hVeq (u - w)

/-- **`W₀^{k,p}` is preserved**: `u ∈ W₀^{k,p}(U) → u ∘ A ∈ W₀^{k,p}(V)`. -/
theorem pullback_mem_WkpU0 [Fact (1 ≤ p)] (hr : ∀ i, 0 < r i) (hU : IsOpen U) (hV : IsOpen V)
    (hVeq : affMap x₀ r ⁻¹' U = V) {u : WkpU d k p U hU} (hu : u ∈ WkpU0 d k p U hU) :
    pullback hr hU hV hVeq u ∈ WkpU0 d k p V hV := by
  show pullback hr hU hV hVeq u ∈ closure (WkpU0.baseSet d k p V hV)
  have hu' : u ∈ closure (WkpU0.baseSet d k p U hU) := hu
  rw [mem_closure_iff_seq_limit] at hu' ⊢
  obtain ⟨ψ, hψ, hlim⟩ := hu'
  refine ⟨fun n ↦ pullback hr hU hV hVeq (ψ n), fun n ↦ ?_, ?_⟩
  · obtain ⟨φ, hφ, hae⟩ := hψ n
    refine ⟨φ ∘ affMap x₀ r, comp_affMap_mem_Cc_inftyU hr hVeq hφ, ?_⟩
    exact (pullback_coe hr hU hV hVeq (ψ n)).trans (ae_comp_affMap hr hU.measurableSet hVeq hae)
  · rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
    have h := hlim.const_mul ((max 1 ‖r‖) ^ k * (∏ i, r i)⁻¹ ^ (1 / p).toReal)
    rw [mul_zero] at h
    exact squeeze_zero (fun n ↦ norm_nonneg _)
      (fun n ↦ norm_pullback_sub_le hr hU hV hVeq (ψ n) u) h

/-! ## `L^p` distances under pullback -/

/-- `‖u ∘ A − w ∘ A‖_{L^p(V)} = (∏ᵢ rᵢ)^{-1/p} ‖u − w‖_{L^p(U)}` (as `L^p` classes). -/
theorem dist_toLp_pullback [Fact (1 ≤ p)] (hr : ∀ i, 0 < r i) (hU : IsOpen U) (hV : IsOpen V)
    (hVeq : affMap x₀ r ⁻¹' U = V) (a b : WkpU d k p U hU) :
    dist (WkpU.toLp (pullback hr hU hV hVeq a)) (WkpU.toLp (pullback hr hU hV hVeq b))
      = (∏ i, r i)⁻¹ ^ (1 / p).toReal * dist (WkpU.toLp a) (WkpU.toLp b) := by
  have hd : ∀ {W : Set (Fin d → ℝ)} {hW : IsOpen W} (f g : WkpU d k p W hW),
      dist (WkpU.toLp f) (WkpU.toLp g)
        = (eLpNorm (⇑(f - g) : (Fin d → ℝ) → ℝ) p (μU d W)).toReal := by
    intro W hW f g
    rw [dist_eq_norm, ← WkpU.toLp_sub, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_ae (WkpU.memLp (f - g)).coeFn_toLp
  rw [hd, hd, ← pullback_sub,
    eLpNorm_congr_ae (pullback_coe hr hU hV hVeq (a - b)),
    eLpNorm_comp_affMap hr hU.measurableSet hVeq (WkpU.aestronglyMeasurable (a - b)) p,
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (prod_pos_of_pos hr).le)]

/-- Pointwise-difference form, for an arbitrary exponent `q`. -/
theorem eLpNorm_pullback_sub_fun (hr : ∀ i, 0 < r i) (hU : IsOpen U) (hV : IsOpen V)
    (hVeq : affMap x₀ r ⁻¹' U = V) (a b : WkpU d k p U hU) (q : ℝ≥0∞) :
    eLpNorm ((pullback hr hU hV hVeq a : (Fin d → ℝ) → ℝ)
        - (pullback hr hU hV hVeq b : (Fin d → ℝ) → ℝ)) q (μU d V)
      = ENNReal.ofReal (∏ i, r i)⁻¹ ^ (1 / q).toReal *
        eLpNorm ((a : (Fin d → ℝ) → ℝ) - (b : (Fin d → ℝ) → ℝ)) q (μU d U) := by
  have hae : ((pullback hr hU hV hVeq a : (Fin d → ℝ) → ℝ)
      - (pullback hr hU hV hVeq b : (Fin d → ℝ) → ℝ))
      =ᵐ[μU d V] ((a : (Fin d → ℝ) → ℝ) - (b : (Fin d → ℝ) → ℝ)) ∘ affMap x₀ r := by
    filter_upwards [pullback_coe hr hU hV hVeq a, pullback_coe hr hU hV hVeq b] with x h1 h2
    simp only [Pi.sub_apply, Function.comp_apply, h1, h2]
  rw [eLpNorm_congr_ae hae]
  exact eLpNorm_comp_affMap hr hU.measurableSet hVeq
    ((WkpU.aestronglyMeasurable a).sub (WkpU.aestronglyMeasurable b)) q

end Sobolev.Affine
