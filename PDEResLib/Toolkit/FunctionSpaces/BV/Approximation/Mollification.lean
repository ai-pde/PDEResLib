import PDEResLib.Toolkit.FunctionSpaces.BV.Basic.TestField
import PDEResLib.Toolkit.MeasureTheory.Convolution.Mollifier
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Mollification of test fields

Let `ρ = φ.normed μ` be the kernel of a smooth bump function `φ` centred at `0`. This file moves a
mollification from a function `f` onto the test field it is paired with.

## Main results

* `PDEResLib.integral_inner_normed_convolution_comm`: mollification is symmetric,
  `∫ ⟪ρ ⋆ f, w⟫ = ∫ ⟪f, ρ ⋆ w⟫`, for `f` integrable and `w` continuous with compact support.
* `PDEResLib.mollifyTest φ Φ h`: the mollification of a test function on `Ω`, as a test function on
  `Ω`; `h` says that the closed `φ.rOut`-neighbourhood of `supp Φ` lies in `Ω`.
* `PDEResLib.fieldDiv_normed_convolution`: the divergence commutes with mollification.
* `PDEResLib.integral_inner_normed_convolution_fieldDiv`: `∫ ⟪ρ ⋆ f, div Φ⟫ = ∫ ⟪f, div (ρ ⋆ Φ)⟫`.
* `PDEResLib.fieldDiv_smul`, `PDEResLib.norm_fieldDiv_smul_sub_le`: the product rule
  `div (ψ Φ) = ψ div Φ + Φ (∇ψ)` and the bound `|div (ψ Φ) - ψ div Φ| ≤ |∇ψ| |Φ|`.
-/

open MeasureTheory TopologicalSpace Distributions Module Set Metric Function
open scoped RealInnerProductSpace Convolution

noncomputable section

namespace PDEResLib

/-! ### The product rule for the divergence -/

section ProductRule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The contraction of `v ↦ ℓ v • A` is `A` applied to the vector representing `ℓ`. -/
theorem contraction_smulRight (ℓ : E →L[ℝ] ℝ) (A : HSHom E F) :
    contraction E F (ℓ.smulRight A) =
      HSHom.eval ((InnerProductSpace.toDual ℝ E).symm ℓ) A := by
  set b := stdOrthonormalBasis ℝ E
  rw [contraction_eq_sum b]
  conv_rhs => rw [← b.sum_repr' ((InnerProductSpace.toDual ℝ E).symm ℓ), HSHom.eval_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [HSHom.eval_smul, real_inner_comm, InnerProductSpace.toDual_symm_apply,
    ContinuousLinearMap.smulRight_apply, map_smul]

/-- **Product rule**: `div (ψ Φ) = ψ div Φ + Φ (∇ψ)`. -/
theorem fieldDiv_smul {ψ : E → ℝ} {Φ : E → HSHom E F} {x : E} (hψ : DifferentiableAt ℝ ψ x)
    (hΦ : DifferentiableAt ℝ Φ x) :
    fieldDiv (fun y ↦ ψ y • Φ y) x = ψ x • fieldDiv Φ x +
      HSHom.eval ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ ψ x)) (Φ x) := by
  rw [fieldDiv, (hψ.hasFDerivAt.fun_smul hΦ.hasFDerivAt).fderiv, map_add, map_smul,
    contraction_smulRight, fieldDiv]

/-- `|div (ψ Φ) - ψ div Φ| ≤ |∇ψ| |Φ|`. -/
theorem norm_fieldDiv_smul_sub_le {ψ : E → ℝ} {Φ : E → HSHom E F} {x : E}
    (hψ : DifferentiableAt ℝ ψ x) (hΦ : DifferentiableAt ℝ Φ x) :
    ‖fieldDiv (fun y ↦ ψ y • Φ y) x - ψ x • fieldDiv Φ x‖ ≤ ‖fderiv ℝ ψ x‖ * ‖Φ x‖ := by
  rw [fieldDiv_smul hψ hΦ, add_sub_cancel_left]
  refine (HSHom.norm_eval_le _ _).trans_eq ?_
  rw [LinearIsometryEquiv.norm_map, mul_comm]

end ProductRule

/-! ### Mollification of test functions -/

section Mollify

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {H : Type*} [NormedAddCommGroup H]
  (φ : ContDiffBump (0 : E)) {Ω : Opens E}

/-- **Mollification is symmetric**: `∫ ⟪ρ ⋆ f, w⟫ = ∫ ⟪f, ρ ⋆ w⟫` for `f` integrable and `w`
continuous with compact support. -/
theorem integral_inner_normed_convolution_comm [InnerProductSpace ℝ H] [CompleteSpace H]
    {f w : E → H} (hf : Integrable f μ) (hw : Continuous w) (hwc : HasCompactSupport w) :
    ∫ x, ⟪(φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x, w x⟫ ∂μ =
      ∫ x, ⟪f x, (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] w) x⟫ ∂μ := by
  have hρ : Continuous (φ.normed μ) := φ.continuous_normed
  obtain ⟨C, hC⟩ := φ.hasCompactSupport_normed (μ := μ) |>.exists_bound_of_continuous hρ
  have hwi : Integrable w μ := hw.integrable_of_hasCompactSupport hwc
  have h1 : ∀ x, ⟪(φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x, w x⟫ =
      ∫ y, φ.normed μ (x - y) * ⟪f y, w x⟫ ∂μ := fun x ↦ by
    have hi : Integrable (fun y ↦ φ.normed μ (x - y) • f y) μ :=
      hf.bdd_smul C (hρ.comp (continuous_sub_left x)).aestronglyMeasurable
        (.of_forall fun y ↦ hC _)
    rw [convolution_lsmul_swap, real_inner_comm, ← integral_inner hi]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [real_inner_smul_right, real_inner_comm]
  have h2 : ∀ y, ⟪f y, (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] w) y⟫ =
      ∫ x, φ.normed μ (x - y) * ⟪f y, w x⟫ ∂μ := fun y ↦ by
    have hi : Integrable (fun x ↦ φ.normed μ (y - x) • w x) μ :=
      hwi.bdd_smul C (hρ.comp (continuous_sub_left y)).aestronglyMeasurable
        (.of_forall fun x ↦ hC _)
    rw [convolution_lsmul_swap, ← integral_inner hi]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [real_inner_smul_right, ← neg_sub x y, φ.normed_neg]
  simp only [h1, h2]
  refine integral_integral_swap ?_
  have hprod : Integrable (fun p : E × E ↦ C * (‖w p.1‖ * ‖f p.2‖)) (μ.prod μ) :=
    (hwi.norm.mul_prod hf.norm).const_mul C
  refine hprod.mono' ?_ (.of_forall fun p ↦ ?_)
  · exact (hρ.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.comp_snd.inner hw.aestronglyMeasurable.comp_fst)
  · dsimp only [uncurry]
    rw [norm_mul]
    refine mul_le_mul (hC _) ((norm_inner_le_norm _ _).trans_eq (mul_comm _ _))
      (norm_nonneg _) ((norm_nonneg _).trans (hC 0))

variable [NormedSpace ℝ H]

omit [μ.IsAddHaarMeasure] in
/-- The support of a mollification is contained in the closed `φ.rOut`-neighbourhood of the
support. -/
theorem tsupport_normed_convolution_subset [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (w : E → H) :
    tsupport (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] w) ⊆
      cthickening φ.rOut (tsupport w) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_cthickening
  obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset _ hx
  refine mem_cthickening_of_dist_le _ b _ _ (subset_tsupport _ hb) ?_
  rw [dist_eq_norm, add_sub_cancel_right, ← dist_zero_right]
  exact mem_closedBall.1 (support_normed_subset_closedBall φ ha)

/-- The mollification of a test function on `Ω`, as a test function on `Ω`. -/
def mollifyTest (w : 𝓓(Ω, H)) (h : cthickening φ.rOut (tsupport w) ⊆ Ω) : 𝓓(Ω, H) :=
  ⟨φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] w,
    w.hasCompactSupport.contDiff_convolution_right _
      φ.integrable_normed.locallyIntegrable w.contDiff,
    HasCompactSupport.convolution _ φ.hasCompactSupport_normed w.hasCompactSupport,
    (tsupport_normed_convolution_subset φ w).trans h⟩

end Mollify

/-! ### Mollification of test fields -/

section Field

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (φ : ContDiffBump (0 : E)) {Ω : Opens E}

/-- **The divergence commutes with mollification.** -/
theorem fieldDiv_normed_convolution (Φ : 𝓓(Ω, HSHom E F)) (x : E) :
    fieldDiv (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] Φ) x =
      (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fieldDiv Φ) x := by
  have hρ : LocallyIntegrable (φ.normed μ) μ := φ.integrable_normed.locallyIntegrable
  have hΦ1 : ContDiff ℝ 1 Φ := Φ.contDiff.of_le (by simp)
  have hd := Φ.hasCompactSupport.hasFDerivAt_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ) hρ hΦ1 x
  have hi := (Φ.hasCompactSupport.fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] HSHom E F →L[ℝ] HSHom E F).precompR E) hρ
    (hΦ1.continuous_fderiv one_ne_zero) x
  rw [fieldDiv, hd.fderiv, convolution_def, ← ContinuousLinearMap.integral_comp_comm _ hi,
    convolution_def]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  exact map_smul (contraction E F) (φ.normed μ t) (fderiv ℝ Φ (x - t))

/-- **Moving a mollification onto the test field**: `∫ ⟪ρ ⋆ f, div Φ⟫ = ∫ ⟪f, div (ρ ⋆ Φ)⟫`. -/
theorem integral_inner_normed_convolution_fieldDiv {f : E → F} (hf : Integrable f μ)
    (Φ : 𝓓(Ω, HSHom E F)) (h : cthickening φ.rOut (tsupport Φ) ⊆ Ω) :
    ∫ x, ⟪(φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x, fieldDiv Φ x⟫ ∂μ =
      ∫ x, ⟪f x, fieldDiv (mollifyTest (μ := μ) φ Φ h) x⟫ ∂μ := by
  have e : (fieldDiv Φ : E → F) = divTest Φ := funext fun x ↦ (divTest_apply Φ x).symm
  have := integral_inner_normed_convolution_comm φ hf (divTest Φ).continuous
    (divTest Φ).hasCompactSupport
  rw [← e] at this
  rw [this]
  exact integral_congr_ae (.of_forall fun x ↦
    congrArg (inner ℝ (f x)) (fieldDiv_normed_convolution φ Φ x).symm)

end Field

end PDEResLib
