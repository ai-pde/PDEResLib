import PDEResLib.Toolkit.FunctionSpaces.BV.Gradient.Measure

/-!
# Absolutely continuous and singular parts of the gradient

For `u ∈ BV(Ω; F)` the Lebesgue decomposition of the gradient measure is `Du = ∇u dx + Dˢu`, where
`∇u ∈ L¹(Ω; Hom(E, F))` and `|Dˢu|` is singular to Lebesgue measure. The function `u` is in
`W^{1,1}(Ω)` iff `Dˢu = 0`.

## Main definitions

* `PDEResLib.acGradient μ Ω u : E → E →L[ℝ] F`: the density `∇u` of the absolutely continuous part.
* `PDEResLib.singularVariation μ Ω u`: the measure `|Dˢu|`; `Dˢu` has density `gradDensity μ Ω u`
  with respect to it.

## Main results

* `PDEResLib.MemBV.variationMeasure_eq_add`: `|Du| = |∇u| dx + |Dˢu|`.
* `PDEResLib.MemBV.setIntegral_inner_fieldDiv_eq_add`: integration by parts with the two parts.
* `PDEResLib.MemBV.hasWeakFDeriv_iff_singularVariation_eq_zero`,
  `PDEResLib.memWkp_one_one_iff_singularVariation`: `u ∈ W^{1,1}(Ω)` iff `u ∈ BV(Ω)` and `Dˢu = 0`;
  then the weak derivative is `∇u`.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {u : E → F}

/-- The variation `|Dˢu|` of the **singular part** of `Du`. -/
def singularVariation (μ : Measure E) (Ω : Opens E) (u : E → F) : Measure E :=
  (variationMeasure μ Ω u).singularPart μ

omit [μ.IsAddHaarMeasure] in
/-- `|Dˢu|` is singular to `μ`. -/
theorem mutuallySingular_singularVariation : singularVariation μ Ω u ⟂ₘ μ :=
  Measure.mutuallySingular_singularPart _ _

omit [μ.IsAddHaarMeasure] in
/-- `|Dˢu| ≤ |Du|`. -/
theorem singularVariation_le : singularVariation μ Ω u ≤ variationMeasure μ Ω u :=
  Measure.singularPart_le _ _

omit [μ.IsAddHaarMeasure] in
/-- `|Dˢu|` is concentrated on `Ω`. -/
@[simp]
theorem singularVariation_restrict_self :
    (singularVariation μ Ω u).restrict Ω = singularVariation μ Ω u :=
  Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2
    (le_antisymm ((singularVariation_le _).trans variationMeasure_compl.le) zero_le))

section Complete

variable [CompleteSpace F]

/-- The density `∇u` of the **absolutely continuous part** of `Du`, the *approximate gradient*. -/
def acGradient (μ : Measure E) (Ω : Opens E) (u : E → F) (x : E) : E →L[ℝ] F :=
  (HSHom.ofCLM E F).symm (((variationMeasure μ Ω u).rnDeriv μ x).toReal • gradDensity μ Ω u x)

omit [μ.IsAddHaarMeasure] in
/-- `∇u` as an element of the space of Hilbert–Schmidt maps. -/
theorem ofCLM_acGradient (x : E) : HSHom.ofCLM E F (acGradient μ Ω u x) =
    ((variationMeasure μ Ω u).rnDeriv μ x).toReal • gradDensity μ Ω u x :=
  (HSHom.ofCLM E F).apply_symm_apply _

omit [μ.IsAddHaarMeasure] in
/-- `∇u` is strongly measurable. -/
theorem stronglyMeasurable_acGradient : StronglyMeasurable (acGradient μ Ω u) :=
  (HSHom.ofCLM E F).symm.continuous.comp_stronglyMeasurable
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal.stronglyMeasurable.smul
      stronglyMeasurable_gradDensity)

namespace MemBV

omit [μ.IsAddHaarMeasure] in
/-- The norm of `∇u` is the density of `|Du|` a.e. -/
theorem eNorm_ofCLM_acGradient (hu : MemBV μ Ω u) :
    (fun x ↦ ‖HSHom.ofCLM E F (acGradient μ Ω u x)‖ₑ) =ᵐ[μ] (variationMeasure μ Ω u).rnDeriv μ := by
  have := hu.isFiniteMeasure_variationMeasure
  have h1 : ∀ᵐ x ∂μ.withDensity ((variationMeasure μ Ω u).rnDeriv μ),
      ‖gradDensity μ Ω u x‖ = 1 :=
    (Measure.absolutelyContinuous_of_le (Measure.withDensity_rnDeriv_le _ _)).ae_le
      hu.norm_gradDensity
  rw [ae_withDensity_iff (Measure.measurable_rnDeriv _ _)] at h1
  filter_upwards [h1, Measure.rnDeriv_lt_top (variationMeasure μ Ω u) μ] with x hx hlt
  rw [ofCLM_acGradient]
  by_cases h0 : (variationMeasure μ Ω u).rnDeriv μ x = 0
  · simp [h0]
  · rw [eNorm_smul, ← ofReal_norm (gradDensity μ Ω u x), hx h0, ENNReal.ofReal_one, mul_one,
      ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlt.ne]

omit [μ.IsAddHaarMeasure] in
/-- **Decomposition of the total variation**: `|Du| = |∇u| dx + |Dˢu|`. -/
theorem variationMeasure_eq_add [SigmaFinite μ] (hu : MemBV μ Ω u) :
    variationMeasure μ Ω u = singularVariation μ Ω u +
      (μ.restrict Ω).withDensity fun x ↦ ‖HSHom.ofCLM E F (acGradient μ Ω u x)‖ₑ := by
  have := hu.isFiniteMeasure_variationMeasure
  have h := Measure.haveLebesgueDecomposition_add (variationMeasure μ Ω u) μ
  rw [← withDensity_congr_ae hu.eNorm_ofCLM_acGradient] at h
  have h' := congrArg (fun m : Measure E ↦ m.restrict Ω) h
  rwa [Measure.restrict_add, variationMeasure_restrict_self,
    restrict_withDensity Ω.isOpen.measurableSet, ← singularVariation,
    singularVariation_restrict_self] at h'

omit [μ.IsAddHaarMeasure] in
/-- `∇u ∈ L¹(Ω)`. -/
theorem integrableOn_acGradient [SigmaFinite μ]
    (hu : MemBV μ Ω u) : IntegrableOn (acGradient μ Ω u) Ω μ := by
  have h : IntegrableOn (fun x ↦ HSHom.ofCLM E F (acGradient μ Ω u x)) Ω μ := by
    refine ⟨((HSHom.ofCLM E F).continuous.comp_stronglyMeasurable
      stronglyMeasurable_acGradient).aestronglyMeasurable, ?_⟩
    have h1 : (μ.restrict Ω).withDensity (fun x ↦ ‖HSHom.ofCLM E F (acGradient μ Ω u x)‖ₑ) univ ≤
        variationMeasure μ Ω u univ := by
      rw [hu.variationMeasure_eq_add]
      exact Measure.le_add_left le_rfl _
    rw [withDensity_apply _ .univ, Measure.restrict_univ,
      variationMeasure_univ hu.locallyIntegrableOn] at h1
    exact h1.trans_lt hu.2
  simpa using! ((HSHom.ofCLM E F).symm : HSHom E F →L[ℝ] E →L[ℝ] F).integrable_comp h

omit [μ.IsAddHaarMeasure] in
/-- The integral of `|∇u|` is at most the total variation. -/
theorem lintegral_eNorm_acGradient_le [SigmaFinite μ] (hu : MemBV μ Ω u) :
    ∫⁻ x in Ω, ‖HSHom.ofCLM E F (acGradient μ Ω u x)‖ₑ ∂μ ≤ variation μ Ω u := by
  rw [← variationMeasure_univ hu.locallyIntegrableOn, hu.variationMeasure_eq_add, add_apply,
    withDensity_apply _ .univ, Measure.restrict_univ]
  exact le_add_self

omit [μ.IsAddHaarMeasure] in
/-- **Integration by parts with the two parts of the gradient**:
`∫_Ω ⟪u, div Φ⟫ dμ = -(∫_Ω ⟪∇u, Φ⟫ dμ + ∫ ⟪σ, Φ⟫ d|Dˢu|)`. -/
theorem setIntegral_inner_fieldDiv_eq_add [SigmaFinite μ] (hu : MemBV μ Ω u) (Φ : 𝓓(Ω, HSHom E F)) :
    ∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ ∂μ =
      -(∫ x in Ω, ⟪HSHom.ofCLM E F (acGradient μ Ω u x), Φ x⟫ ∂μ +
        ∫ x, ⟪gradDensity μ Ω u x, Φ x⟫ ∂singularVariation μ Ω u) := by
  have hfin := hu.isFiniteMeasure_variationMeasure
  have hi : Integrable (fun x ↦ ⟪gradDensity μ Ω u x, Φ x⟫) (variationMeasure μ Ω u) := by
    refine (Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport).norm.mono'
      (stronglyMeasurable_gradDensity.aestronglyMeasurable.inner
        Φ.continuous.aestronglyMeasurable) ?_
    filter_upwards [hu.norm_gradDensity] with x hx
    simpa [hx] using norm_inner_le_norm (𝕜 := ℝ) (gradDensity μ Ω u x) (Φ x)
  have hd := Measure.haveLebesgueDecomposition_add (variationMeasure μ Ω u) μ
  rw [hu.integral_inner_fieldDiv_eq, neg_inj]
  conv_lhs => rw [hd]
  rw [integral_add_measure (hi.mono_measure (Measure.singularPart_le _ _))
    (hi.mono_measure (Measure.withDensity_rnDeriv_le _ _)), add_comm]
  congr 1
  rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
    (Measure.rnDeriv_lt_top _ _), setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp only [ofCLM_acGradient, real_inner_smul_left, smul_eq_mul]
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (Φ.tsupport_subset h), inner_zero_right]

end MemBV

end Complete

/-! ### Weakly differentiable functions -/

variable [FiniteDimensional ℝ F]

namespace MemBV

/-- If `Dˢu = 0`, then `∇u` is the weak derivative of `u`. -/
theorem hasWeakFDeriv_acGradient (hu : MemBV μ Ω u) (h : singularVariation μ Ω u = 0) :
    HasWeakFDeriv μ Ω u (acGradient μ Ω u) := by
  refine ⟨hu.integrableOn_acGradient.locallyIntegrableOn, fun v ↦ ⟨hu.locallyIntegrableOn,
    IntegrableOn.locallyIntegrableOn (μ := μ) ((ContinuousLinearMap.apply ℝ F v).integrable_comp
      hu.integrableOn_acGradient), fun φ ↦ ?_⟩⟩
  have := hu.isFiniteMeasure_variationMeasure
  have hd := Measure.haveLebesgueDecomposition_add (variationMeasure μ Ω u) μ
  rw [← singularVariation, h, zero_add] at hd
  rw [hu.setIntegral_fderiv_smul_eq, neg_inj]
  conv_lhs => rw [hd]
  rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
    (Measure.rnDeriv_lt_top _ _), setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← HSHom.eval_ofCLM v (acGradient μ Ω u x), ofCLM_acGradient, map_smul, smul_comm]
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h), zero_smul]

/-- If `u ∈ BV(Ω)` has a weak derivative, then `Dˢu = 0`. -/
theorem singularVariation_eq_zero (hu : MemBV μ Ω u) {Du : E → E →L[ℝ] F}
    (h : HasWeakFDeriv μ Ω u Du) : singularVariation μ Ω u = 0 := by
  rw [singularVariation, h.variationMeasure_eq
    (memLp_one_iff_integrable.1 ((h.memBV_iff hu.1).1 hu))]
  exact Measure.singularPart_eq_zero_of_ac ((withDensity_absolutelyContinuous _ _).trans
    Measure.restrict_le_self.absolutelyContinuous)

/-- **`u ∈ BV(Ω)` is weakly differentiable iff `Dˢu = 0`.** -/
theorem hasWeakFDeriv_iff_singularVariation_eq_zero (hu : MemBV μ Ω u) :
    (∃ Du, HasWeakFDeriv μ Ω u Du) ↔ singularVariation μ Ω u = 0 :=
  ⟨fun ⟨_, h⟩ ↦ hu.singularVariation_eq_zero h, fun h ↦ ⟨_, hu.hasWeakFDeriv_acGradient h⟩⟩

/-- For a weakly differentiable `u ∈ BV(Ω)` the function `∇u` is the weak derivative. -/
theorem acGradient_ae_eq (hu : MemBV μ Ω u) {Du : E → E →L[ℝ] F} (h : HasWeakFDeriv μ Ω u Du) :
    acGradient μ Ω u =ᵐ[μ.restrict Ω] Du :=
  (hu.hasWeakFDeriv_acGradient (hu.singularVariation_eq_zero h)).ae_eq h

end MemBV

/-- **`W^{1,1}(Ω)` consists of the functions of `BV(Ω)` with `Dˢu = 0`.** -/
theorem memWkp_one_one_iff_singularVariation :
    MemWkp μ Ω 1 1 u ↔ MemBV μ Ω u ∧ singularVariation μ Ω u = 0 := by
  constructor
  · intro h
    obtain ⟨-, Du, hD, -⟩ := memWkp_one_iff.1 h
    exact ⟨h.memBV, h.memBV.singularVariation_eq_zero hD⟩
  · rintro ⟨hu, h⟩
    exact memWkp_one_iff.2 ⟨hu.1, _, hu.hasWeakFDeriv_acGradient h,
      memLp_one_iff_integrable.2 hu.integrableOn_acGradient⟩

end PDEResLib
