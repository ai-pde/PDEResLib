import PDEResLib.Toolkit.FunctionSpaces.BV.Basic.Sobolev
import PDEResLib.Toolkit.MeasureTheory.RadonMeasures.Representation

/-!
# The gradient of a `BV` function as a measure

For `u ∈ BV(Ω; F)` the distributional gradient `Du` is a finite measure on `Ω` with values in
`Hom(E, F)`, with polar decomposition `Du = σ |Du|`, `|σ| = 1`, and

  `∫_Ω ⟪u, div Φ⟫ dx = -∫ ⟪σ, Φ⟫ d|Du|`   for `Φ ∈ C_c^∞(Ω; Hom(E, F))`.

The measure `|Du|` is defined for every locally integrable `u`, and `|Du|(V)` is the total variation
`variation μ V u` for every open `V ⊆ Ω`.

## Main definitions

* `PDEResLib.gradFunctional μ Ω u`: the functional `Φ ↦ -∫_Ω ⟪u, div Φ⟫`.
* `PDEResLib.variationMeasure μ Ω u`: the measure `|Du|` on `E`, concentrated on `Ω`.
* `PDEResLib.gradDensity μ Ω u`: the polar density `σ`.
* `PDEResLib.gradMeasure μ Ω u`: the vector measure `Du = σ |Du|`.

## Main results

* `PDEResLib.variationMeasure_apply_opens`: `|Du|(V) = variation μ V u`.
* `PDEResLib.MemBV.integral_inner_fieldDiv_eq`: **integration by parts** against `Du`.
* `PDEResLib.MemBV.setIntegral_fderiv_smul_eq`: `∫_Ω (∂_v φ) u = -∫ φ dDu(v)` for `φ ∈ C_c^∞(Ω)`.
* `PDEResLib.HasWeakFDeriv.variationMeasure_eq`: `|Du| = |∇u| dx` if `∇u ∈ L¹(Ω)`.
* `PDEResLib.variationMeasure_add_le`, `PDEResLib.variationMeasure_restrict`: subadditivity and
  locality.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

/-! ### Linear maps of rank one -/

namespace HSHom

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The linear map `w ↦ ⟪v, w⟫ c` of rank one. -/
def tensor (v : E) (c : F) : HSHom E F := ofCLM E F ((innerSL ℝ v).smulRight c)

/-- The value of `tensor v c` at `w` is `⟪v, w⟫ c`. -/
@[simp]
theorem eval_tensor (v w : E) (c : F) : eval w (tensor v c) = ⟪v, w⟫ • c := by
  simp [tensor]

/-- The Frobenius inner product with a linear map of rank one. -/
theorem inner_tensor (A : HSHom E F) (v : E) (c : F) : ⟪A, tensor v c⟫ = ⟪eval v A, c⟫ := by
  rw [inner_eq_sum (stdOrthonormalBasis ℝ E)]
  conv_rhs => rw [← (stdOrthonormalBasis ℝ E).sum_repr' v]
  simp only [eval_tensor, inner_smul_right, eval_sum, eval_smul, sum_inner, inner_smul_left,
    conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]

/-- The Frobenius norm of a linear map of rank one. -/
theorem norm_tensor (v : E) (c : F) : ‖tensor v c‖ = ‖v‖ * ‖c‖ := by
  have h : ‖tensor v c‖ ^ 2 = (‖v‖ * ‖c‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_tensor, eval_tensor, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

end HSHom

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {μ : Measure E} {Ω Ω' : Opens E} {u v : E → F}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The divergence of `φ (v ⊗ c)` is `(∂_v φ) c`. -/
theorem fieldDiv_smul_tensor {φ : E → ℝ} {x : E} (hφ : DifferentiableAt ℝ φ x) (v : E) (c : F) :
    fieldDiv (fun y ↦ φ y • HSHom.tensor v c) x = fderiv ℝ φ x v • c := by
  rw [fieldDiv_eq_sum (stdOrthonormalBasis ℝ E), (hφ.hasFDerivAt.smul_const _).fderiv]
  conv_rhs => rw [← (stdOrthonormalBasis ℝ E).sum_repr' v, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, map_smul, HSHom.eval_tensor, smul_smul, map_smul,
    smul_eq_mul, mul_comm, real_inner_comm]

/-! ### The functional and its measure -/

/-- The distributional gradient of `u` on `Ω`, as the linear functional `Φ ↦ -∫_Ω ⟪u, div Φ⟫ dμ` on
test fields. It is `0` if `u` is not locally integrable on `Ω`. -/
def gradFunctional (μ : Measure E) (Ω : Opens E) (u : E → F) : 𝓓(Ω, HSHom E F) →ₗ[ℝ] ℝ :=
  open scoped Classical in
  if hu : LocallyIntegrableOn u Ω μ then
    { toFun := fun Φ ↦ -∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ ∂μ
      map_add' := fun Φ Ψ ↦ by
        have h (x : E) : ⟪u x, fieldDiv (Φ + Ψ : 𝓓(Ω, HSHom E F)) x⟫ =
            ⟪u x, fieldDiv Φ x⟫ + ⟪u x, fieldDiv Ψ x⟫ := by
          rw [← divTest_apply, divTest_add, FunLike.coe_add, Pi.add_apply, inner_add_right,
            divTest_apply, divTest_apply]
        simp only [h]
        rw [integral_add (integrable_inner_fieldDiv hu _).integrableOn
          (integrable_inner_fieldDiv hu _).integrableOn, neg_add]
      map_smul' := fun c Φ ↦ by
        rw [integral_inner_fieldDiv_smul, RingHom.id_apply, smul_eq_mul, mul_neg] }
  else 0

/-- The value of `gradFunctional μ Ω u` on a test field. -/
theorem gradFunctional_apply (hu : LocallyIntegrableOn u Ω μ) (Φ : 𝓓(Ω, HSHom E F)) :
    gradFunctional μ Ω u Φ = -∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ ∂μ := by
  rw [gradFunctional, dite_eq_left hu]
  rfl

/-- The **variation measure `|Du|`** of `u` on `Ω`: a Borel measure on `E`, concentrated on `Ω`. -/
def variationMeasure (μ : Measure E) (Ω : Opens E) (u : E → F) : Measure E :=
  functionalMeasure (gradFunctional μ Ω u)

/-- The mass of the gradient functional on an open set is the total variation there. -/
theorem functionalMass_gradFunctional (hu : LocallyIntegrableOn u Ω μ) (V : Opens E) (hV : V ≤ Ω) :
    functionalMass (gradFunctional μ Ω u) V = variation μ V u := by
  refine le_antisymm (functionalMass_le_iff.2 fun Φ hΦV hΦ ↦ ?_) (variation_le_iff.2 fun Φ hΦ ↦ ?_)
  · let Ψ : 𝓓(V, HSHom E F) := ⟨Φ, Φ.contDiff, Φ.hasCompactSupport, hΦV⟩
    have h := ofReal_abs_integral_inner_fieldDiv_le_variation (u := u) (μ := μ) Ψ hΦ
    rw [setIntegral_inner_fieldDiv_eq_integral] at h
    rw [gradFunctional_apply hu, setIntegral_inner_fieldDiv_eq_integral]
    exact (ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans h
  · let Ψ : 𝓓(Ω, HSHom E F) :=
      ⟨Φ, Φ.contDiff, Φ.hasCompactSupport, Φ.tsupport_subset.trans hV⟩
    have h := ofReal_abs_apply_le_mul_functionalMass (L := gradFunctional μ Ω u) (Φ := Ψ)
      (V := V) Φ.tsupport_subset zero_le_one hΦ
    rw [gradFunctional_apply hu, abs_neg, ENNReal.ofReal_one, one_mul,
      setIntegral_inner_fieldDiv_eq_integral] at h
    rw [setIntegral_inner_fieldDiv_eq_integral]
    exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans h

/-- **`|Du|(V)` is the total variation of `u` on `V`**, for open `V ⊆ Ω`. -/
theorem variationMeasure_apply_opens (hu : LocallyIntegrableOn u Ω μ) (V : Opens E) (hV : V ≤ Ω) :
    variationMeasure μ Ω u V = variation μ V u := by
  rw [variationMeasure, functionalMeasure_apply_of_isOpen V.isOpen,
    functionalMass_gradFunctional hu V hV]

/-- `|Du|(V)` is the total variation of `u` on `V ∩ Ω`, for every open `V`. -/
theorem variationMeasure_apply_of_isOpen (hu : LocallyIntegrableOn u Ω μ) (V : Opens E) :
    variationMeasure μ Ω u V = variation μ (V ⊓ Ω) u := by
  rw [variationMeasure, functionalMeasure_apply_of_isOpen V.isOpen, ← functionalMass_inter,
    ← Opens.coe_inf, functionalMass_gradFunctional hu _ inf_le_right]

/-- The total mass of `|Du|` is the total variation on `Ω`. -/
theorem variationMeasure_univ (hu : LocallyIntegrableOn u Ω μ) :
    variationMeasure μ Ω u univ = variation μ Ω u := by
  rw [variationMeasure, functionalMeasure_univ, functionalMass_gradFunctional hu Ω le_rfl]

/-- `|Du|` is concentrated on `Ω`. -/
@[simp]
theorem variationMeasure_compl : variationMeasure μ Ω u (Ω : Set E)ᶜ = 0 :=
  functionalMeasure_compl _

/-- Restriction to `Ω` does not change `|Du|`. -/
@[simp]
theorem variationMeasure_restrict_self :
    (variationMeasure μ Ω u).restrict Ω = variationMeasure μ Ω u :=
  functionalMeasure_restrict _

/-- `|Du|` is finite iff `u` has finite total variation. -/
theorem isFiniteMeasure_variationMeasure_iff (hu : LocallyIntegrableOn u Ω μ) :
    IsFiniteMeasure (variationMeasure μ Ω u) ↔ variation μ Ω u < ∞ := by
  rw [← variationMeasure_univ hu]
  exact ⟨fun _ ↦ measure_lt_top _ _, fun h ↦ ⟨h⟩⟩

/-- `|Du|` is a finite measure for `u ∈ BV(Ω)`. -/
theorem MemBV.isFiniteMeasure_variationMeasure (hu : MemBV μ Ω u) :
    IsFiniteMeasure (variationMeasure μ Ω u) :=
  (isFiniteMeasure_variationMeasure_iff hu.locallyIntegrableOn).2 hu.2

/-- The gradient functional depends only on the a.e. class of `u`. -/
theorem gradFunctional_congr_ae (h : u =ᵐ[μ.restrict Ω] v) :
    gradFunctional μ Ω u = gradFunctional μ Ω v := by
  by_cases hu : LocallyIntegrableOn u Ω μ
  · have hv : LocallyIntegrableOn v Ω μ := (locallyIntegrableOn_congr h).1 hu
    refine LinearMap.ext fun Φ ↦ ?_
    rw [gradFunctional_apply hu, gradFunctional_apply hv,
      integral_congr_ae (h.mono fun x hx ↦ congrArg (⟪·, fieldDiv Φ x⟫) hx)]
  · have hv : ¬LocallyIntegrableOn v Ω μ := fun hv ↦ hu ((locallyIntegrableOn_congr h).2 hv)
    rw [gradFunctional, gradFunctional, dite_eq_right hu, dite_eq_right hv]

/-- `|Du|` depends only on the a.e. class of `u`. -/
theorem variationMeasure_congr_ae (h : u =ᵐ[μ.restrict Ω] v) :
    variationMeasure μ Ω u = variationMeasure μ Ω v := by
  rw [variationMeasure, variationMeasure, gradFunctional_congr_ae h]

/-- Two finite measures `m₁ ≤ m₂` on open sets satisfy `m₁ ≤ m₂`. -/
theorem measure_le_of_forall_isOpen {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {m₁ m₂ : Measure X} [m₂.OuterRegular] (h : ∀ V, IsOpen V → m₁ V ≤ m₂ V) :
    m₁ ≤ m₂ := by
  refine Measure.le_iff.2 fun s _ ↦ ?_
  rw [s.measure_eq_iInf_isOpen m₂]
  exact le_iInf₂ fun V hV ↦ le_iInf fun hVo ↦ (measure_mono hV).trans (h V hVo)

/-- **Subadditivity**: `|D(u + v)| ≤ |Du| + |Dv|` as measures. -/
theorem variationMeasure_add_le (hu : MemBV μ Ω u) (hv : MemBV μ Ω v) :
    variationMeasure μ Ω (u + v) ≤ variationMeasure μ Ω u + variationMeasure μ Ω v := by
  have := hu.isFiniteMeasure_variationMeasure
  have := hv.isFiniteMeasure_variationMeasure
  refine measure_le_of_forall_isOpen fun V hV ↦ ?_
  have h (w : E → F) (hw : MemBV μ Ω w) := variationMeasure_apply_of_isOpen
    hw.locallyIntegrableOn ⟨V, hV⟩
  simp only [Opens.coe_mk] at h
  rw [add_apply, h _ (hu.add hv), h _ hu, h _ hv]
  exact variation_add_le (hu.locallyIntegrableOn.mono_set inter_subset_right)
    (hv.locallyIntegrableOn.mono_set inter_subset_right)

/-- `|D(c u)| = |c| |Du|` as measures. -/
theorem variationMeasure_const_smul (hu : MemBV μ Ω u) (c : ℝ) :
    variationMeasure μ Ω (c • u) = ‖c‖ₑ • variationMeasure μ Ω u := by
  have := hu.isFiniteMeasure_variationMeasure
  have := (hu.const_smul c).isFiniteMeasure_variationMeasure
  have : IsFiniteMeasure (‖c‖ₑ • variationMeasure μ Ω u) :=
    Measure.smul_finite _ eNorm_lt_top.ne
  refine Measure.OuterRegular.ext_isOpen fun V hV ↦ ?_
  have h (w : E → F) (hw : MemBV μ Ω w) := variationMeasure_apply_of_isOpen
    hw.locallyIntegrableOn ⟨V, hV⟩
  simp only [Opens.coe_mk] at h
  rw [smul_apply, h _ (hu.const_smul c), h _ hu, variation_const_smul, smul_eq_mul]

/-- **Locality**: on a smaller open set `Ω'` the measure `|Du|` is the restriction. -/
theorem variationMeasure_restrict (hu : MemBV μ Ω u) (h : Ω' ≤ Ω) :
    (variationMeasure μ Ω u).restrict Ω' = variationMeasure μ Ω' u := by
  have := hu.isFiniteMeasure_variationMeasure
  have := (hu.mono h).isFiniteMeasure_variationMeasure
  refine Measure.OuterRegular.ext_isOpen fun V hV ↦ ?_
  have h1 := variationMeasure_apply_of_isOpen hu.locallyIntegrableOn (⟨V, hV⟩ ⊓ Ω')
  have h2 := variationMeasure_apply_of_isOpen (hu.mono h).locallyIntegrableOn ⟨V, hV⟩
  rw [inf_assoc, inf_eq_left.2 h] at h1
  rw [Measure.restrict_apply hV.measurableSet]
  exact h1.trans h2.symm

/-! ### The polar decomposition and integration by parts -/

section Representation

variable [CompleteSpace F]

/-- The **polar density** `σ` of `Du`, with `Du = σ |Du|`. -/
def gradDensity (μ : Measure E) (Ω : Opens E) (u : E → F) : E → HSHom E F :=
  functionalDensity (gradFunctional μ Ω u)

/-- The density `σ` depends only on the a.e. class of `u`. -/
theorem gradDensity_congr_ae (h : u =ᵐ[μ.restrict Ω] v) :
    gradDensity μ Ω u = gradDensity μ Ω v := by
  rw [gradDensity, gradDensity, gradFunctional_congr_ae h]

/-- The **gradient measure** `Du = σ |Du|`, a vector measure with values in `Hom(E, F)`. -/
def gradMeasure (μ : Measure E) (Ω : Opens E) (u : E → F) : VectorMeasure E (HSHom E F) :=
  functionalVectorMeasure (gradFunctional μ Ω u)

/-- The polar density is strongly measurable. -/
theorem stronglyMeasurable_gradDensity : StronglyMeasurable (gradDensity μ Ω u) :=
  stronglyMeasurable_functionalDensity _

namespace MemBV

/-- `|σ| = 1` a.e. for `|Du|`. -/
theorem norm_gradDensity (hu : MemBV μ Ω u) :
    ∀ᵐ x ∂variationMeasure μ Ω u, ‖gradDensity μ Ω u x‖ = 1 :=
  have : IsFiniteMeasure (functionalMeasure (gradFunctional μ Ω u)) :=
    hu.isFiniteMeasure_variationMeasure
  norm_functionalDensity _

/-- The polar density is integrable for `|Du|`. -/
theorem integrable_gradDensity (hu : MemBV μ Ω u) :
    Integrable (gradDensity μ Ω u) (variationMeasure μ Ω u) :=
  have : IsFiniteMeasure (functionalMeasure (gradFunctional μ Ω u)) :=
    hu.isFiniteMeasure_variationMeasure
  integrable_functionalDensity _

/-- **Integration by parts against the measure `Du`**:
`∫_Ω ⟪u, div Φ⟫ dμ = -∫ ⟪σ, Φ⟫ d|Du|`. -/
theorem integral_inner_fieldDiv_eq (hu : MemBV μ Ω u) (Φ : 𝓓(Ω, HSHom E F)) :
    ∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ ∂μ =
      -∫ x, ⟪gradDensity μ Ω u x, Φ x⟫ ∂variationMeasure μ Ω u := by
  have : IsFiniteMeasure (functionalMeasure (gradFunctional μ Ω u)) :=
    hu.isFiniteMeasure_variationMeasure
  have h := apply_eq_integral_functionalDensity (gradFunctional μ Ω u) Φ
  rw [gradFunctional_apply hu.locallyIntegrableOn] at h
  rw [← neg_neg (∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ ∂μ), h]
  rfl

/-- The total variation of the vector measure `Du` is `|Du|`. -/
theorem variation_gradMeasure (hu : MemBV μ Ω u) :
    (gradMeasure μ Ω u).variation = variationMeasure μ Ω u :=
  have : IsFiniteMeasure (functionalMeasure (gradFunctional μ Ω u)) :=
    hu.isFiniteMeasure_variationMeasure
  variation_functionalVectorMeasure _

/-- The value of `Du` on a Borel set. -/
theorem gradMeasure_apply (hu : MemBV μ Ω u) {A : Set E} (hA : MeasurableSet A) :
    gradMeasure μ Ω u A = ∫ x in A, gradDensity μ Ω u x ∂variationMeasure μ Ω u :=
  have : IsFiniteMeasure (functionalMeasure (gradFunctional μ Ω u)) :=
    hu.isFiniteMeasure_variationMeasure
  functionalVectorMeasure_apply _ hA

omit [CompleteSpace F] in
/-- **Uniqueness of the gradient measure**: if `ν` is a finite measure and `g ∈ L¹(ν)` with
`∫_Ω ⟪u, div Φ⟫ dμ = -∫_Ω ⟪g, Φ⟫ dν` for all test fields, then `|Du| = |g| ν` on `Ω`. -/
theorem variationMeasure_eq_withDensity (hu : LocallyIntegrableOn u Ω μ) {ν : Measure E}
    [IsFiniteMeasureOnCompacts ν] {g : E → HSHom E F} (hg : IntegrableOn g Ω ν)
    (h : ∀ Φ : 𝓓(Ω, HSHom E F), ∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ ∂μ = -∫ x in Ω, ⟪g x, Φ x⟫ ∂ν) :
    variationMeasure μ Ω u = (ν.restrict Ω).withDensity fun x ↦ ‖g x‖ₑ :=
  functionalMeasure_eq_withDensity hg fun Φ ↦ by rw [gradFunctional_apply hu, h, neg_neg]

/-- **Integration by parts, scalar form**: `∫_Ω (∂_v φ) u dμ = -∫ φ σ(v) d|Du|` for a scalar test
function `φ`. -/
theorem setIntegral_fderiv_smul_eq (hu : MemBV μ Ω u) (φ : 𝓓(Ω, ℝ)) (v : E) :
    ∫ x in Ω, fderiv ℝ φ x v • u x ∂μ =
      -∫ x, φ x • HSHom.eval v (gradDensity μ Ω u x) ∂variationMeasure μ Ω u := by
  have hfin := hu.isFiniteMeasure_variationMeasure
  have hi : Integrable (fun x ↦ fderiv ℝ φ x v • u x) (μ.restrict Ω) := by
    obtain ⟨C, hC⟩ := (φ.hasCompactSupport.fderiv_apply ℝ v).exists_bound_of_continuous
      ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact hu.integrableOn.bdd_smul C ((φ.contDiff.continuous_fderiv
      (by simp)).clm_apply continuous_const).aestronglyMeasurable (.of_forall hC)
  have hj : Integrable (fun x ↦ φ x • HSHom.eval v (gradDensity μ Ω u x))
      (variationMeasure μ Ω u) := by
    obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
    exact ((HSHom.eval v).integrable_comp hu.integrable_gradDensity).bdd_smul C
      φ.continuous.aestronglyMeasurable (.of_forall hC)
  refine ext_inner_left ℝ fun c ↦ ?_
  let Φ : 𝓓(Ω, HSHom E F) := TestFunction.postcompCLM
    (ContinuousLinearMap.toSpanSingleton ℝ (HSHom.tensor v c)) φ
  have hΦ (x : E) : Φ x = φ x • HSHom.tensor v c := rfl
  have hdiv (x : E) : fieldDiv Φ x = fderiv ℝ φ x v • c :=
    fieldDiv_smul_tensor (φ.contDiff.differentiable (by simp) x) v c
  have h := hu.integral_inner_fieldDiv_eq Φ
  simp only [hdiv, hΦ, real_inner_smul_right, HSHom.inner_tensor] at h
  rw [inner_neg_right, ← integral_inner hi, ← integral_inner hj]
  simp only [real_inner_smul_right]
  simpa only [real_inner_comm] using h

end MemBV

end Representation

/-! ### Weakly differentiable functions -/

/-- **For `u ∈ W^{1,1}` the measure `|Du|` is `|∇u| dx`.** -/
theorem HasWeakFDeriv.variationMeasure_eq [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F]
    {Du : E → E →L[ℝ] F} (h : HasWeakFDeriv μ Ω u Du) (hD : IntegrableOn Du Ω μ) :
    variationMeasure μ Ω u =
      (μ.restrict Ω).withDensity fun x ↦ ‖HSHom.ofCLM E F (Du x)‖ₑ :=
  MemBV.variationMeasure_eq_withDensity (h.2 0).1
    ((HSHom.ofCLM E F).toContinuousLinearMap.integrable_comp hD)
    h.setIntegral_inner_fieldDiv_eq_neg

end PDEResLib
