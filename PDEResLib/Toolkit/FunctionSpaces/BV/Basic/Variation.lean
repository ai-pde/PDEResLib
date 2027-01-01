import PDEResLib.Toolkit.FunctionSpaces.BV.Basic.TestField
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDeriv
import PDEResLib.Toolkit.MeasureTheory.Lp.ENNRealEstimates
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The total variation of a function of several variables

Let `E` be a finite-dimensional real inner-product space with a measure `μ`, `Ω ⊆ E` open and `F`
a real inner-product space. The **total variation** of `u : E → F` on `Ω` is

  `|Du|(Ω) = sup { ∫_Ω ⟪u, div Φ⟫ ∂μ : Φ ∈ C_c^∞(Ω; Hom(E, F)), |Φ| ≤ 1 }`,

where `|Φ|` is the Frobenius norm. For `F = ℝ` this is the usual supremum of `∫ u div φ` over
vector fields `φ` with `|φ| ≤ 1` (`Basic/Real.lean`).

## Main definitions

* `PDEResLib.variation μ Ω u : ℝ≥0∞`: the total variation of `u` on `Ω`.
* `PDEResLib.MemBV μ Ω u`: `u ∈ BV(Ω; F)`, that is `u ∈ L¹(Ω)` and `|Du|(Ω) < ∞`.

## Main results

* `PDEResLib.ofReal_abs_integral_inner_fieldDiv_le`: `|∫_Ω ⟪u, div Φ⟫| ≤ C |Du|(Ω)` if `|Φ| ≤ C`.
* `PDEResLib.variation_add_le`, `PDEResLib.variation_const_smul`: the variation is a seminorm.
* `PDEResLib.variation_mono`: monotonicity in `Ω`.
* `PDEResLib.variation_clm_comp_le`: `|D(L ∘ u)|(Ω) ≤ ‖L‖ |Du|(Ω)`.
* `PDEResLib.variation_le_liminf`: **lower semicontinuity** of the variation under convergence in
  `L¹_loc(Ω)`; `PDEResLib.variation_le_liminf_of_tendsto_integral` assumes only convergence of the
  integrals against test functions.
* `PDEResLib.tendsto_integral_inner_of_tendsto_eLpNorm`: integrals `∫ ⟪f, g⟫` converge under
  convergence of `f` in `L¹`, for a bounded factor `g`.
* `PDEResLib.MemBV.of_tendsto`: an `L¹(Ω)` limit of functions of bounded variation, with bounded
  variations, is of bounded variation.

## Implementation notes

The supremum is meaningful for `u` locally integrable on `Ω`. For other `u` the integrals may be
Bochner junk values, so results carry the hypothesis `LocallyIntegrableOn u Ω μ` where it matters,
and it is part of `MemBV` (through `u ∈ L¹(Ω)`).
-/

open MeasureTheory TopologicalSpace Distributions Module Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {μ : Measure E} {Ω Ω' : Opens E} {u v : E → F}

/-- The **total variation** `|Du|(Ω)` of `u : E → F` on the open set `Ω`: the supremum of
`∫_Ω ⟪u, div Φ⟫ ∂μ` over the test fields `Φ` on `Ω` with values in the linear maps `E → F` and
Frobenius norm at most `1`. -/
def variation (μ : Measure E) (Ω : Opens E) (u : E → F) : ℝ≥0∞ :=
  ⨆ (Φ : 𝓓(Ω, HSHom E F)) (_ : ∀ x, ‖Φ x‖ ≤ 1),
    ENNReal.ofReal (∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ ∂μ)

/-- `u` is a function of **bounded variation** on `Ω`: `u ∈ L¹(Ω; F)` and `|Du|(Ω) < ∞`. -/
def MemBV (μ : Measure E) (Ω : Opens E) (u : E → F) : Prop :=
  MemLp u 1 (μ.restrict Ω) ∧ variation μ Ω u < ∞

/-! ### Testing against fields -/

/-- The integral of `⟪u, div Φ⟫` over `Ω` is its integral over the whole space. -/
theorem setIntegral_inner_fieldDiv_eq_integral (Φ : 𝓓(Ω, HSHom E F)) (u : E → F) :
    ∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ ∂μ = ∫ x, ⟪u x, fieldDiv Φ x⟫ ∂μ :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [← divTest_apply, image_eq_zero_of_notMem_tsupport fun h ↦
      hx ((divTest Φ).tsupport_subset h), inner_zero_right]

/-- Each admissible field bounds the variation from below. -/
theorem ofReal_integral_le_variation (Φ : 𝓓(Ω, HSHom E F)) (hΦ : ∀ x, ‖Φ x‖ ≤ 1) :
    ENNReal.ofReal (∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ ∂μ) ≤ variation μ Ω u :=
  le_iSup₂_of_le Φ hΦ le_rfl

/-- The variation is at most `C` iff every admissible integral is. -/
theorem variation_le_iff {C : ℝ≥0∞} : variation μ Ω u ≤ C ↔
    ∀ Φ : 𝓓(Ω, HSHom E F), (∀ x, ‖Φ x‖ ≤ 1) →
      ENNReal.ofReal (∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ ∂μ) ≤ C :=
  iSup₂_le_iff

/-- The divergence of `c • Φ`, paired with `u`. -/
theorem integral_inner_fieldDiv_smul (c : ℝ) (Φ : 𝓓(Ω, HSHom E F)) (u : E → F) :
    ∫ x in Ω, ⟪u x, fieldDiv (c • Φ : 𝓓(Ω, HSHom E F)) x⟫ ∂μ =
      c * ∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ ∂μ := by
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [← divTest_apply, divTest_smul, ← divTest_apply, FunLike.coe_smul, Pi.smul_apply,
    real_inner_smul_right]

/-- `|∫_Ω ⟪u, div Φ⟫| ≤ C |Du|(Ω)` for a test field with `|Φ| ≤ C`. -/
theorem ofReal_abs_integral_inner_fieldDiv_le {C : ℝ} (Φ : 𝓓(Ω, HSHom E F))
    (hΦ : ∀ x, ‖Φ x‖ ≤ C) :
    ENNReal.ofReal |∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ ∂μ| ≤ ENNReal.ofReal C * variation μ Ω u := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hΦ 0)
  rcases hC.eq_or_lt with rfl | hC
  · have h0 : Φ = (0 : ℝ) • Φ := by
      refine TestFunction.ext fun x ↦ ?_
      simpa using hΦ x
    rw [h0, integral_inner_fieldDiv_smul]
    simp
  · have aux : ∀ c : ℝ, |c| = C⁻¹ → ENNReal.ofReal
        (c * ∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ ∂μ) ≤ variation μ Ω u := fun c hc ↦ by
      rw [← integral_inner_fieldDiv_smul]
      refine ofReal_integral_le_variation _ fun x ↦ ?_
      rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, hc, inv_mul_le_iff₀ hC,
        mul_one]
      exact hΦ x
    set I := ∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ ∂μ
    have h : ENNReal.ofReal (C⁻¹ * |I|) ≤ variation μ Ω u := by
      rcases abs_choice I with h | h
      · rw [h]
        exact aux _ (abs_of_pos (inv_pos.2 hC))
      · rw [h, mul_neg, ← neg_mul]
        exact aux _ (by rw [abs_neg, abs_of_pos (inv_pos.2 hC)])
    calc ENNReal.ofReal |I| = ENNReal.ofReal C * ENNReal.ofReal (C⁻¹ * |I|) := by
          rw [← ENNReal.ofReal_mul hC.le, mul_inv_cancel_left₀ hC.ne']
      _ ≤ _ := by gcongr

/-- `|∫_Ω ⟪u, div Φ⟫| ≤ |Du|(Ω)` for an admissible field. -/
theorem ofReal_abs_integral_inner_fieldDiv_le_variation (Φ : 𝓓(Ω, HSHom E F))
    (hΦ : ∀ x, ‖Φ x‖ ≤ 1) :
    ENNReal.ofReal |∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ ∂μ| ≤ variation μ Ω u := by
  simpa using ofReal_abs_integral_inner_fieldDiv_le (u := u) (μ := μ) Φ hΦ

/-! ### The variation is a seminorm -/

/-- The variation depends only on the a.e. class of `u` on `Ω`. -/
theorem variation_congr_ae (h : u =ᵐ[μ.restrict Ω] v) : variation μ Ω u = variation μ Ω v := by
  refine iSup_congr fun Φ ↦ iSup_congr fun _ ↦ congrArg _ (integral_congr_ae ?_)
  filter_upwards [h] with x hx
  rw [hx]

/-- The zero function has variation `0`. -/
@[simp]
theorem variation_zero : variation μ Ω (0 : E → F) = 0 := by
  simp [variation]

/-- `|D(c u)|(Ω) ≤ |c| |Du|(Ω)`. -/
theorem variation_const_smul_le (c : ℝ) : variation μ Ω (c • u) ≤ ‖c‖ₑ * variation μ Ω u := by
  refine variation_le_iff.2 fun Φ hΦ ↦ ?_
  simp only [Pi.smul_apply, real_inner_smul_left, integral_const_mul]
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _), ← Real.norm_eq_abs c, ofReal_norm]
  gcongr
  exact ofReal_abs_integral_inner_fieldDiv_le_variation Φ hΦ

/-- `|D(c u)|(Ω) = |c| |Du|(Ω)`. -/
theorem variation_const_smul (c : ℝ) : variation μ Ω (c • u) = ‖c‖ₑ * variation μ Ω u := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  refine (variation_const_smul_le c).antisymm ?_
  have h := variation_const_smul_le (μ := μ) (Ω := Ω) (u := c • u) c⁻¹
  rw [inv_smul_smul₀ hc] at h
  calc ‖c‖ₑ * variation μ Ω u ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * variation μ Ω (c • u)) := by gcongr
    _ = variation μ Ω (c • u) := by
      rw [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hc, eNorm_one, one_mul]

/-- The variation is invariant under negation. -/
@[simp]
theorem variation_neg : variation μ Ω (-u) = variation μ Ω u := by
  simpa using variation_const_smul (μ := μ) (Ω := Ω) (u := u) (-1)

section Measurable

variable [OpensMeasurableSpace E]

/-- **Triangle inequality** `|D(u + v)|(Ω) ≤ |Du|(Ω) + |Dv|(Ω)`. -/
theorem variation_add_le (hu : LocallyIntegrableOn u Ω μ) (hv : LocallyIntegrableOn v Ω μ) :
    variation μ Ω (u + v) ≤ variation μ Ω u + variation μ Ω v := by
  refine variation_le_iff.2 fun Φ hΦ ↦ ?_
  simp only [Pi.add_apply, inner_add_left]
  rw [integral_add (integrable_inner_fieldDiv hu Φ).integrableOn
    (integrable_inner_fieldDiv hv Φ).integrableOn]
  exact ENNReal.ofReal_add_le.trans
    (add_le_add (ofReal_integral_le_variation Φ hΦ) (ofReal_integral_le_variation Φ hΦ))

/-- `|D(u - v)|(Ω) ≤ |Du|(Ω) + |Dv|(Ω)`. -/
theorem variation_sub_le (hu : LocallyIntegrableOn u Ω μ) (hv : LocallyIntegrableOn v Ω μ) :
    variation μ Ω (u - v) ≤ variation μ Ω u + variation μ Ω v := by
  simpa only [sub_eq_add_neg, variation_neg] using variation_add_le hu hv.neg

/-- The variation of a finite sum is at most the sum of the variations. -/
theorem variation_finset_sum_le {ι : Type*} (s : Finset ι) {w : ι → E → F}
    (hw : ∀ i ∈ s, LocallyIntegrableOn (w i) Ω μ) :
    variation μ Ω (fun x ↦ ∑ i ∈ s, w i x) ≤ ∑ i ∈ s, variation μ Ω (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (variation_zero (μ := μ) (Ω := Ω) (F := F)).le
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : ∀ j ∈ s, LocallyIntegrableOn (w j) Ω μ := fun j hj ↦
      hw j (Finset.mem_insert_of_mem hj)
    exact (variation_add_le (hw i (Finset.mem_insert_self i s))
      (locallyIntegrableOn_finset_sum s hs)).trans (add_le_add_right (ih hs) _)

end Measurable

/-- The variation is monotone in the open set. -/
theorem variation_mono (h : Ω' ≤ Ω) : variation μ Ω' u ≤ variation μ Ω u := by
  refine variation_le_iff.2 fun Φ hΦ ↦ ?_
  let Ψ : 𝓓(Ω, HSHom E F) :=
    ⟨Φ, Φ.contDiff, Φ.hasCompactSupport, Φ.tsupport_subset.trans h⟩
  have := ofReal_integral_le_variation (u := u) (μ := μ) Ψ hΦ
  rw [setIntegral_inner_fieldDiv_eq_integral] at this ⊢
  exact this

/-- Composition with a continuous linear map on the values: `|D(L ∘ u)|(Ω) ≤ ‖L‖ |Du|(Ω)`. -/
theorem variation_clm_comp_le [CompleteSpace F] [CompleteSpace G] (L : F →L[ℝ] G) (u : E → F) :
    variation μ Ω (fun x ↦ L (u x)) ≤ ‖L‖ₑ * variation μ Ω u := by
  refine variation_le_iff.2 fun Φ hΦ ↦ ?_
  let Ψ : 𝓓(Ω, HSHom E F) :=
    TestFunction.postcompCLM (HSHom.postcomp (ContinuousLinearMap.adjoint L)) Φ
  have hΨ : ∀ x, ‖Ψ x‖ ≤ ‖L‖ := fun x ↦ by
    refine (HSHom.norm_postcomp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_right (norm_nonneg _) (hΦ x)
  have e : ∀ x, ⟪L (u x), fieldDiv Φ x⟫ = ⟪u x, fieldDiv Ψ x⟫ := fun x ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← fieldDiv_postcomp _
      (Φ.contDiff.differentiable (by simp) x)]
    rfl
  simp only [e]
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  simpa only [ofReal_norm] using ofReal_abs_integral_inner_fieldDiv_le (u := u) (μ := μ) Ψ hΨ

/-! ### Lower semicontinuity -/

section LowerSemicontinuity

variable {ι : Type*} {l : Filter ι} {w : ι → E → F}

/-- **Lower semicontinuity of the variation**, under convergence of the integrals against test
functions (convergence as distributions). -/
theorem variation_le_liminf_of_tendsto_integral
    (h : ∀ ψ : 𝓓(Ω, F), Tendsto (fun i ↦ ∫ x in Ω, ⟪w i x, ψ x⟫ ∂μ) l
      (𝓝 (∫ x in Ω, ⟪u x, ψ x⟫ ∂μ))) :
    variation μ Ω u ≤ liminf (fun i ↦ variation μ Ω (w i)) l := by
  rcases l.eq_or_neBot with rfl | hl
  · simp [liminf_bot]
  refine variation_le_iff.2 fun Φ hΦ ↦ ?_
  have := (ENNReal.continuous_ofReal.tendsto _).comp (h (divTest Φ))
  simp only [divTest_apply] at this
  rw [← this.liminf_eq]
  exact liminf_le_liminf (.of_forall fun i ↦ ofReal_integral_le_variation Φ hΦ)

variable [OpensMeasurableSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [OpensMeasurableSpace E] in
/-- Integrals against a bounded function converge along sequences converging in `L¹`. -/
theorem tendsto_integral_inner_of_tendsto_eLpNorm {X F ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ν : Measure X} {l : Filter ι}
    {w : ι → X → F} {u k : X → F} (hw : ∀ i, Integrable (w i) ν) (hu : Integrable u ν)
    (h : Tendsto (fun i ↦ eLpNorm (w i - u) 1 ν) l (𝓝 0)) (hk : AEStronglyMeasurable k ν) {C : ℝ}
    (hC : ∀ᵐ x ∂ν, ‖k x‖ ≤ C) :
    Tendsto (fun i ↦ ∫ x, ⟪w i x, k x⟫ ∂ν) l (𝓝 (∫ x, ⟪u x, k x⟫ ∂ν)) := by
  have hi {f : X → F} (hf : Integrable f ν) : Integrable (fun x ↦ ⟪f x, k x⟫) ν := by
    refine (hf.norm.mul_const C).mono' (hf.aestronglyMeasurable.inner hk) (hC.mono fun x hx ↦ ?_)
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (by gcongr)
  refine tendsto_integral_of_L1' _ (.of_forall fun i ↦ hi (hw i)) <|
    tendsto_zero_of_le_const_mul (ENNReal.ofReal_ne_top (r := C)) h <| .of_forall fun i ↦
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hi (hw i)).sub (hi hu)).aestronglyMeasurable
        (hC.mono fun x hx ↦ ?_) 1
  rw [Pi.sub_apply, ← inner_sub_left, mul_comm]
  exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (by gcongr; rfl)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- Convergence in `L¹_loc(Ω)` implies convergence of the integrals against test functions. -/
theorem tendsto_integral_inner_testFunction [NormedSpace ℝ E]
    (hw : ∀ i, LocallyIntegrableOn (w i) Ω μ)
    (hu : LocallyIntegrableOn u Ω μ)
    (h : ∀ K ⊆ (Ω : Set E), IsCompact K →
      Tendsto (fun i ↦ eLpNorm (w i - u) 1 (μ.restrict K)) l (𝓝 0)) (ψ : 𝓓(Ω, F)) :
    Tendsto (fun i ↦ ∫ x in Ω, ⟪w i x, ψ x⟫ ∂μ) l (𝓝 (∫ x in Ω, ⟪u x, ψ x⟫ ∂μ)) := by
  obtain ⟨C, hC⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  have hKc : IsCompact (tsupport ψ) := ψ.hasCompactSupport
  have e (f : E → F) : ∫ x in Ω, ⟪f x, ψ x⟫ ∂μ = ∫ x in tsupport ψ, ⟪f x, ψ x⟫ ∂μ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet ψ.tsupport_subset
      fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx.2]
  simp only [e]
  exact tendsto_integral_inner_of_tendsto_eLpNorm
    (fun i ↦ (hw i).integrableOn_compact_subset ψ.tsupport_subset hKc)
    (hu.integrableOn_compact_subset ψ.tsupport_subset hKc) (h _ ψ.tsupport_subset hKc)
    (ψ.continuous.stronglyMeasurable_of_hasCompactSupport ψ.hasCompactSupport).aestronglyMeasurable
    (.of_forall hC)

/-- **Lower semicontinuity of the variation** under convergence in `L¹_loc(Ω)`:
`|Du|(Ω) ≤ lim inf |Dwᵢ|(Ω)`. -/
theorem variation_le_liminf (hw : ∀ i, LocallyIntegrableOn (w i) Ω μ)
    (hu : LocallyIntegrableOn u Ω μ)
    (h : ∀ K ⊆ (Ω : Set E), IsCompact K →
      Tendsto (fun i ↦ eLpNorm (w i - u) 1 (μ.restrict K)) l (𝓝 0)) :
    variation μ Ω u ≤ liminf (fun i ↦ variation μ Ω (w i)) l :=
  variation_le_liminf_of_tendsto_integral (tendsto_integral_inner_testFunction hw hu h)

end LowerSemicontinuity

/-! ### Functions of bounded variation -/

namespace MemBV

/-- A function of bounded variation is integrable. -/
theorem memLp (h : MemBV μ Ω u) : MemLp u 1 (μ.restrict Ω) := h.1

/-- A function of bounded variation has finite variation. -/
theorem variation_lt_top (h : MemBV μ Ω u) : variation μ Ω u < ∞ := h.2

/-- A function of bounded variation is integrable on `Ω`. -/
theorem integrableOn (h : MemBV μ Ω u) : IntegrableOn u Ω μ := memLp_one_iff_integrable.1 h.1

/-- A function of bounded variation is locally integrable on `Ω`. -/
theorem locallyIntegrableOn (h : MemBV μ Ω u) : LocallyIntegrableOn u Ω μ :=
  h.integrableOn.locallyIntegrableOn

/-- Bounded variation depends only on the a.e. class on `Ω`. -/
theorem congr_ae (h : MemBV μ Ω u) (e : u =ᵐ[μ.restrict Ω] v) : MemBV μ Ω v :=
  ⟨h.1.ae_eq e, (variation_congr_ae e).symm.trans_lt h.2⟩

/-- The zero function has bounded variation. -/
theorem zero : MemBV μ Ω (0 : E → F) := ⟨MemLp.zero, by simp⟩

/-- Bounded variation is preserved by scalar multiplication. -/
theorem const_smul (h : MemBV μ Ω u) (c : ℝ) : MemBV μ Ω (c • u) :=
  ⟨h.1.const_smul c, (variation_const_smul c).trans_lt (ENNReal.mul_lt_top eNorm_lt_top h.2)⟩

/-- Bounded variation is preserved by negation. -/
theorem neg (h : MemBV μ Ω u) : MemBV μ Ω (-u) := ⟨h.1.neg, variation_neg.trans_lt h.2⟩

/-- Bounded variation passes to smaller open sets. -/
theorem mono (h : MemBV μ Ω u) (hΩ : Ω' ≤ Ω) : MemBV μ Ω' u :=
  ⟨h.1.mono_measure (Measure.restrict_mono hΩ le_rfl), (variation_mono hΩ).trans_lt h.2⟩

/-- Bounded variation is preserved by continuous linear maps on the values. -/
theorem clm_comp [CompleteSpace F] [CompleteSpace G] (h : MemBV μ Ω u) (L : F →L[ℝ] G) :
    MemBV μ Ω (fun x ↦ L (u x)) :=
  ⟨L.comp_memLp' h.1,
    (variation_clm_comp_le L u).trans_lt (ENNReal.mul_lt_top eNorm_lt_top h.2)⟩

variable [OpensMeasurableSpace E]

/-- The sum of two functions of bounded variation has bounded variation. -/
theorem add (hu : MemBV μ Ω u) (hv : MemBV μ Ω v) : MemBV μ Ω (u + v) :=
  ⟨hu.1.add hv.1, (variation_add_le hu.locallyIntegrableOn hv.locallyIntegrableOn).trans_lt
    (ENNReal.add_lt_top.2 ⟨hu.2, hv.2⟩)⟩

/-- The difference of two functions of bounded variation has bounded variation. -/
theorem sub (hu : MemBV μ Ω u) (hv : MemBV μ Ω v) : MemBV μ Ω (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- An `L¹(Ω)` limit of functions of bounded variation whose variations are bounded by `C` has
variation at most `C`; in particular it is of bounded variation. -/
theorem of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {w : ι → E → F} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hw : ∀ i, MemBV μ Ω (w i)) (hwC : ∀ᶠ i in l, variation μ Ω (w i) ≤ C)
    (hu : MemLp u 1 (μ.restrict Ω))
    (h : Tendsto (fun i ↦ eLpNorm (w i - u) 1 (μ.restrict Ω)) l (𝓝 0)) :
    MemBV μ Ω u ∧ variation μ Ω u ≤ C := by
  have hle : variation μ Ω u ≤ C := by
    refine (variation_le_liminf (fun i ↦ (hw i).locallyIntegrableOn)
      (IntegrableOn.locallyIntegrableOn (memLp_one_iff_integrable.1 hu))
      fun K hK _ ↦ tendsto_nhds_bot_mono' h fun i ↦
        eLpNorm_mono_measure _ (Measure.restrict_mono hK le_rfl)).trans ?_
    exact liminf_le_of_frequently_le' hwC.frequently
  exact ⟨⟨hu, hle.trans_lt hC.lt_top⟩, hle⟩

end MemBV

/-- `u` has bounded variation iff every coordinate in an orthonormal basis of `F` does. -/
theorem memBV_iff_forall_inner [OpensMeasurableSpace E] [FiniteDimensional ℝ F] {κ : Type*}
    [Fintype κ] (c : OrthonormalBasis κ ℝ F) :
    MemBV μ Ω u ↔ ∀ j, MemBV μ Ω (fun x ↦ ⟪c j, u x⟫) := by
  refine ⟨fun h j ↦ h.clm_comp (innerSL ℝ (c j)), fun h ↦ ?_⟩
  have e : u = fun x ↦ ∑ j, ⟪c j, u x⟫ • c j := funext fun x ↦ (c.sum_repr' (u x)).symm
  have hj : ∀ j, MemBV μ Ω (fun x ↦ ⟪c j, u x⟫ • c j) := fun j ↦
    (h j).clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (c j))
  rw [e]
  refine ⟨memLp_finsetSum _ fun j _ ↦ (hj j).1, ?_⟩
  exact (variation_finset_sum_le _ fun j _ ↦ (hj j).locallyIntegrableOn).trans_lt
    (ENNReal.sum_lt_top.2 fun j _ ↦ (hj j).2)

end PDEResLib
