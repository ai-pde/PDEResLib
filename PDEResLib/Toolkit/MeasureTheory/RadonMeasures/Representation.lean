import PDEResLib.Toolkit.FunctionSpaces.BV.Basic.Duality
import PDEResLib.Toolkit.MeasureTheory.RadonMeasures.FunctionalMass
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-!
# Riesz representation of linear functionals on vector-valued test functions

Let `Ω` be open in a finite-dimensional space `E`, `H` a real Hilbert space and `L` a linear
functional on `𝓓(Ω; H)` whose measure `|L|` (`PDEResLib.functionalMeasure`) is finite. Then there is
a density `σ : E → H` with `|σ| = 1` a.e. for `|L|` and `L Φ = ∫ ⟪σ, Φ⟫ d|L|` for every `Φ`. So `L`
is the vector measure `σ |L|`, with total variation `|L|`.

## Main definitions

* `PDEResLib.functionalDensity L`: the density `σ` (the *polar density*).
* `PDEResLib.functionalVectorMeasure L`: the `H`-valued measure `σ |L|`.

## Main results

* `PDEResLib.denseRange_testFunction_toLp_two`: test functions on `Ω` are dense in `L²(ν; H)` for a
  finite measure `ν` concentrated on `Ω`.
* `PDEResLib.exists_functionalDensity`, `PDEResLib.apply_eq_integral_functionalDensity`,
  `PDEResLib.norm_functionalDensity`: the representation theorem.
* `PDEResLib.abs_apply_le_integral_functionalMeasure`: `|L Φ| ≤ ∫ |Φ| d|L|`.
* `PDEResLib.functionalMeasure_eq_withDensity`: if `L Φ = ∫_Ω ⟪g, Φ⟫ dm` with `g` integrable,
  then `|L| = |g| m` on `Ω`.
* `PDEResLib.functionalDensity_ae_eq`: uniqueness of the polar decomposition.
* `PDEResLib.variation_functionalVectorMeasure`: the variation of `σ |L|` is `|L|`.

## Proof

By `PDEResLib.abs_apply_le_two_mul_integral`, `L` is continuous for the norm of `L²(|L|; H)`, where
test functions are dense, so the Riesz theorem in this Hilbert space gives `σ`. For open `V` the
mass of `L` on `V` is `∫_V |σ| d|L|` by duality, hence `|σ| |L| = |L|` and `|σ| = 1` a.e.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Ω : Opens E}

/-! ### Test functions in `L²(ν)` -/

omit [FiniteDimensional ℝ E] in
/-- Test functions are in `L²(ν; H)`. -/
theorem memLp_two_testFunction {ν : Measure E} [IsFiniteMeasureOnCompacts ν] (Φ : 𝓓(Ω, H)) :
    MemLp Φ 2 ν :=
  Φ.continuous.memLp_of_hasCompactSupport Φ.hasCompactSupport

/-- The class of a test function in `L²(ν; H)`, as a linear map. -/
def testToL2 (ν : Measure E) [IsFiniteMeasureOnCompacts ν] (Ω : Opens E) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] : 𝓓(Ω, H) →ₗ[ℝ] Lp H 2 ν where
  toFun Φ := (memLp_two_testFunction Φ).toLp Φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℝ E] in
/-- `testToL2 ν Ω H Φ` is a.e. `Φ`. -/
theorem coeFn_testToL2 (ν : Measure E) [IsFiniteMeasureOnCompacts ν] (Φ : 𝓓(Ω, H)) :
    testToL2 ν Ω H Φ =ᵐ[ν] Φ :=
  (memLp_two_testFunction Φ).coeFn_toLp

/-- **Test functions on `Ω` are dense in `L²(ν; H)`**, for a finite measure `ν` concentrated on the
open set `Ω`. -/
theorem denseRange_testFunction_toLp_two [CompleteSpace H] (ν : Measure E) [IsFiniteMeasure ν]
    (hν : ν (Ω : Set E)ᶜ = 0) : DenseRange (testToL2 ν Ω H) := by
  have hres : ν.restrict Ω = ν := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hν)
  have h : (LinearMap.range (testToL2 ν Ω H)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro g hg
    have hgi : Integrable g ν := (Lp.memLp g).integrable one_le_two
    have h0 : ∫⁻ x in Ω, ‖g x‖ₑ ∂ν ≤ 0 := by
      refine lintegral_eNorm_le_of_forall_testFunction (hgi.locallyIntegrable.locallyIntegrableOn _)
        fun Φ _ ↦ ?_
      have h1 := (Submodule.mem_orthogonal' _ _).1 hg _ (LinearMap.mem_range_self _ Φ)
      rw [L2.inner_def] at h1
      have h2 : ∫ x in Ω, ⟪g x, Φ x⟫ ∂ν = 0 := by
        rw [hres, ← h1]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_testToL2 ν Φ] with x hx
        rw [hx]
      rw [h2, ENNReal.ofReal_zero]
    rw [hres, nonpos_iff_eq_zero, lintegral_eq_zero_iff' hgi.aestronglyMeasurable.eNorm] at h0
    refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
    filter_upwards [h0] with x hx
    simpa using hx
  have h' := congrArg (fun S : Submodule ℝ (Lp H 2 ν) ↦ (S : Set (Lp H 2 ν))) h
  rw [DenseRange, dense_iff_closure_eq]
  simpa only [Submodule.topologicalClosure_coe, LinearMap.coe_range, Submodule.top_coe] using h'

/-! ### Functionals given by a density -/

/-- The mass of `Φ ↦ ∫_Ω ⟪g, Φ⟫ dm` on an open set `V ⊆ Ω` is `∫_V |g| dm`. -/
theorem functionalMass_eq_setLIntegral {m : Measure E} [IsFiniteMeasureOnCompacts m] {g : E → H}
    (hg : LocallyIntegrableOn g Ω m) {L : 𝓓(Ω, H) →ₗ[ℝ] ℝ}
    (hL : ∀ Φ, L Φ = ∫ x in Ω, ⟪g x, Φ x⟫ ∂m) (V : Opens E) (hV : V ≤ Ω) :
    functionalMass L V = ∫⁻ x in V, ‖g x‖ₑ ∂m := by
  have hint (Φ : 𝓓(Ω, H)) (h : tsupport Φ ⊆ V) :
      ∫ x in Ω, ⟪g x, Φ x⟫ ∂m = ∫ x in V, ⟪g x, Φ x⟫ ∂m :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hV fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hx.2 (h h'), inner_zero_right]
  refine le_antisymm (functionalMass_le_iff.2 fun Φ hΦV hΦ ↦ ?_) ?_
  · rw [hL, hint Φ hΦV]
    exact ofReal_integral_inner_le_lintegral_eNorm hΦ
  · refine lintegral_eNorm_le_of_forall_testFunction (hg.mono_set hV) fun Ψ hΨ ↦ ?_
    let Φ : 𝓓(Ω, H) := ⟨Ψ, Ψ.contDiff, Ψ.hasCompactSupport, Ψ.tsupport_subset.trans hV⟩
    have h := ofReal_apply_le_functionalMass (L := L) (Φ := Φ) (V := V) Ψ.tsupport_subset hΨ
    rwa [hL, hint Φ Ψ.tsupport_subset] at h

/-- **The measure of a functional with density**: if `L Φ = ∫_Ω ⟪g, Φ⟫ dm` with `g` integrable on
`Ω`, then `|L| = |g| m` on `Ω`. -/
theorem functionalMeasure_eq_withDensity {m : Measure E} [IsFiniteMeasureOnCompacts m] {g : E → H}
    (hg : IntegrableOn g Ω m) {L : 𝓓(Ω, H) →ₗ[ℝ] ℝ}
    (hL : ∀ Φ, L Φ = ∫ x in Ω, ⟪g x, Φ x⟫ ∂m) :
    functionalMeasure L = (m.restrict Ω).withDensity fun x ↦ ‖g x‖ₑ := by
  have hfin : IsFiniteMeasure ((m.restrict Ω).withDensity fun x ↦ ‖g x‖ₑ) :=
    isFiniteMeasure_withDensity hg.2.ne
  have hopen (V : Set E) (hV : IsOpen V) :
      functionalMeasure L V = (m.restrict Ω).withDensity (fun x ↦ ‖g x‖ₑ) V := by
    have h := functionalMass_eq_setLIntegral hg.locallyIntegrableOn hL (⟨V, hV⟩ ⊓ Ω) inf_le_right
    rw [Opens.coe_inf, Opens.coe_mk] at h
    rw [functionalMeasure_apply_of_isOpen hV, ← functionalMass_inter, h,
      withDensity_apply _ hV.measurableSet, Measure.restrict_restrict hV.measurableSet]
  have : IsFiniteMeasure (functionalMeasure L) :=
    ⟨by rw [hopen _ isOpen_univ]; exact measure_lt_top _ _⟩
  exact Measure.OuterRegular.ext_isOpen fun V hV ↦ hopen V hV

/-! ### The representation theorem -/

variable [CompleteSpace H]

/-- **Riesz representation theorem** for linear functionals on `𝓓(Ω; H)` with finite measure:
`L Φ = ∫ ⟪σ, Φ⟫ d|L|` with `|σ| = 1` a.e. -/
theorem exists_functionalDensity (L : 𝓓(Ω, H) →ₗ[ℝ] ℝ) [IsFiniteMeasure (functionalMeasure L)] :
    ∃ σ : E → H, StronglyMeasurable σ ∧ (∀ᵐ x ∂functionalMeasure L, ‖σ x‖ = 1) ∧
      ∀ Φ, L Φ = ∫ x, ⟪σ x, Φ x⟫ ∂functionalMeasure L := by
  set ν := functionalMeasure L with hνdef
  have hdense := denseRange_testFunction_toLp_two (H := H) ν (functionalMeasure_compl L)
  -- continuity of `L` for the `L²` norm
  have hbound : ∃ C, ∀ Φ, ‖L Φ‖ ≤ C * ‖testToL2 ν Ω H Φ‖ := by
    refine ⟨2 * ‖(memLp_const (1 : ℝ) : MemLp (fun _ : E ↦ (1 : ℝ)) 2 ν).toLp _‖, fun Φ ↦ ?_⟩
    have h1 := abs_apply_le_two_mul_integral (L := L) Φ
    have hn : MemLp (fun x ↦ ‖Φ x‖) 2 ν := (memLp_two_testFunction Φ).norm
    have h2 := real_inner_le_norm (hn.toLp _)
      ((memLp_const (1 : ℝ) : MemLp (fun _ : E ↦ (1 : ℝ)) 2 ν).toLp _)
    have h3 : ⟪hn.toLp _, (memLp_const (1 : ℝ) : MemLp (fun _ : E ↦ (1 : ℝ)) 2 ν).toLp _⟫ =
        ∫ x, ‖Φ x‖ ∂ν := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hn.coeFn_toLp, (memLp_const (1 : ℝ) :
        MemLp (fun _ : E ↦ (1 : ℝ)) 2 ν).coeFn_toLp] with x h1 h2
      rw [h1, h2]
      simp
    have h4 : ‖hn.toLp _‖ = ‖testToL2 ν Ω H Φ‖ := by
      change _ = ‖(memLp_two_testFunction Φ).toLp Φ‖
      rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _
        (memLp_two_testFunction Φ).aestronglyMeasurable]
    rw [h3, h4] at h2
    rw [Real.norm_eq_abs]
    linarith
  set Λ : Lp H 2 ν →L[ℝ] ℝ := LinearMap.extendOfNorm L (testToL2 ν Ω H)
  have hΛ (Φ) : Λ (testToL2 ν Ω H Φ) = L Φ := LinearMap.extendOfNorm_eq hdense hbound Φ
  set s : Lp H 2 ν := (InnerProductSpace.toDual ℝ _).symm Λ
  have hs (Φ) : L Φ = ∫ x, ⟪s x, Φ x⟫ ∂ν := by
    rw [← hΛ, ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_testToL2 ν Φ] with x hx
    rw [hx]
  have hsi : Integrable s ν := (Lp.memLp s).integrable one_le_two
  have hres : ν.restrict Ω = ν := functionalMeasure_restrict L
  -- the density has norm one
  have hν : ν = ν.withDensity fun x ↦ ‖s x‖ₑ := by
    have := functionalMeasure_eq_withDensity (m := ν) (L := L) (g := s) hsi.integrableOn
      fun Φ ↦ by rw [hres, hs]
    rwa [hres] at this
  have h1 : (fun x ↦ ‖s x‖ₑ) =ᵐ[ν] fun _ ↦ 1 := by
    refine (withDensity_eq_iff_of_sigmaFinite hsi.aestronglyMeasurable.eNorm
      aemeasurable_const).1 ?_
    rw [← hν]
    exact (withDensity_one).symm
  refine ⟨s, Lp.stronglyMeasurable s, ?_, hs⟩
  filter_upwards [h1] with x hx
  rw [← toReal_eNorm, hx, ENNReal.toReal_one]

/-- The **polar density** `σ` of a linear functional `L` on `𝓓(Ω; H)` with finite measure:
`L = σ |L|` with `|σ| = 1`. It is `0` if `|L|` is not finite. -/
def functionalDensity (L : 𝓓(Ω, H) →ₗ[ℝ] ℝ) : E → H :=
  open scoped Classical in
  if _h : IsFiniteMeasure (functionalMeasure L) then (exists_functionalDensity L).choose else 0

variable (L : 𝓓(Ω, H) →ₗ[ℝ] ℝ)

/-- The polar density is strongly measurable. -/
theorem stronglyMeasurable_functionalDensity : StronglyMeasurable (functionalDensity L) := by
  unfold functionalDensity
  split_ifs with h
  · exact (exists_functionalDensity L).choose_spec.1
  · exact stronglyMeasurable_zero

variable [hfin : IsFiniteMeasure (functionalMeasure L)]

/-- The polar density has norm `1` almost everywhere for `|L|`. -/
theorem norm_functionalDensity : ∀ᵐ x ∂functionalMeasure L, ‖functionalDensity L x‖ = 1 := by
  rw [functionalDensity, dite_eq_left hfin]
  exact (exists_functionalDensity L).choose_spec.2.1

/-- **Riesz representation**: `L Φ = ∫ ⟪σ, Φ⟫ d|L|`. -/
theorem apply_eq_integral_functionalDensity (Φ : 𝓓(Ω, H)) :
    L Φ = ∫ x, ⟪functionalDensity L x, Φ x⟫ ∂functionalMeasure L := by
  rw [functionalDensity, dite_eq_left hfin]
  exact (exists_functionalDensity L).choose_spec.2.2 Φ

/-- The polar density is integrable. -/
theorem integrable_functionalDensity :
    Integrable (functionalDensity L) (functionalMeasure L) :=
  Integrable.of_bound (stronglyMeasurable_functionalDensity L).aestronglyMeasurable 1
    ((norm_functionalDensity L).mono fun _ h ↦ h.le)

/-- `|L Φ| ≤ ∫ |Φ| d|L|`. -/
theorem abs_apply_le_integral_functionalMeasure (Φ : 𝓓(Ω, H)) :
    |L Φ| ≤ ∫ x, ‖Φ x‖ ∂functionalMeasure L := by
  rw [apply_eq_integral_functionalDensity, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    (Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport).norm ?_
  filter_upwards [norm_functionalDensity L] with x hx
  simpa [hx] using norm_inner_le_norm (𝕜 := ℝ) (functionalDensity L x) (Φ x)

omit [CompleteSpace H] in
/-- Two integrable densities with the same integrals against test functions on `Ω` agree a.e. -/
theorem ae_eq_of_forall_integral_inner_testFunction {ν : Measure E}
    [IsFiniteMeasureOnCompacts ν]
    {f g : E → H} (hf : IntegrableOn f Ω ν) (hg : IntegrableOn g Ω ν)
    (h : ∀ Φ : 𝓓(Ω, H), ∫ x in Ω, ⟪f x, Φ x⟫ ∂ν = ∫ x in Ω, ⟪g x, Φ x⟫ ∂ν) :
    f =ᵐ[ν.restrict Ω] g := by
  have h0 : ∫⁻ x in Ω, ‖(f - g) x‖ₑ ∂ν ≤ 0 := by
    refine lintegral_eNorm_le_of_forall_testFunction (hf.sub hg).locallyIntegrableOn fun Φ _ ↦ ?_
    simp only [Pi.sub_apply, inner_sub_left]
    have hi {k : E → H} (hk : IntegrableOn k Ω ν) :
        Integrable (fun x ↦ ⟪k x, Φ x⟫) (ν.restrict Ω) :=
      ((Φ.integrable_bilin (innerSL ℝ) hk.locallyIntegrableOn).congr
        (.of_forall fun x ↦ real_inner_comm _ _)).integrableOn
    rw [integral_sub (hi hf) (hi hg), h, sub_self, ENNReal.ofReal_zero]
  rw [nonpos_iff_eq_zero, lintegral_eq_zero_iff' (hf.sub hg).aestronglyMeasurable.eNorm] at h0
  filter_upwards [h0] with x hx
  exact sub_eq_zero.1 (by simpa using hx)

/-- **Uniqueness of the polar density**: an integrable `g` with `L Φ = ∫ ⟪g, Φ⟫ d|L|` is `σ`
a.e. -/
theorem functionalDensity_ae_eq {g : E → H} (hg : Integrable g (functionalMeasure L))
    (h : ∀ Φ, L Φ = ∫ x, ⟪g x, Φ x⟫ ∂functionalMeasure L) :
    functionalDensity L =ᵐ[functionalMeasure L] g := by
  have := ae_eq_of_forall_integral_inner_testFunction (Ω := Ω)
    (integrable_functionalDensity L).integrableOn hg.integrableOn fun Φ ↦ by
      rw [functionalMeasure_restrict, ← h, ← apply_eq_integral_functionalDensity]
  rwa [functionalMeasure_restrict] at this

omit hfin in
/-- The **vector measure** `σ |L|` of a linear functional on `𝓓(Ω; H)` with finite measure. -/
def functionalVectorMeasure : VectorMeasure E H :=
  (functionalMeasure L).withDensityᵥ (functionalDensity L)

/-- The value of the vector measure on a Borel set. -/
theorem functionalVectorMeasure_apply {A : Set E} (hA : MeasurableSet A) :
    functionalVectorMeasure L A = ∫ x in A, functionalDensity L x ∂functionalMeasure L :=
  withDensityᵥ_apply (integrable_functionalDensity L) hA

/-- **The variation of the vector measure** of `L` is `|L|`. -/
theorem variation_functionalVectorMeasure :
    (functionalVectorMeasure L).variation = functionalMeasure L := by
  rw [functionalVectorMeasure, Measure.variation_withDensityᵥ (integrable_functionalDensity L)]
  refine (withDensity_congr_ae ?_).trans withDensity_one
  filter_upwards [norm_functionalDensity L] with x hx
  rw [← ofReal_norm, hx, ENNReal.ofReal_one, Pi.one_apply]

end PDEResLib
