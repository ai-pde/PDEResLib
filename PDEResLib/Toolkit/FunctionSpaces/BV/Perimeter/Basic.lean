import PDEResLib.Toolkit.FunctionSpaces.BV.Basic.Real
import PDEResLib.Toolkit.FunctionSpaces.BV.Basic.Sobolev

/-!
# Sets of finite perimeter

The **perimeter** `P(A; Ω)` of a set `A` in an open set `Ω` is the variation of its indicator
function (De Giorgi, Caccioppoli):

  `P(A; Ω) = |D 1_A|(Ω) = sup {∫_{A ∩ Ω} div φ : φ ∈ C_c^∞(Ω; E), |φ| ≤ 1}`.

## Main definitions and results

* `PDEResLib.perimeter μ Ω A`, and `PDEResLib.perimeter_eq_iSup` for the formula above.
* `PDEResLib.perimeter_congr_ae`: it depends only on the a.e. class of `A` in `Ω`.
* `PDEResLib.perimeter_compl`: `P(Aᶜ; Ω) = P(A; Ω)`.
* `PDEResLib.perimeter_le_liminf`: **lower semicontinuity** under local convergence in measure of
  the symmetric differences, `μ((Aᵢ ∆ A) ∩ K) → 0` for compact `K ⊆ Ω`.
* `PDEResLib.memBV_indicator_iff`: `1_A ∈ BV(Ω)` iff `μ(A ∩ Ω) < ∞` and `P(A; Ω) < ∞`.

As is usual, a set is required to be measurable only where this is needed, and then only up to null
sets of `Ω` (`NullMeasurableSet A (μ.restrict Ω)`), so that the results apply to level sets of
functions defined almost everywhere.
-/

open MeasureTheory TopologicalSpace Filter Topology Set
open scoped ENNReal RealInnerProductSpace Distributions symmDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} {Ω Ω' : Opens E} {A B : Set E}

/-- The **perimeter** `P(A; Ω)` of `A` in the open set `Ω`: the variation on `Ω` of the indicator
function of `A`. -/
def perimeter (μ : Measure E) (Ω : Opens E) (A : Set E) : ℝ≥0∞ :=
  variation μ Ω (A.indicator fun _ ↦ (1 : ℝ))

/-- The perimeter in terms of the divergence of vector fields. -/
theorem perimeter_eq_iSup [OpensMeasurableSpace E] (hA : NullMeasurableSet A (μ.restrict Ω)) :
    perimeter μ Ω A = ⨆ (φ : 𝓓(Ω, E)) (_ : ∀ x, ‖φ x‖ ≤ 1), ENNReal.ofReal
      (∫ x in A ∩ Ω, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) ∂μ) := by
  rw [perimeter, variation_real_eq_iSup]
  refine iSup_congr fun φ ↦ iSup_congr fun _ ↦ congrArg _ ?_
  rw [← Measure.restrict_restrict₀ hA, ← integral_indicator₀ hA]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ A <;> simp [hx]

/-- The perimeter depends only on the a.e. class of the set in `Ω`. -/
theorem perimeter_congr_ae (h : A =ᵐ[μ.restrict Ω] B) : perimeter μ Ω A = perimeter μ Ω B :=
  variation_congr_ae (indicator_ae_eq_of_ae_eq_set h)

/-- The perimeter increases with the open set. -/
theorem perimeter_mono (h : Ω' ≤ Ω) : perimeter μ Ω' A ≤ perimeter μ Ω A := variation_mono h

/-- The empty set has perimeter `0`. -/
@[simp]
theorem perimeter_empty : perimeter μ Ω ∅ = 0 := by
  rw [perimeter, indicator_empty]
  exact variation_zero

/-- A null set has perimeter `0`. -/
theorem perimeter_of_measure_eq_zero (h : μ.restrict Ω A = 0) : perimeter μ Ω A = 0 := by
  rw [perimeter_congr_ae (ae_eq_empty.2 h), perimeter_empty]

section Measurable

variable [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The indicator function of a measurable set is locally integrable. -/
theorem locallyIntegrableOn_indicator_one [IsLocallyFiniteMeasure μ]
    (hA : NullMeasurableSet A (μ.restrict Ω)) :
    LocallyIntegrableOn (A.indicator fun _ ↦ (1 : ℝ)) Ω μ := by
  have hm : AEStronglyMeasurable (A.indicator fun _ ↦ (1 : ℝ)) (μ.restrict Ω) :=
    aestronglyMeasurable_const.indicator₀ hA
  intro x hx
  obtain ⟨s, hs, hi⟩ :=
    (locallyIntegrable_const (μ := μ) (1 : ℝ)).locallyIntegrableOn (Ω : Set E) x hx
  refine ⟨s ∩ Ω, inter_mem hs self_mem_nhdsWithin, ?_⟩
  refine Integrable.mono (hi.mono_set inter_subset_left)
    (hm.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)) (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ A <;> simp [hy]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The integral of the norm of an indicator function is the measure of the set. -/
theorem lintegral_eNorm_indicator_one {ν : Measure E} (hA : NullMeasurableSet A ν) :
    ∫⁻ x, ‖A.indicator (fun _ ↦ (1 : ℝ)) x‖ₑ ∂ν = ν A := by
  rw [← lintegral_indicator_one₀ hA]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A <;> simp [hx]

omit [BorelSpace E] in
/-- **Characterisation of `1_A ∈ BV(Ω)`**: `μ(A ∩ Ω) < ∞` and `P(A; Ω) < ∞`. -/
theorem memBV_indicator_iff (hA : NullMeasurableSet A (μ.restrict Ω)) :
    MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ)) ↔ μ.restrict Ω A < ⊤ ∧ perimeter μ Ω A < ⊤ := by
  refine and_congr_left' ?_
  have hm : AEStronglyMeasurable (A.indicator fun _ ↦ (1 : ℝ)) (μ.restrict Ω) :=
    aestronglyMeasurable_const.indicator₀ hA
  rw [memLp_iff_eLpNorm_of_ne_zero one_ne_zero, eLpNorm_one_eq_lintegral_eNorm hm,
    lintegral_eNorm_indicator_one hA]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The `L¹(Ω)` distance of two indicator functions is the measure of the symmetric difference. -/
theorem eLpNorm_indicator_one_sub {ν : Measure E} (hA : NullMeasurableSet A ν)
    (hB : NullMeasurableSet B ν) :
    eLpNorm ((A.indicator fun _ ↦ (1 : ℝ)) - B.indicator fun _ ↦ (1 : ℝ)) 1 ν = ν (A ∆ B) := by
  have hm : ∀ {C : Set E}, NullMeasurableSet C ν →
      AEStronglyMeasurable (C.indicator fun _ ↦ (1 : ℝ)) ν := fun hC ↦
    aestronglyMeasurable_const.indicator₀ hC
  rw [eLpNorm_one_eq_lintegral_eNorm ((hm hA).sub (hm hB)),
    ← lintegral_eNorm_indicator_one (hA.symmDiff hB)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;> simp [hx, hy, mem_symmDiff]

/-- **Lower semicontinuity of the perimeter**: if `μ((A i ∆ A) ∩ K) → 0` for all compact `K ⊆ Ω`,
then `P(A; Ω) ≤ liminf P(A i; Ω)`. -/
theorem perimeter_le_liminf [IsLocallyFiniteMeasure μ] {ι : Type*} {l : Filter ι} {S : ι → Set E}
    (hS : ∀ i, NullMeasurableSet (S i) (μ.restrict Ω)) (hA : NullMeasurableSet A (μ.restrict Ω))
    (h : ∀ K ⊆ (Ω : Set E), IsCompact K → Tendsto (fun i ↦ μ.restrict K (S i ∆ A)) l (𝓝 0)) :
    perimeter μ Ω A ≤ liminf (fun i ↦ perimeter μ Ω (S i)) l := by
  refine variation_le_liminf (fun i ↦ locallyIntegrableOn_indicator_one (hS i))
    (locallyIntegrableOn_indicator_one hA) fun K hK hKc ↦ (h K hK hKc).congr fun i ↦ ?_
  have hle : μ.restrict K ≤ μ.restrict Ω := Measure.restrict_mono hK le_rfl
  rw [eLpNorm_indicator_one_sub ((hS i).mono_ac hle.absolutelyContinuous)
    (hA.mono_ac hle.absolutelyContinuous)]

end Measurable

/-- **The perimeter of the complement**: `P(Aᶜ; Ω) = P(A; Ω)`. -/
theorem perimeter_compl [BorelSpace E] [μ.IsAddHaarMeasure]
    (hA : NullMeasurableSet A (μ.restrict Ω)) : perimeter μ Ω Aᶜ = perimeter μ Ω A := by
  have e : (Aᶜ.indicator fun _ ↦ (1 : ℝ)) =
      fun x ↦ (-(A.indicator fun _ ↦ (1 : ℝ))) x + 1 := funext fun x ↦ by
    by_cases hx : x ∈ A <;> simp [hx]
  rw [perimeter, e, variation_add_const (locallyIntegrableOn_indicator_one hA).neg, variation_neg,
    perimeter]

/-- The whole space has perimeter `0`. -/
@[simp]
theorem perimeter_univ [BorelSpace E] [μ.IsAddHaarMeasure] : perimeter μ Ω univ = 0 := by
  rw [perimeter, indicator_univ]
  exact variation_const 1

end PDEResLib
