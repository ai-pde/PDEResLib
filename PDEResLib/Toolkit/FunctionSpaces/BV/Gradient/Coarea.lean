import PDEResLib.Toolkit.FunctionSpaces.BV.Coarea.Formula
import PDEResLib.Toolkit.FunctionSpaces.BV.Gradient.Measure

/-!
# The coarea formula as an identity of measures

For real-valued `u ∈ BV(Ω)` and every Borel set `B`, `|Du|(B) = ∫ |D1_{u > t}|(B) dt`. Hence
`∫ f d|Du| = ∫ (∫ f d|D1_{u > t}|) dt` for Borel functions `f ≥ 0`.

## Main results

* `PDEResLib.MemBV.variationMeasure_eq_lintegral`: the formula for Borel sets.
* `PDEResLib.MemBV.lintegral_variationMeasure_eq`: the formula for Borel functions.
* `PDEResLib.MemBV.variationMeasure_eq_zero_of_forall`: a Borel set which is null for almost all
  `|D1_{u > t}|` is null for `|Du|`.
-/

open MeasureTheory TopologicalSpace Set Filter
open scoped ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {u : E → ℝ}

/-- The variation measure of the indicator of the superlevel set `{u > t}`: the *perimeter
measure* of this set in `Ω`. -/
abbrev superlevelMeasure (μ : Measure E) (Ω : Opens E) (u : E → ℝ) (t : ℝ) : Measure E :=
  variationMeasure μ Ω ({x | t < u x}.indicator fun _ ↦ (1 : ℝ))

omit [μ.IsAddHaarMeasure] in
/-- The perimeter measure of a superlevel set on an open set. -/
theorem superlevelMeasure_apply_of_isOpen [IsFiniteMeasureOnCompacts μ]
    (hu : AEStronglyMeasurable u (μ.restrict Ω)) (t : ℝ)
    (V : Opens E) : superlevelMeasure μ Ω u t V = perimeter μ (V ⊓ Ω) {x | t < u x} :=
  variationMeasure_apply_of_isOpen
    (locallyIntegrableOn_indicator_one (nullMeasurableSet_superlevel hu t)) V

namespace MemBV

/-- The coarea formula for Borel sets, with the measurability of the integrand. -/
theorem aemeasurable_superlevelMeasure_and_eq (hu : MemBV μ Ω u) {B : Set E}
    (hB : MeasurableSet B) :
    AEMeasurable (fun t ↦ superlevelMeasure μ Ω u t B) ∧
      variationMeasure μ Ω u B = ∫⁻ t, superlevelMeasure μ Ω u t B := by
  have hum := hu.memLp.aestronglyMeasurable
  have hfin := hu.isFiniteMeasure_variationMeasure
  have hopen (V : Opens E) : AEMeasurable (fun t ↦ superlevelMeasure μ Ω u t V) ∧
      variationMeasure μ Ω u V = ∫⁻ t, superlevelMeasure μ Ω u t V := by
    simp only [superlevelMeasure_apply_of_isOpen hum]
    have hle : V ⊓ Ω ≤ Ω := inf_le_right
    refine ⟨(measurable_perimeter_superlevel (hu.mono hle).memLp.aestronglyMeasurable).aemeasurable,
      ?_⟩
    rw [variationMeasure_apply_of_isOpen hu.locallyIntegrableOn,
      variation_eq_lintegral_perimeter (hu.mono hle).locallyIntegrableOn]
  have huniv := hopen ⊤
  rw [Opens.coe_top] at huniv
  have hlt : ∀ᵐ t, superlevelMeasure μ Ω u t univ < ∞ :=
    ae_lt_top' huniv.1 (huniv.2 ▸ measure_ne_top _ _)
  induction B, hB using MeasurableSpace.induction_on_inter
    (BorelSpace.measurable_eq (α := E)) isPiSystem_isOpen with
  | empty => simp
  | basic V hV => exact hopen ⟨V, hV⟩
  | compl B hB ih =>
    have e : (fun t ↦ superlevelMeasure μ Ω u t Bᶜ) =ᵐ[volume]
        fun t ↦ superlevelMeasure μ Ω u t univ - superlevelMeasure μ Ω u t B := by
      filter_upwards [hlt] with t ht
      exact measure_compl hB ((measure_mono (subset_univ _)).trans_lt ht).ne
    refine ⟨(huniv.1.sub ih.1).congr e.symm, ?_⟩
    rw [lintegral_congr_ae e, lintegral_sub' ih.1 (ih.2 ▸ measure_ne_top _ _)
      (.of_forall fun t ↦ measure_mono (subset_univ _)), ← huniv.2, ← ih.2,
      measure_compl hB (measure_ne_top _ _)]
  | iUnion f hd hf ih =>
    simp only [measure_iUnion hd hf]
    refine ⟨AEMeasurable.tsum fun i ↦ (ih i).1, ?_⟩
    rw [lintegral_tsum fun i ↦ (ih i).1]
    exact tsum_congr fun i ↦ (ih i).2

/-- **The coarea formula for Borel sets**: `|Du|(B) = ∫ |D1_{u > t}|(B) dt`. -/
theorem variationMeasure_eq_lintegral (hu : MemBV μ Ω u) {B : Set E} (hB : MeasurableSet B) :
    variationMeasure μ Ω u B = ∫⁻ t, superlevelMeasure μ Ω u t B :=
  (hu.aemeasurable_superlevelMeasure_and_eq hB).2

/-- The perimeter measures of the superlevel sets depend measurably on the level. -/
theorem aemeasurable_superlevelMeasure (hu : MemBV μ Ω u) :
    AEMeasurable (superlevelMeasure μ Ω u) := by
  have hum := hu.memLp.aestronglyMeasurable
  have hlt : ∀ᵐ t, superlevelMeasure μ Ω u t univ < ∞ :=
    ae_lt_top' (hu.aemeasurable_superlevelMeasure_and_eq .univ).1
      ((hu.aemeasurable_superlevelMeasure_and_eq .univ).2 ▸
        hu.isFiniteMeasure_variationMeasure.measure_univ_lt_top.ne)
  classical
  -- replace the infinite measures by `0`
  let κ : ℝ → Measure E := fun t ↦
    if superlevelMeasure μ Ω u t univ < ∞ then superlevelMeasure μ Ω u t else 0
  have hopen (V : Opens E) : Measurable fun t ↦ superlevelMeasure μ Ω u t V := by
    simp only [superlevelMeasure_apply_of_isOpen hum]
    exact measurable_perimeter_superlevel (hu.mono inf_le_right).memLp.aestronglyMeasurable
  have hS : MeasurableSet {t | superlevelMeasure μ Ω u t univ < ∞} :=
    measurableSet_lt (by simpa using hopen ⊤) measurable_const
  have hκf (t) : κ t univ < ∞ := by
    dsimp only [κ]
    split_ifs with h
    · exact h
    · simp
  have hκo (V : Opens E) : Measurable fun t ↦ κ t V := by
    have : (fun t ↦ κ t V) =
        fun t ↦ if superlevelMeasure μ Ω u t univ < ∞ then superlevelMeasure μ Ω u t V else 0 := by
      funext t
      dsimp only [κ]
      split_ifs <;> rfl
    rw [this]
    exact (hopen V).ite hS measurable_const
  refine ⟨κ, Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_, ?_⟩
  · induction B, hB using MeasurableSpace.induction_on_inter
      (BorelSpace.measurable_eq (α := E)) isPiSystem_isOpen with
    | empty => simp
    | basic V hV => exact hκo ⟨V, hV⟩
    | compl B hB ih =>
      have hc (t : ℝ) : κ t Bᶜ = κ t univ - κ t B :=
        measure_compl hB ((measure_mono (subset_univ _)).trans_lt (hκf t)).ne
      simp only [hc]
      exact (by simpa using hκo ⊤ : Measurable fun t ↦ κ t univ).sub ih
    | iUnion f hd hf ih =>
      simp only [measure_iUnion hd hf]
      exact Measurable.tsum ih
  · filter_upwards [hlt] with t ht
    exact (ite_eq_left ht).symm

/-- `|Du|` is the average of the perimeter measures of the superlevel sets. -/
theorem variationMeasure_eq_bind (hu : MemBV μ Ω u) :
    variationMeasure μ Ω u = (volume : Measure ℝ).bind (superlevelMeasure μ Ω u) := by
  ext B hB
  rw [Measure.bind_apply hB hu.aemeasurable_superlevelMeasure, hu.variationMeasure_eq_lintegral hB]

/-- **The coarea formula for Borel functions**: `∫ f d|Du| = ∫ (∫ f d|D1_{u > t}|) dt`. -/
theorem lintegral_variationMeasure_eq (hu : MemBV μ Ω u) {f : E → ℝ≥0∞}
    (hf : AEMeasurable f (volume.bind (PDEResLib.superlevelMeasure μ Ω u))) :
    ∫⁻ x, f x ∂variationMeasure μ Ω u = ∫⁻ t, ∫⁻ x, f x ∂superlevelMeasure μ Ω u t := by
  rw [hu.variationMeasure_eq_bind,
    Measure.lintegral_bind hu.aemeasurable_superlevelMeasure hf]

/-- A Borel set which is null for almost all the perimeter measures of the superlevel sets is null
for `|Du|`. -/
theorem variationMeasure_eq_zero_of_forall (hu : MemBV μ Ω u) {B : Set E} (hB : MeasurableSet B)
    (h : ∀ᵐ t, superlevelMeasure μ Ω u t B = 0) : variationMeasure μ Ω u B = 0 := by
  rw [hu.variationMeasure_eq_lintegral hB, lintegral_congr_ae h, lintegral_zero]

end MemBV

end PDEResLib
