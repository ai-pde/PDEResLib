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

/-- The coarea formula for open sets, with the measurability of the integrand. -/
private theorem measurable_superlevelMeasure_and_eq_of_isOpen (hu : MemBV μ Ω u) (V : Opens E) :
    Measurable (fun t ↦ superlevelMeasure μ Ω u t V) ∧
      variationMeasure μ Ω u V = ∫⁻ t, superlevelMeasure μ Ω u t V := by
  have hV := hu.mono (inf_le_right : V ⊓ Ω ≤ Ω)
  simp only [superlevelMeasure_apply_of_isOpen hu.memLp.aestronglyMeasurable]
  refine ⟨measurable_perimeter_superlevel hV.memLp.aestronglyMeasurable, ?_⟩
  rw [variationMeasure_apply_of_isOpen hu.locallyIntegrableOn,
    variation_eq_lintegral_perimeter hV.locallyIntegrableOn]

/-- The perimeter measures of the superlevel sets depend measurably on the level. -/
theorem aemeasurable_superlevelMeasure (hu : MemBV μ Ω u) :
    AEMeasurable (superlevelMeasure μ Ω u) := by
  classical
  have hopen := hu.measurable_superlevelMeasure_and_eq_of_isOpen
  have huniv := hopen ⊤
  rw [Opens.coe_top] at huniv
  have hlt : ∀ᵐ t, superlevelMeasure μ Ω u t univ < ∞ := ae_lt_top huniv.1
    (huniv.2 ▸ hu.isFiniteMeasure_variationMeasure.measure_univ_lt_top.ne)
  have hS : MeasurableSet {t | superlevelMeasure μ Ω u t univ < ∞} :=
    measurableSet_lt huniv.1 measurable_const
  -- replace the infinite measures by `0`
  let κ : ℝ → Measure E := fun t ↦
    if superlevelMeasure μ Ω u t univ < ∞ then superlevelMeasure μ Ω u t else 0
  have (t : ℝ) : IsFiniteMeasure (κ t) := by
    dsimp only [κ]
    split_ifs with h
    exacts [⟨h⟩, inferInstance]
  have hκ (V : Opens E) : Measurable fun t ↦ κ t V := by
    simpa only [κ, apply_ite (fun m : Measure E ↦ m V)] using
      (hopen V).1.ite hS measurable_const
  exact ⟨κ, .measure_of_isPiSystem (BorelSpace.measurable_eq (α := E)) isPiSystem_isOpen
    (fun V hV ↦ hκ ⟨V, hV⟩) (by simpa using hκ ⊤), hlt.mono fun t ht ↦ (ite_eq_left ht).symm⟩

/-- `|Du|` is the average of the perimeter measures of the superlevel sets. -/
theorem variationMeasure_eq_bind (hu : MemBV μ Ω u) :
    variationMeasure μ Ω u = (volume : Measure ℝ).bind (superlevelMeasure μ Ω u) := by
  have := hu.isFiniteMeasure_variationMeasure
  have h (V : Opens E) : variationMeasure μ Ω u V =
      (volume : Measure ℝ).bind (superlevelMeasure μ Ω u) V := by
    rw [Measure.bind_apply V.isOpen.measurableSet hu.aemeasurable_superlevelMeasure,
      (hu.measurable_superlevelMeasure_and_eq_of_isOpen V).2]
  exact ext_of_generate_finite _ (BorelSpace.measurable_eq (α := E)) isPiSystem_isOpen
    (fun V hV ↦ h ⟨V, hV⟩) (by simpa using h ⊤)

/-- The coarea formula for Borel sets, with the measurability of the integrand. -/
theorem aemeasurable_superlevelMeasure_and_eq (hu : MemBV μ Ω u) {B : Set E}
    (hB : MeasurableSet B) :
    AEMeasurable (fun t ↦ superlevelMeasure μ Ω u t B) ∧
      variationMeasure μ Ω u B = ∫⁻ t, superlevelMeasure μ Ω u t B := by
  refine ⟨(Measure.measurable_coe hB).comp_aemeasurable hu.aemeasurable_superlevelMeasure, ?_⟩
  rw [← Measure.bind_apply hB hu.aemeasurable_superlevelMeasure, ← hu.variationMeasure_eq_bind]

/-- **The coarea formula for Borel sets**: `|Du|(B) = ∫ |D1_{u > t}|(B) dt`. -/
theorem variationMeasure_eq_lintegral (hu : MemBV μ Ω u) {B : Set E} (hB : MeasurableSet B) :
    variationMeasure μ Ω u B = ∫⁻ t, superlevelMeasure μ Ω u t B :=
  (hu.aemeasurable_superlevelMeasure_and_eq hB).2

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
