import PDEResLib.Toolkit.FunctionSpaces.BV.Coarea.Formula
import PDEResLib.Toolkit.FunctionSpaces.BV.FineProperties.ReducedBoundary

/-!
# The coarea formula on Borel sets

For `u ∈ BV(Ω)` the coarea formula holds as an identity of measures: for every Borel set `B`
`|Du|(B) = ∫ |D1_{u > t}|(B) dt` (Ambrosio–Fusco–Pallara, Theorem 3.40).

## Main results

* `PDEResLib.MemBV.aemeasurable_perimeterMeasure_superlevel`: the measures `|D1_{u > t}|` depend
  measurably on the level `t`.
* `PDEResLib.MemBV.variationMeasure_apply_eq_lintegral`: the coarea formula on Borel sets.
-/

open MeasureTheory TopologicalSpace Set Filter Topology Metric Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {u : E → ℝ}

/-- The perimeter measures of the superlevel sets of a `BV` function depend measurably on the
level. -/
theorem MemBV.aemeasurable_perimeterMeasure_superlevel (hu : MemBV μ Ω u) :
    AEMeasurable fun t : ℝ ↦ perimeterMeasure μ Ω {x | t < u x} := by
  classical
  have hum := hu.1.aestronglyMeasurable
  have hN (t : ℝ) : NullMeasurableSet {x | t < u x} (μ.restrict Ω) :=
    nullMeasurableSet_superlevel hum t
  have hG : MeasurableSet {t : ℝ | perimeter μ Ω {x | t < u x} < ⊤} :=
    measurableSet_lt (measurable_perimeter_superlevel hum) measurable_const
  let κ : ℝ → Measure E := fun t ↦
    if perimeter μ Ω {x | t < u x} < ⊤ then perimeterMeasure μ Ω {x | t < u x} else 0
  have hκ (t : ℝ) : IsFiniteMeasure (κ t) := by
    by_cases h : perimeter μ Ω {x | t < u x} < ⊤
    · simp only [κ, ite_eq_left h]
      exact isFiniteMeasure_perimeterMeasure (hN t) h
    · simp only [κ, ite_eq_right h]
      infer_instance
  have hO (V : Opens E) : Measurable fun t ↦ κ t V := by
    have e : (fun t ↦ κ t V) = {t : ℝ | perimeter μ Ω {x | t < u x} < ⊤}.indicator
        fun t ↦ perimeter μ (V ⊓ Ω) {x | t < u x} := by
      funext t
      by_cases h : perimeter μ Ω {x | t < u x} < ⊤
      · rw [indicator_of_mem (by exact h)]
        simp only [κ, ite_eq_left h]
        exact perimeterMeasure_apply_of_isOpen (hN t) V
      · rw [indicator_of_notMem (by exact h)]
        simp only [κ, ite_eq_right h, FunLike.coe_zero, Pi.zero_apply]
    rw [e]
    exact (measurable_perimeter_superlevel (hum.mono_measure
      (Measure.restrict_mono inf_le_right le_rfl))).indicator hG
  refine ⟨κ, .measure_of_isPiSystem ((BorelSpace.measurable_eq (α := E)).trans rfl)
    isPiSystem_isOpen (fun V hV ↦ hO ⟨V, hV⟩) (hO ⊤), ?_⟩
  filter_upwards [hu.ae_perimeter_superlevel_lt_top] with t ht
  simp only [κ, ite_eq_left ht]

/-- **The coarea formula on Borel sets**: `|Du|(B) = ∫ |D1_{u > t}|(B) dt`. -/
theorem MemBV.variationMeasure_apply_eq_lintegral (hu : MemBV μ Ω u) {B : Set E}
    (hB : MeasurableSet B) :
    variationMeasure μ Ω u B = ∫⁻ t : ℝ, perimeterMeasure μ Ω {x | t < u x} B := by
  have hm := hu.aemeasurable_perimeterMeasure_superlevel
  have hum := hu.1.aestronglyMeasurable
  have hloc : LocallyIntegrableOn u Ω μ :=
    IntegrableOn.locallyIntegrableOn (memLp_one_iff_integrable.1 hu.1)
  have := hu.isFiniteMeasure_variationMeasure
  have hO (V : Opens E) : variationMeasure μ Ω u V =
      volume.bind (fun t : ℝ ↦ perimeterMeasure μ Ω {x | t < u x}) V := by
    rw [Measure.bind_apply V.isOpen.measurableSet hm, variationMeasure_apply_of_isOpen hloc,
      variation_eq_lintegral_perimeter (hloc.mono_set inf_le_right)]
    exact lintegral_congr fun t ↦
      (perimeterMeasure_apply_of_isOpen (nullMeasurableSet_superlevel hum t) V).symm
  rw [← Measure.bind_apply hB hm, ← ext_of_generate_finite {s : Set E | IsOpen s}
    ((BorelSpace.measurable_eq (α := E)).trans rfl) isPiSystem_isOpen
      (fun V hV ↦ hO ⟨V, hV⟩) (hO ⊤)]

end PDEResLib
