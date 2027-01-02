import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Almost everywhere properties on open sets from compact subsets

A property which holds almost everywhere on every compact subset of an open set `U` of a proper
metric space holds almost everywhere on `U`: countably many compact neighbourhoods contained in `U`
cover `U`.

## Main results

* `PDEResLib.tendsto_measure_compl_of_monotone`: the measure of the complements of an exhaustion
  tends to zero for a finite measure.
* `PDEResLib.ae_restrict_of_forall_isCompact`: a property holding a.e. on every compact subset of
  an open set of a proper space holds a.e. on the open set.
-/

open MeasureTheory Set Filter Metric Topology

namespace PDEResLib

/-- If `ν` is a finite measure and the measurable sets `sₙ` increase to the whole space, then
`ν(sₙᶜ) → 0`. -/
theorem tendsto_measure_compl_of_monotone {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] {s : ℕ → Set α} (hs : ∀ n, MeasurableSet (s n)) (hm : Monotone s)
    (hU : ⋃ n, s n = univ) : Tendsto (fun n ↦ ν (s n)ᶜ) atTop (𝓝 0) := by
  simpa [← compl_iUnion, hU, Function.comp_def] using tendsto_measure_iInter_atTop (μ := ν)
    (fun n ↦ (hs n).compl.nullMeasurableSet) (fun i j hij ↦ compl_subset_compl.2 (hm hij))
    ⟨0, measure_ne_top _ _⟩

/-- A property which holds a.e. on every compact subset of an open set `U` of a proper metric
space holds a.e. on `U`. -/
theorem ae_restrict_of_forall_isCompact {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] {ν : Measure X} {U : Set X} (hU : IsOpen U)
    {P : X → Prop} (h : ∀ K, IsCompact K → K ⊆ U → ∀ᵐ x ∂ν.restrict K, P x) :
    ∀ᵐ x ∂ν.restrict U, P x := by
  choose! K hK using fun x (hx : x ∈ U) ↦ local_compact_nhds (hU.mem_nhds hx)
  obtain ⟨t, htU, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin
    fun x hx ↦ mem_nhdsWithin_of_mem_nhds (hK x hx).1
  exact ae_restrict_of_ae_restrict_of_subset ht
    ((ae_restrict_biUnion_iff _ htc _).2 fun x hx ↦ h _ (hK x (htU hx)).2.2 (hK x (htU hx)).2.1)

end PDEResLib
