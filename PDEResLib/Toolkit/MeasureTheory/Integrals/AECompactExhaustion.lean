import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Almost everywhere properties on open sets from compact subsets

A property which holds almost everywhere on every compact subset of an open set `U` of a proper
metric space holds almost everywhere on `U`: `U` is the countable union of the compact sets
`closedBall x₀ m \ thickening (1 / (m + 1)) Uᶜ`.

## Main results

* `PDEResLib.ae_restrict_of_forall_isCompact`: a property holding a.e. on every compact subset of
  an open set of a proper space holds a.e. on the open set.
-/

open MeasureTheory Set Filter Metric

namespace PDEResLib

/-- A property which holds a.e. on every compact subset of an open set `U` of a proper metric
space holds a.e. on `U`. -/
theorem ae_restrict_of_forall_isCompact {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} {U : Set X} (hU : IsOpen U)
    {P : X → Prop} (h : ∀ K, IsCompact K → K ⊆ U → ∀ᵐ x ∂ν.restrict K, P x) :
    ∀ᵐ x ∂ν.restrict U, P x := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact Eventually.of_forall fun x => isEmptyElim x
  set K : ℕ → Set X := fun m => closedBall x₀ m \ thickening (1 / ((m : ℝ) + 1)) Uᶜ
  have hKc : ∀ m, IsCompact (K m) := fun m => (isCompact_closedBall x₀ m).diff isOpen_thickening
  have hKU : ∀ m, K m ⊆ U := fun m x hx => by
    by_contra hxU
    exact hx.2 (self_subset_thickening (by positivity) _ hxU)
  have hcov : U = ⋃ m, K m := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset hKU)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨m, hm⟩ := exists_nat_gt (max (dist x x₀) (1 / r))
    have hm1 : dist x x₀ < m := (le_max_left _ _).trans_lt hm
    have hm2 : 1 / ((m : ℝ) + 1) < r := by
      rw [div_lt_iff₀ (by positivity)]
      have := (le_max_right _ _).trans_lt hm
      rw [div_lt_iff₀ hr] at this
      nlinarith
    refine mem_iUnion.2 ⟨m, mem_closedBall.2 hm1.le, fun hxt => ?_⟩
    obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hxt
    exact hz (hball (mem_ball'.2 (hxz.trans hm2)))
  rw [hcov, ae_restrict_iUnion_iff]
  exact fun m => h _ (hKc m) (hKU m)

end PDEResLib
