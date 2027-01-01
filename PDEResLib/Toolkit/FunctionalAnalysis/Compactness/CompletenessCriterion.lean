import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# A completeness criterion

`EMetric.completeSpace_of_forall_edist_le`: a space is complete as soon as every Cauchy sequence has
a candidate limit for which the distance to the sequence is lower semicontinuous. This is how spaces
with a norm `‖u‖_X` finer than the norm of a complete space `Y` are seen to be complete: the limit
exists in `Y`, and `‖·‖_X` is lower semicontinuous with respect to convergence in `Y`.
-/

open Filter

/-- **Completeness from lower semicontinuity**: a space `X` is complete if for every Cauchy sequence
`u` there is a point `v` such that `d(u m, u n) ≤ ε` for all large `n` implies `d(u m, v) ≤ ε`. -/
theorem EMetric.completeSpace_of_forall_edist_le {X : Type*} [PseudoEMetricSpace X]
    (h : ∀ u : ℕ → X, CauchySeq u → ∃ v, ∀ m ε, (∀ᶠ n in atTop, edist (u m) (u n) ≤ ε) →
      edist (u m) v ≤ ε) : CompleteSpace X := by
  refine EMetric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨v, hv⟩ := h u hu
  refine ⟨v, EMetric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu δ hδ
  exact ⟨N, fun m hm ↦ (hv m δ (eventually_atTop.2 ⟨N, fun n hn ↦ (hN m hm n hn).le⟩)).trans_lt hδε⟩
