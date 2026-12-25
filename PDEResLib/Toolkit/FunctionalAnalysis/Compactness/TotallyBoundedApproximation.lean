import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.MetricSpace.Basic

/-!
# Relative compactness by uniform approximation

A set that can be uniformly approximated (to within any `ε`) by totally bounded sets is itself
totally bounded (`TotallyBoundedApprox.totallyBounded_of_approx`); in a complete metric space it
is therefore relatively compact (`TotallyBoundedApprox.isCompact_closure_of_approx`).

This is the abstract "step 3" of the Aubin–Lions compactness argument: a bounded set `𝓕` of
functions is approximated uniformly by its mollifications `𝓕_ε`, and each `𝓕_ε` is relatively
compact (Arzelà–Ascoli), hence `𝓕` is relatively compact.
-/

open Metric Set

namespace TotallyBoundedApprox

variable {E : Type*} [PseudoMetricSpace E]

/-- **Uniform approximation by totally bounded sets gives total boundedness.** -/
theorem totallyBounded_of_approx {F : Set E}
    (h : ∀ ε > 0, ∃ K : Set E, TotallyBounded K ∧ ∀ u ∈ F, ∃ v ∈ K, dist u v ≤ ε) :
    TotallyBounded F := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨K, hK, hFK⟩ := h (ε / 2) (by positivity)
  obtain ⟨t, htfin, hKt⟩ := Metric.totallyBounded_iff.mp hK (ε / 2) (by positivity)
  refine ⟨t, htfin, fun u hu => ?_⟩
  obtain ⟨v, hvK, huv⟩ := hFK u hu
  have hv := hKt hvK
  rw [Set.mem_iUnion₂] at hv ⊢
  obtain ⟨y, hyt, hvy⟩ := hv
  refine ⟨y, hyt, ?_⟩
  rw [mem_ball] at hvy ⊢
  calc dist u y ≤ dist u v + dist v y := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt huv hvy
    _ = ε := by ring

/-- **Uniform approximation by relatively compact sets gives relative compactness** (complete
metric space). Here `Φ ε : E → E` is the approximation map (e.g. mollification), with
`dist (Φ ε u) u ≤ δ` on `F` for `ε` small and `Φ ε '' F` relatively compact for every `ε`. -/
theorem isCompact_closure_of_approx [CompleteSpace E] {F : Set E} (Φ : ℝ → E → E)
    (h1 : ∀ δ > 0, ∃ ε > 0, ∀ u ∈ F, dist (Φ ε u) u ≤ δ)
    (h2 : ∀ ε > 0, IsCompact (closure (Φ ε '' F))) : IsCompact (closure F) := by
  have htb : TotallyBounded F := by
    refine totallyBounded_of_approx fun δ hδ => ?_
    obtain ⟨ε, hε, hΦ⟩ := h1 δ hδ
    refine ⟨Φ ε '' F, (h2 ε hε).totallyBounded.subset subset_closure, fun u hu => ?_⟩
    exact ⟨Φ ε u, Set.mem_image_of_mem _ hu, by rw [dist_comm]; exact hΦ u hu⟩
  exact isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure, isClosed_closure.isComplete⟩

end TotallyBoundedApprox
