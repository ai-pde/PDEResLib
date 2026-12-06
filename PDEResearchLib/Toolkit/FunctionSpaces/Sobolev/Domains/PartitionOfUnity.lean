import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Domains.Atlas
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth partitions of unity subordinate to boundary covers and atlases

For a bounded set `Ω` in a finite-dimensional space and finitely many open sets `S i` covering
`frontier Ω`, there are `C^∞` functions `ψ none, ψ (some i)` with compact supports and values in
`[0, 1]`, summing to `1` on `closure Ω`, with `tsupport (ψ none) ⊆ interior Ω` and
`tsupport (ψ (some i)) ⊆ S i`. Applied to the half-size cylinders of an atlas intersected with an
open `W ⊇ closure Ω`, this is the localisation used for Sobolev functions on graph domains
(Evans §5.4).

## Main results

* `exists_smooth_partition_of_frontier_subset`: the chart-free form, for any finite open cover of
  the frontier.
* `GraphAtlas.exists_smooth_partition`: supports in the half-size cylinders of an atlas and in a
  prescribed open `W ⊇ closure Ω`.

## Implementation notes

* Openness of `Ω` is not assumed; the interior piece is supported in `interior Ω`.
* The proof uses Mathlib's `SmoothPartitionOfUnity.exists_isSubordinate` for the closed set
  `closure Ω`; compact supports come from intersecting the cover with a bounded neighbourhood of
  `closure Ω`.
-/

open Set Metric Bornology
open scoped ContDiff Manifold

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set E}

/-- **Smooth partition of unity subordinate to a finite open cover of the frontier.** For a
bounded `Ω` and open sets `S i` covering `frontier Ω`, there are `C^∞` functions with compact
supports and values in `[0, 1]`, summing to `1` on `closure Ω`, such that
`tsupport (ψ none) ⊆ interior Ω` and `tsupport (ψ (some i)) ⊆ S i`. -/
theorem exists_smooth_partition_of_frontier_subset (hb : IsBounded Ω) {ι : Type*} [Fintype ι]
    (S : ι → Set E) (hS : ∀ i, IsOpen (S i)) (hcov : frontier Ω ⊆ ⋃ i, S i) :
    ∃ ψ : Option ι → E → ℝ, (∀ i, ContDiff ℝ ∞ (ψ i)) ∧ (∀ i, HasCompactSupport (ψ i)) ∧
      (∀ i x, ψ i x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ closure Ω, ∑ i, ψ i x = 1) ∧
      tsupport (ψ none) ⊆ interior Ω ∧ ∀ i, tsupport (ψ (some i)) ⊆ S i := by
  -- a bounded open neighbourhood of `closure Ω`
  set B := thickening 1 (closure Ω)
  have hB : IsBounded B := hb.closure.thickening
  set U : Option ι → Set E := fun o => o.elim (interior Ω) S ∩ B
  have hUo : ∀ o, IsOpen (U o) := by
    rintro (_ | i)
    · exact isOpen_interior.inter isOpen_thickening
    · exact (hS i).inter isOpen_thickening
  have hcover : closure Ω ⊆ ⋃ o, U o := by
    intro x hx
    have hxB : x ∈ B := self_subset_thickening one_pos _ hx
    by_cases hxi : x ∈ interior Ω
    · exact mem_iUnion.2 ⟨none, hxi, hxB⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ⟨hx, hxi⟩)
      exact mem_iUnion.2 ⟨some i, hi, hxB⟩
  obtain ⟨f, hf⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_closure U hUo hcover
  refine ⟨fun o => f o, fun o => contMDiff_iff_contDiff.1 (f o).contMDiff, fun o => ?_,
    fun o x => ⟨f.nonneg o x, f.le_one o x⟩, fun x hx => ?_,
    (hf none).trans inter_subset_left, fun i => (hf (some i)).trans inter_subset_left⟩
  · exact isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      (hB.subset ((hf o).trans inter_subset_right))
  · have := f.sum_eq_one hx
    rwa [finsum_eq_sum_of_fintype] at this

/-- **Smooth partition of unity subordinate to an atlas.** For an atlas of `Ω` (in finite
dimension) and an open `W ⊇ closure Ω`, there are `C^∞` functions with compact supports and values
in `[0, 1]`, summing to `1` on `closure Ω`, with `tsupport (ψ none) ⊆ interior Ω` and
`tsupport (ψ (some i))` inside the half-size cylinder of the chart `i` and inside `W`. -/
theorem GraphAtlas.exists_smooth_partition {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop}
    (A : GraphAtlas R Ω) {W : Set E} (hW : IsOpen W) (hΩW : closure Ω ⊆ W) :
    ∃ ψ : Option A.ι → E → ℝ, (∀ i, ContDiff ℝ ∞ (ψ i)) ∧ (∀ i, HasCompactSupport (ψ i)) ∧
      (∀ i x, ψ i x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ closure Ω, ∑ i, ψ i x = 1) ∧
      tsupport (ψ none) ⊆ interior Ω ∧
      ∀ i, tsupport (ψ (some i)) ⊆ (A.chart i).cylinder (A.r / 2) (A.h / 2) ∩ W :=
  exists_smooth_partition_of_frontier_subset A.isBounded _
    (fun i => ((A.chart i).isOpen_cylinder _ _).inter hW) fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (A.frontier_subset hx)
      exact mem_iUnion.2 ⟨i, hi, hΩW (frontier_subset_closure hx)⟩

end PDEResLib
