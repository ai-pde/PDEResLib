import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.HilbertBoundedSeqWeakSubseq
import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.WeakLimitClosedConvex
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Bounded sequences in a Hilbert space: weak subsequences and lifts of strong limits

* `exists_weakTendsto_subseq_of_norm_le`: a bounded sequence in a real Hilbert space has a weakly
  convergent subsequence (no separability assumed: the sequence lies in the closure of its span,
  which is separable).
* `exists_mem_lift_of_tendsto_of_norm_le`: let `I : V →L[ℝ] Y` map a real Hilbert space into a
  normed space. If `‖fₙ‖ ≤ A`, every `fₙ` lies in a closed convex set `C ⊆ V`, and `I fₙ → u` in `Y`,
  then `u = I v` for some `v ∈ C` with `‖v‖ ≤ A`.
* `exists_lift_of_tendsto_of_norm_le`: the case `C = V`.

This is the step "bounded in the strong norm, convergent in the weak norm" of iteration arguments
(`Toolkit/FunctionalAnalysis/FixedPoint/Iteration.lean`): the limit keeps the strong bound and every
weakly closed constraint.
-/

open Filter Set Topology WeakConv
open scoped RealInnerProductSpace

noncomputable section

namespace PDEResLib

/-- **Weak sequential compactness of bounded sequences** in a real Hilbert space (no separability
assumed: the sequence lies in the closure of its span, which is separable). -/
theorem exists_weakTendsto_subseq_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {x : ℕ → E} {C : ℝ} (h : ∀ n, ‖x n‖ ≤ C) :
    ∃ (s : ℕ → ℕ) (y : E), StrictMono s ∧ WeakTendsto (fun n ↦ x (s n)) y := by
  let S := (Submodule.span ℝ (Set.range x)).topologicalClosure
  have hS : IsClosed (S : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace S := hS.isComplete.completeSpace_coe
  haveI : TopologicalSpace.SeparableSpace S := by
    apply TopologicalSpace.IsSeparable.separableSpace
    rw [Submodule.topologicalClosure_coe]
    exact (Set.countable_range x).isSeparable.span.closure
  let y (n : ℕ) : S :=
    ⟨x n, Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self n))⟩
  obtain ⟨s, y₀, hs, hconv⟩ := bounded_seq_weak_subseq (x := y) h
  exact ⟨s, y₀, hs, (weakTendsto_of_tendsto_inner hconv).map S.subtypeL⟩

/-- If `WeakTendsto f u` and `WeakTendsto f v`, then `u` equals `v`. -/
private theorem eq_of_weakTendsto_of_weakTendsto {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : ℕ → Y} {u v : Y} (hu : WeakTendsto f u) (hv : WeakTendsto f v) :
    u = v := by
  by_contra hn
  obtain ⟨L, _, hL⟩ := exists_dual_vector ℝ (u - v) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))
  have h₀ : L (u - v) = 0 := by rw [map_sub, tendsto_nhds_unique (hu L) (hv L), sub_self]
  rw [h₀] at hL
  exact hn (sub_eq_zero.mp (norm_eq_zero.mp hL.symm))

/-- **Lift of a strong limit in a closed convex constraint.** If `‖fₙ‖ ≤ A`, `fₙ ∈ C` with `C`
closed and convex, and `I fₙ → u`, then `u = I v` for some `v ∈ C` with `‖v‖ ≤ A`. -/
theorem exists_mem_lift_of_tendsto_of_norm_le
    {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (I : V →L[ℝ] Y)
    {f : ℕ → V} {u : Y} {A : ℝ} (hA : ∀ n, ‖f n‖ ≤ A) {C : Set V}
    (hC : IsClosed C) (hconv : Convex ℝ C) (hf : ∀ n, f n ∈ C)
    (hu : Tendsto (fun n ↦ I (f n)) atTop (𝓝 u)) :
    ∃ v : V, I v = u ∧ ‖v‖ ≤ A ∧ v ∈ C := by
  obtain ⟨ns, v, hns, hv⟩ := exists_weakTendsto_subseq_of_norm_le hA
  have hlim : WeakTendsto (fun n ↦ I (f (ns n))) u :=
    weakTendsto_of_tendsto (hu.comp hns.tendsto_atTop)
  exact ⟨v, eq_of_weakTendsto_of_weakTendsto (hv.map I) hlim,
    hv.norm_le_of_frequently (Frequently.of_forall fun n ↦ hA (ns n)),
    mem_of_weakTendsto_of_isClosed_convex hC hconv (fun n ↦ hf (ns n)) hv⟩

/-- **Lift of a strong limit.** If `‖fₙ‖ ≤ A` and `I fₙ → u`, then `u = I v` with `‖v‖ ≤ A`. -/
theorem exists_lift_of_tendsto_of_norm_le
    {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (I : V →L[ℝ] Y)
    {f : ℕ → V} {u : Y} {A : ℝ} (hA : ∀ n, ‖f n‖ ≤ A)
    (hu : Tendsto (fun n ↦ I (f n)) atTop (𝓝 u)) :
    ∃ v : V, I v = u ∧ ‖v‖ ≤ A := by
  obtain ⟨v, hv, hV, _⟩ := exists_mem_lift_of_tendsto_of_norm_le I hA
    isClosed_univ (convex_univ (𝕜 := ℝ) (E := V)) (fun _ ↦ mem_univ _) hu
  exact ⟨v, hv, hV⟩

end PDEResLib
