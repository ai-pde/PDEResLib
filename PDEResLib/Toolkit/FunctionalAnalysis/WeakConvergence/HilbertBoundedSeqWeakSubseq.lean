import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.HilbertWeakCompactness
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Weak sequential compactness of bounded sequences in a separable Hilbert space

`bounded_seq_weak_subseq`: every bounded sequence in a separable real Hilbert space has a weakly
convergent subsequence. This removes the infinite-dimensionality hypothesis of
`bounded_seq_weak_subseq_in_hilbert` (`HilbertWeakCompactness.lean`): in finite dimension the
closed ball is compact (Heine–Borel), so a bounded sequence even has a norm-convergent
subsequence, and norm convergence implies weak convergence.
-/

open Filter Topology
open scoped InnerProductSpace

/-- **Weak sequential compactness of the ball** in a separable real Hilbert space: a bounded
sequence `(xₙ)` has a subsequence `x_{s k}` and a limit `a` with `⟪x_{s k}, v⟫ → ⟪a, v⟫` for every
`v`. -/
theorem bounded_seq_weak_subseq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {x : ℕ → H} {C : ℝ}
    (h_bdd : ∀ n, ‖x n‖ ≤ C) :
    ∃ (s : ℕ → ℕ) (a : H), StrictMono s ∧
      ∀ v : H, Tendsto (fun k => ⟪x (s k), v⟫_ℝ) atTop (𝓝 ⟪a, v⟫_ℝ) := by
  by_cases hfd : FiniteDimensional ℝ H
  · haveI := hfd
    have hK : IsCompact (Metric.closedBall (0 : H) C) := isCompact_closedBall 0 C
    obtain ⟨a, -, s, hs, hconv⟩ :=
      hK.tendsto_subseq (x := x) fun n => mem_closedBall_zero_iff.mpr (h_bdd n)
    refine ⟨s, a, hs, fun v => ?_⟩
    have hc : Continuous fun y : H => ⟪y, v⟫_ℝ := continuous_id.inner continuous_const
    exact (hc.tendsto a).comp hconv
  · exact bounded_seq_weak_subseq_in_hilbert hfd h_bdd
