import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.HilbertWeakCompactness
import Mathlib.Analysis.Normed.Module.FiniteDimension
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.FlatChartRegularity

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
      ∀ v : H, Tendsto (fun k => ⟪x (s k), v⟫_ℝ) atTop (𝓝 ⟪a, v⟫_ℝ) :=
  _root_.Library.bounded_seq_weak_subseq h_bdd
