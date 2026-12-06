import PDEResearchLib.Toolkit.MeasureTheory.Lp.LpDualityRepresentation
import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.WeakConvergenceSequences
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.LpDuality
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.WeakConvergence

/-!
# Weak convergence and weak sequential compactness in `L^p`, `1 < p < ∞`

For a finite measure `μ` and `1 < p < ∞` with conjugate exponent `q` (`1/p + 1/q = 1`):

* `LpDuality.weakTendsto_iff_forall_integral`: weak convergence `u_k ⇀ u` in `L^p(μ)` (i.e.
  `Λ(u_k) → Λ(u)` for every `Λ ∈ (L^p)*`, `WeakConv.WeakTendsto`) holds **iff**
  `∫ u_k h → ∫ u h` for every `h ∈ L^q(μ)` — the textbook definition of weak convergence in `L^p`
  (Evans Appendix D), by the duality `(L^p)* = L^q` (`LpDuality.exists_Lq_rep`);
* `LpDuality.exists_subseq_weakTendsto`: **weak sequential compactness**: every bounded sequence
  in `L^p(μ)` has a weakly convergent subsequence (`μ` on a countably generated σ-algebra, so that
  `L^q(μ)` is separable). Proof: the pairings `h ↦ ∫ h u_k` form a bounded sequence in the dual of
  the separable space `L^q`; the sequential Banach–Alaoglu theorem (`WeakDual.isSeqCompact_closedBall`)
  gives a weak-* convergent subsequence, whose limit functional is represented by some `u ∈ L^p`
  by duality `(L^q)* = L^p`.
* `LpDuality.exists_subseq_weakTendsto_fin`: the same for finitely many sequences simultaneously
  (one common subsequence), by induction.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace WeakConv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

end WeakConv

namespace LpDuality

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]

end LpDuality
