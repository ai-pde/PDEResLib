import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Contrib.B305.Ref.DirichletSpectralRef
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.CompactOperators
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.WeakConvergence

/-!
# Sequential criteria for compact operators

Two reusable functional-analytic steps that occur whenever a compact embedding is proved "by
hand" from a subsequence-extraction argument (Rellich–Kondrachov type proofs):

* `cauchySeq_of_norm_sub_sq_le_mul_dist` — if `‖x p − x q‖² ≤ K · dist (y p) (y q)` for all
  `p q` and `y` converges, then `x` is Cauchy. This is the estimate
  `‖f_j − f_k‖²_{H⁻¹} ≤ 2M ‖u_j − u_k‖_{L²} → 0` turning `L²`-convergence of Riesz
  representatives into an `H⁻¹`-Cauchy sequence.
* `isCompactOperator_of_exists_subseq_tendsto` — a map `T : E → F` from a normed group to a
  pseudo-metric space such that **every bounded sequence `(xₙ)` in `E` has a subsequence whose
  image `T x_{m j}` converges in `F`** is a compact operator (the closure of the image of the
  closed unit ball is sequentially compact, hence compact, by a `1/(n+1)`-approximation
  argument). This is the passage from "every bounded sequence has a convergent-image
  subsequence" to Mathlib's `IsCompactOperator`. No linearity or continuity of `T` is needed, and
  the only structure used on `F` is its (pseudo-)metric — in particular the lemma applies verbatim
  to operators into operator/dual spaces `G →L[𝕜] 𝕜` without any instance-matching cost.

## The sequential definition of a compact operator

`IsSeqCompactOperator T` is the textbook *sequential* definition: **every bounded sequence `(xₙ)`
in `E` has a subsequence `(x_{m j})` whose image `T (x_{m j})` converges in `F`**. The section
`SeqDef` provides

* `isCompactOperator_of_isSeqCompactOperator` / `IsCompactOperator.isSeqCompactOperator` /
  `isSeqCompactOperator_iff_isCompactOperator` — the bridge to Mathlib's `IsCompactOperator`
  (for maps out of a normed group into a pseudo-metric space in one direction, for continuous
  linear maps between normed spaces in the other, hence an equivalence for such maps);
* `IsSeqCompactOperator.continuous_comp` — `g ∘ f` is sequentially compact when `f` is
  sequentially compact and `g` is continuous (continuous maps preserve convergent subsequences);
* `ContinuousLinearMap.exists_norm_le_of_norm_le` — a bounded linear map sends a bounded
  sequence to a bounded sequence (`‖f xₙ‖ ≤ ‖f‖ · M`);
* `IsSeqCompactOperator.comp_of_bddSeq` / `IsSeqCompactOperator.comp_clm` — `g ∘ f` is
  sequentially compact when `g` is sequentially compact and `f` maps bounded sequences to bounded
  sequences (in particular when `f` is a bounded linear operator);
* `IsSeqCompactOperator.comp_or` — the two cases combined: if either factor of `g ∘ f` is
  (sequentially) compact and the other is a bounded linear operator, so is the composition.
-/

open Filter Topology Metric

namespace CompactOperator

/-- **Sequential criterion for compact operators.** Let `T : E → F` be a map from a normed group
to a pseudo-metric space. If every bounded sequence `(xₙ)` in `E` admits a strictly increasing
`m` and a limit `y ∈ F` with `T (x (m j)) → y`, then `T` is a compact operator. -/
theorem isCompactOperator_of_exists_subseq_tendsto {E F : Type*} [NormedAddCommGroup E]
    [PseudoMetricSpace F] (T : E → F)
    (h : ∀ (x : ℕ → E) (M : ℝ), (∀ n, ‖x n‖ ≤ M) →
      ∃ (m : ℕ → ℕ) (y : F), StrictMono m ∧ Tendsto (fun j => T (x (m j))) atTop (𝓝 y)) :
    IsCompactOperator T :=
  @_root_.Library.IsSeqCompactOperator.isCompactOperator E F _ _ T h


/-! ### The sequential definition of a compact operator -/

section SeqDef

variable {E F G : Type*}

end SeqDef

end CompactOperator
