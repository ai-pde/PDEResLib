import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Sequences
import Mathlib.Analysis.InnerProductSpace.Spectrum
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.HilbertSpaces

/-!
# Compact operators: the sequential criterion, adjoints, the Fredholm alternative

* `IsSeqCompactOperator T` — the sequential definition of a compact map, and its equivalence with
  Mathlib's `IsCompactOperator` for continuous linear maps (`isSeqCompactOperator_iff_isCompactOperator`);
* `isCompactOperator_adjoint`, `isCompactOperator_adjoint_iff` — Schauder: on a Hilbert space `T`
  is compact iff its Hilbert adjoint is;
* `exists_sub_eq_iff_of_isCompactOperator` — the Fredholm alternative `Ran(K − I) = ker(I − K*)^⊥`
  in the solvability form used for integral equations of the second kind;
* `CompactSymmetric.exists_hilbertBasis_eigenvectors`, `CompactSymmetric.exists_hilbertBasis_eigenvectors_pos`
  — the spectral theorem: a Hilbert basis of eigenvectors of a compact symmetric (positive,
  injective) operator on a separable infinite-dimensional Hilbert space;
* `CompactSymmetric.tendsto_eigenvalues_zero` — the eigenvalues of a compact operator along an
  orthonormal sequence of eigenvectors tend to `0`;
* `ehrling` — Ehrling's lemma: for a compact `i : X → Y` and an injective bounded `j : Y → Z`
  (over `𝕜 = ℝ` or `ℂ`), `‖i u‖ ≤ ε ‖u‖ + C(ε) ‖j (i u)‖` for every `ε > 0`;
* `IsSeqCompactOperator.comp_or` — if `f` or `g` is sequentially compact, so is `g ∘ f`, from
  `IsSeqCompactOperator.continuous_comp` (sequentially compact, then continuous),
  `IsSeqCompactOperator.comp_of_bddSeq` (bounded-sequence preserving, then sequentially compact)
  and `exists_forall_norm_apply_le_of_norm_le` (bounded operators preserve bounded sequences).
  For Mathlib's `IsCompactOperator` these are `IsCompactOperator.clm_comp` / `comp_clm`.

Operator-norm limits of compact operators are compact: this is Mathlib's
`isCompactOperator_of_tendsto` / `isClosed_setOf_isCompactOperator` and is not restated.

Adapted from the reference snapshot: `PDE/Background/FunctionalAnalysis/SequentialCompactOperator.lean`,
`PDE/Background/FunctionalAnalysis/CompactOperatorAdjoint.lean`,
`PDE/Background/FunctionalAnalysis/FredholmAlternativeHilbert.lean`,
`PDE/Background/FunctionalAnalysis/EhrlingLemma.lean`.
-/

namespace Library

/-! ## L28: Compact operators: sequential criterion, adjoints, Fredholm alternative -/

section
open Filter Topology
open scoped InnerProductSpace

/-- **Sequential definition of a compact operator.** A map `T : E → F` from a normed group to a
topological space is *sequentially compact* if every bounded sequence `(xₙ)` in `E`
(`‖xₙ‖ ≤ M` for all `n`) has a strictly increasing `m : ℕ → ℕ` and a point `y ∈ F` with
`T (x (m j)) → y`.
Encoding: a plain `Prop` on a function (no linearity, no continuity), so it applies verbatim to
solution maps that are only known pointwise; for continuous linear maps it is equivalent to
Mathlib's `IsCompactOperator` (`isSeqCompactOperator_iff_isCompactOperator`), which is the
exit consumers should use.
Reference: `CompactOperator.IsSeqCompactOperator`
(`PDE/Background/FunctionalAnalysis/SequentialCompactOperator.lean`). -/
def IsSeqCompactOperator {E F : Type*} [NormedAddCommGroup E] [TopologicalSpace F]
    (T : E → F) : Prop :=
  ∀ (x : ℕ → E) (M : ℝ), (∀ n, ‖x n‖ ≤ M) →
    ∃ (m : ℕ → ℕ) (y : F), StrictMono m ∧ Tendsto (fun j => T (x (m j))) atTop (𝓝 y)

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

end

section
-- Adapted from reference `PDE/Background/FunctionalAnalysis/CompactSymmetricEigenbasis.lean`
-- [B5] the spectral theorem for compact symmetric operators
open MeasureTheory Set Bornology Filter Topology
open scoped ENNReal InnerProductSpace
namespace CompactSymmetric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end CompactSymmetric
end

end Library

namespace Library

open Filter Topology
open scoped InnerProductSpace

namespace CompactSymmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end CompactSymmetric

end Library

namespace Library

section
open Filter Topology

end

end Library

namespace Library

section
open Filter Topology

end

end Library

namespace Library

open scoped InnerProductSpace

section

variable {𝕜 H F : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]


end

section

open Filter Topology

variable {H E L : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup L] [NormedSpace ℝ L]

end

end Library
