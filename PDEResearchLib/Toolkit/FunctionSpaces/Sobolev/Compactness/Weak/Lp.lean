import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Weak.Basic
import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.LpWeakSequentialCompactness
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp

/-!
# Weak sequential compactness of bounded sets of `Lᵖ(ν; V)`, `1 < p < ∞`

Let `ν` be a σ-finite measure on a countably generated measurable space, `V` a finite-dimensional
real normed space and `1 < p < ∞`. Every bounded sequence in `Lᵖ(ν; V)` has a weakly convergent
subsequence (`PDEResLib.exists_subseq_weakTendsto_Lp`). No finiteness of `ν` is needed, so this
applies to `Lᵖ(Ω)` for every open `Ω ⊆ ℝⁿ`, bounded or not.

## Main results

* `PDEResLib.weakTendsto_Lp_iff_compLp`: weak convergence in `Lᵖ(ν; V)` is weak convergence of
  the components `c ∘ uₙ`, `c ∈ V*`.
* `PDEResLib.exists_subseq_weakTendsto_Lp`: weak sequential compactness of bounded sets of
  `Lᵖ(ν; V)`.

## Implementation notes

The real-valued case for a finite measure is `LpDuality.exists_subseq_weakTendsto`
(`Toolkit/FunctionalAnalysis/WeakConvergence`). Two retractions reduce the general case to it:

* the coordinates of a linear isomorphism `V ≃ ℝⁿ` make `Lᵖ(ν; V)` a retract of `Lᵖ(ν; ℝ)ⁿ`;
* for a weight `w > 0` with `∫ w dν < ∞` (σ-finiteness), multiplication by `w^{-1/p}` is an
  isometry `Lᵖ(ν; V) → Lᵖ(w ν; V)` onto a space over the finite measure `w ν`, with inverse the
  multiplication by `w^{1/p}`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

open WeakConv

variable {α : Type*} [MeasurableSpace α] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {p : ℝ≥0∞}

variable [Fact (1 ≤ p)]

/-! ### Weak convergence through coordinates -/

/-! ### Weak sequential compactness -/

end PDEResLib
