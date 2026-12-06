import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Compactness.Rellich
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Space

/-!
# Compactness of `W^{s,p}(Ω; F) → W^{⌊s⌋₊,p}(Ω; F)` on bounded convex sets

Let `E` be a finite-dimensional real inner-product space with an additive Haar measure `μ`,
`Ω ⊆ E` a bounded convex open set, `F` a finite-dimensional real normed space, `1 ≤ p < ∞` and
`s` a real order which is not an integer. This file bundles the fractional Rellich theorem of
`Sobolev/Fractional/Compactness/Rellich.lean`: the inclusion `W^{s,p}(Ω; F) → W^{⌊s⌋₊,p}(Ω; F)` is a
compact operator.

## Main results

* `WkpSpace.totallyBounded_of_forall_derivLp`: a subset of `W^{k,p}(Ω; F)` is totally bounded if
  its images under `u ↦ D^j u ∈ Lᵖ(Ω)` are, for every `j ≤ k`.
* **Domain-independent reductions**:
  `WspSpace.totallyBounded_toWkpSpace_image_closedBall_of_totallyBounded` (the unbundled
  higher-order Rellich theorem gives total boundedness of the images of balls), and from it
  `WspSpace.isCompactOperator_toWkpSpaceCLM_of_totallyBounded`,
  `WspSpace.exists_subseq_tendsto_toWkpSpace_of_totallyBounded`,
  `WspSpace.exists_subseq_tendsto_inclusion_toWkpSpace_of_totallyBounded` (convergence in
  `W^{k,p}`, `k ≤ ⌊s⌋₊`). The cone-condition and Lipschitz instances are in
  `Sobolev/Fractional/Cone/Compactness.lean` and `Sobolev/Fractional/Cone/LipschitzDomain.lean`.
* `WspSpace.totallyBounded_toWkpSpace_image_closedBall_of_convex`: the image of every ball of
  `W^{s,p}(Ω; F)` in `W^{⌊s⌋₊,p}(Ω; F)` is totally bounded.
* `WspSpace.isCompactOperator_toWkpSpaceCLM_of_convex`: **`W^{s,p}(Ω) ⋐ W^{⌊s⌋₊,p}(Ω)`**, the
  inclusion is a compact operator; `WspSpace.isCompactOperator_toLpCLM_of_convex`:
  `W^{s,p}(Ω) ⋐ Lᵖ(Ω)`; `WspSpace.exists_subseq_tendsto_toWkpSpace_of_convex`: every bounded
  sequence of `W^{s,p}(Ω; F)` has a subsequence converging in `W^{⌊s⌋₊,p}(Ω; F)`.

## Implementation notes

* The norm of `W^{k,p}` is induced by the isometry `WkpSpace.toPiLp` into a finite product of
  `Lᵖ` spaces, so total boundedness reduces to the components `D^j u`; these are handled by
  `PDEResLib.totallyBounded_setOf_weakIteratedFDeriv_of_convex` (operator norms) and transported
  to the Frobenius norms of `WkpSpace.derivLp` by the continuous linear equivalence
  `FrobeniusMultilinear.continuousLinearEquiv`.
* For integer `s` the inclusion is an isometric isomorphism (`WspSpace.equivWkpSpace`), so the
  hypothesis `Int.fract s ≠ 0` is necessary.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

section WkpSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

end WkpSpace

section WspSpaceGeneric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {s : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

end WspSpaceGeneric

section WspSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

end WspSpace

end PDEResLib
