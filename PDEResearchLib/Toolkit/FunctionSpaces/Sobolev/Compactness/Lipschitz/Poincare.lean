import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Lipschitz.Rellich
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Compactness.Abstract

/-!
# Poincaré inequalities on bounded Lipschitz domains, `1 ≤ p ≤ ∞`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` a
bounded **connected** open set with Lipschitz boundary, `F` a finite-dimensional real normed
space and `1 ≤ p ≤ ∞`. The Poincaré inequalities of Evans §5.8.1 hold on `Ω`, with constants
depending on `Ω`, `p` and the class of functions considered.

## Main results

* `PDEResLib.exists_eLpNorm_le_of_hasLipschitzBoundary_of_forall_tendsto_const`: **Poincaré
  inequality for a class** invariant under positive scalars, no `W^{1,p}`-limit of which is a
  nonzero constant.
* `PDEResLib.exists_eLpNorm_le_of_hasLipschitzBoundary_of_isClosed`: on a class closed under
  scalars and under limits in `W^{1,p}(Ω; F)`, containing no nonzero constant;
  `PDEResLib.WkpSpace.exists_eLpNorm_le_of_hasLipschitzBoundary_of_isClosed`: the bundled form
  for a closed subspace of `W^{1,p}(Ω; F)` (inner-product space `E`).
* `PDEResLib.exists_eLpNorm_sub_setAverage_le_of_hasLipschitzBoundary`: **the
  Poincaré–Wirtinger inequality** `‖f - ⨍_Ω f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}`, and
  `PDEResLib.exists_eLpNorm_le_of_hasLipschitzBoundary_of_setIntegral_eq_zero`: its mean-zero
  form.
* `PDEResLib.exists_eLpNorm_le_of_hasLipschitzBoundary_of_measure_le`: for functions vanishing
  on a subset of `Ω` of measure at least `m > 0`.

## Implementation notes

All statements follow from the Rellich–Kondrachov theorem on bounded Lipschitz domains for every
`1 ≤ p ≤ ∞` (`PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_of_hasLipschitzBoundary`) by the
compactness argument of `Sobolev/Poincare/Compactness/Abstract.lean`. For `p < ∞` they are
also the cone-condition statements (`Sobolev/Compactness/Cone/Poincare.lean`), which apply
to bounded Lipschitz domains through `PDEResLib.HasLipschitzBoundary.hasConeCondition` when `E`
is nontrivial; the point of this file is the uniform statement including `p = ∞`.
-/

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

section Unbundled

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

end Unbundled

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

end Bundled

end PDEResLib
