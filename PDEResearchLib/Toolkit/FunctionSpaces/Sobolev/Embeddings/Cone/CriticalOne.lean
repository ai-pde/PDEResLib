import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.Critical
import PDEResearchLib.Toolkit.HarmonicAnalysis.Potential.RieszPotentialWeak
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Truncation
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.SobolevInequality

/-!
# The critical Sobolev embedding `W^{1,1} ↪ L^{n/(n-1)}` under the cone condition

Let `E` be a finite-dimensional real normed space of dimension `n ≥ 2` with an additive Haar
measure `μ`. This file proves the endpoint `p = 1` of the critical Sobolev embedding on open sets
with the cone condition: `‖f‖_{L^{n/(n-1)}(Ω)} ≤ C (‖f‖_{L¹(Ω)} + ‖Df‖_{L¹(Ω)})` for real-valued
`f ∈ W^{1,1}(Ω)`. The Riesz potential `I₁` is not bounded from `L¹` to `L^{n/(n-1)}`, so the
Hardy–Littlewood–Sobolev route of `Critical.lean` gives only a weak-type estimate; the
strong estimate follows by Maz'ya's truncation argument.

## Main results

* `PDEResLib.rpow_mul_measure_lt_enorm_le_of_forall_finiteCone_subset`: the **weak-type
  estimate** `λ^{1*} μ{x ∈ A : M ‖f‖_{L¹(U)} + λ < ‖f x‖} ≤ C_w ‖Df‖_{L¹(U)}^{1*}`, `1* = n/(n-1)`,
  `M = μ(coneBall c r (h/2))⁻¹`, for `f ∈ W^{1,1}(U; F)`, `F` any Banach space, with the explicit
  constant `C_w = Λ^{1*} n μ(B₁) 2^{1*}`.
* `PDEResLib.exists_eLpNorm_sobolevConjugate_one_restrict_le_of_forall_finiteCone_subset`: the
  **strong estimate** for cones with a fixed axis (real-valued `f`).
* `PDEResLib.exists_eLpNorm_sobolevConjugate_one_restrict_le_of_coneConditionOn`,
  `PDEResLib.HasConeCondition.exists_eLpNorm_sobolevConjugate_one_le`: under the cone condition;
  `PDEResLib.MemWkp.memLp_sobolevConjugate_one_of_hasConeCondition` (membership).

## Implementation notes

The weak-type estimate combines the pointwise bound
`‖f - A_{h/2} f‖ ≤ Λ I₁(1_U ‖Df‖)` (`PotentialBound.lean`), the bound `‖A_{h/2} f‖ ≤ M ‖f‖_{L¹}`
and the weak type `(1, n/(n-1))` of `I₁` (`PDEResLib.rpow_mul_measure_lt_rieszPotential_le`). The
truncation step follows `Sobolev/Compactness/ConvexSobolev.lean`: the weak estimate is
applied to the dyadic slices `min ((|f| - a)⁺) a`, `a = τ 2ᵏ`, whose differentials live on the
disjoint sets `{a < |f| < 2a}`, at the base level `τ = 2 M ‖f‖_{L¹(U)}`, which makes the mean
terms negligible. No bound on the measure of `U` or `A` is needed.
-/

open MeasureTheory Set Metric Filter Topology Module TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

end PDEResLib
