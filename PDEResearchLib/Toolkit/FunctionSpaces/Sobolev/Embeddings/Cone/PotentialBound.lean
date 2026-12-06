import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.AveragingLp
import PDEResearchLib.Toolkit.HarmonicAnalysis.Potential.RieszPotentialLp
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkpDeriv

/-!
# The pointwise Riesz-potential bound for Sobolev functions on cones

Let `E` be a finite-dimensional real normed space of dimension `n ≥ 2` with an additive Haar
measure `μ`, `F` a real Banach space, `1 ≤ p < ∞`, and let `A ⊆ U` with `U` open and
`finiteCone x c h r ⊆ U` for every `x ∈ A` (cones with a fixed axis `c`, aperture `r > 0` and
height `h > 0`, `Sobolev/Domains/Cone.lean`). This file proves that every
`f ∈ W^{1,p}(U; F)` satisfies, for a.e. `x ∈ A`,
`‖f(x) - A_{h/2} f(x)‖ ≤ Λ I₁(1_U ‖Df‖)(x)`,
where `A_ρ` is the cone average of `Sobolev/Embeddings/Cone/Averaging.lean`,
`I₁ g (x) = ∫ ‖x - z‖^{1-n} g(z) dz` is the Riesz potential of order one
(`PDEResLib.rieszPotential`) and `Λ = 2^{3n+1} (‖c‖ + r)^{2n} / (μ(B₁) r^{2n})`
(`PDEResLib.MemWkp.ae_enorm_sub_coneAverage_le_rieszPotential`). No density argument is used.

## Main results

* `PDEResLib.convex_finiteCone`: finite cones are convex.
* `PDEResLib.MemWkp.enorm_coneAverage_half_sub_le`: the **dyadic increment in `L¹`**,
  `‖A_{ρ/2} f(x) - A_ρ f(x)‖ ≤ Λ₀ ρ^{1-n} ∫_{finiteCone x c (2ρ) r} ‖Df‖`.
* `PDEResLib.tsum_rpow_indicator_finiteCone_le`: the **dyadic kernel bound**
  `∑ⱼ ρⱼ^{1-n} 1_{finiteCone x c (2ρⱼ) r}(z) ≤ 2 (2(‖c‖+r))^{n-1} ‖z - x‖^{1-n}`, `ρⱼ = ρ₀ 2^{-j}`.
* `PDEResLib.MemWkp.ae_enorm_sub_coneAverage_le_rieszPotential`: the pointwise bound above.

Auxiliary: `PDEResLib.tsum_indicator_two_pow_rpow_le` (`∑_{2ʲ < Q} 2^{ja} ≤ 2 Qᵃ`, `a ≥ 1`).

## Implementation notes

* The increments `A_{ρ/2} f - A_ρ f` are bounded by the `L¹` translation estimate on the convex
  open cone `finiteCone x c (2ρ) r` (Jensen and Tonelli, `enorm_coneAverage_half_sub_rpow_le`),
  so they only see `Df` on that cone. Summing over `ρⱼ = (h/2) 2^{-j}`, the cones overlap near the
  vertex, and the geometric sum `∑_{ρⱼ ≳ ‖z - x‖} ρⱼ^{1-n} ≲ ‖z - x‖^{1-n}` (which needs `n ≥ 2`)
  produces the Riesz kernel.
* `A_{ρⱼ} f → f` in `Lᵖ(A)` (`MemWkp.eLpNorm_sub_coneAverage_le`), hence a.e. along a subsequence,
  and telescoping gives the bound at a.e. vertex.
-/

open MeasureTheory Set Metric Filter Topology Module TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### Convexity of finite cones -/

section Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end Convex

/-! ### Dyadic sums -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The dyadic increments -/

section Increment

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

end Increment

end PDEResLib
