import PDEResearchLib.Toolkit.HarmonicAnalysis.Potential.RieszPotentialLp

/-!
# The weak-type endpoint of the Hardy–Littlewood–Sobolev inequality

Let `E` be a finite-dimensional real normed space of dimension `n ≥ 1` with an additive Haar measure
`μ`, `ω = μ(B(0,1))` and `0 < α < n`. The Riesz potential `I_α` (`PDEResLib.rieszPotential`) is
not bounded from `L¹` to `L^{n/(n-α)}`, but it is of **weak type `(1, n/(n-α))`**:
`t^{n/(n-α)} μ{I_α f > t} ≤ (n ω / α) (2 ‖f‖_{L¹})^{n/(n-α)}`
(`PDEResLib.rpow_mul_measure_lt_rieszPotential_le`).

## Implementation notes

The kernel is split at the radius `R` with `R^{α-n} ‖f‖_{L¹} = t/2`: the far part is then
`≤ t/2` everywhere, and the near part has `L¹` norm `≤ (n R^α ω / α) ‖f‖_{L¹}` (Tonelli), so
Chebyshev's inequality bounds the measure of `{near part ≥ t/2}`.
-/

open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

end PDEResLib
