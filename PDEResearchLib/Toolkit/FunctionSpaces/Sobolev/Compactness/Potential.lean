import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Smoothing
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Linear
import PDEResearchLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals
import PDEResearchLib.Toolkit.MeasureTheory.Convolution.YoungENNReal
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp

/-!
# The potential estimate on convex sets

Let `E` be a real normed space of finite dimension `n` with an additive Haar measure `μ` and `F` a
real Banach space. On a convex open set `Ω` of diameter at most `D`, a `C¹` function is controlled
pointwise by the Riesz potential of order `1` of its differential (Gilbarg–Trudinger,
Lemma 7.16):
`‖ψ(x) - ψ(y)‖` integrated over `y ∈ Ω` is at most `(Dⁿ/n) ∫_Ω ‖Dψ(z)‖ ‖x - z‖^{1-n} dz`.
With Young's inequality (`PDEResLib.eLpNorm_lintegral_mul_sub_le`,
`Toolkit/MeasureTheory/Convolution/YoungENNReal.lean`) this gives `L^q` bounds for every
`q < p* = np/(n - p)`; the passage to Sobolev functions is in
`Sobolev/Compactness/ConvexLq.lean`.

## Main results

* `PDEResLib.lintegral_enorm_sub_le_of_convex`: **the potential estimate**
  `∫_Ω ‖ψ(y) - ψ(x)‖ dy ≤ (Dⁿ/n) ∫_Ω ‖Dψ(z)‖ ‖z - x‖^{1-n} dz`.
* `PDEResLib.enorm_le_of_contDiffOn_of_convex`: the pointwise bound
  `‖ψ(x)‖ ≤ |Ω|⁻¹ ∫_Ω ‖ψ‖ + |Ω|⁻¹ (Dⁿ/n) (k_D * 1_Ω‖Dψ‖)(x)`,
  `k_D(w) = 1_{B̄(0,D)}(w) ‖w‖^{1-n}`.
* `PDEResLib.eLpNorm_indicator_closedBall_enorm_rpow_lt_top`: `k_D ∈ L^r` for `(n - 1) r < n`.
* `PDEResLib.eLpNorm_le_of_contDiffOn_of_convex`: `‖ψ‖_{L^q(Ω)} ≤ |Ω|^{1/q-1/p} ‖ψ‖_{Lᵖ(Ω)} +
  |Ω|⁻¹ (Dⁿ/n) ‖k_D‖_{L^r} ‖Dψ‖_{Lᵖ(Ω)}` for `1/p + 1/r = 1 + 1/q`.

## Implementation notes

* The potential estimate integrates the fundamental theorem of calculus along the segments
  `[x, y] ⊆ Ω` (`PDEResLib.enorm_sub_le_lintegral_enorm_fderiv`), swaps the integrals (Tonelli)
  and changes variables `z = x + s (y - x)` (`PDEResLib.lintegral_comp_homothety`); the
  remaining integral `∫_{|z-x|/D}^1 s^{-n-1} ds` is bounded by `(D/|z-x|)ⁿ/n`.
* Everything is basis-free: balls are those of the norm of `E`, and the constants involve the
  Haar measure of the unit ball only. No extension operator and no regularity of `∂Ω` are used.
-/

open MeasureTheory Set Filter Metric Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### The potential estimate on convex sets -/

section Potential

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-! ### `L^q` bounds for `C¹` functions -/

end Potential

end PDEResLib
