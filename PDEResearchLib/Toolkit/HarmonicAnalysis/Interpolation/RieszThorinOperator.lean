import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities

/-!
# The Riesz–Thorin interpolation theorem for operators on `L^{p₀} + L^{p₁}` (statement)

Textbook form of the Riesz–Thorin theorem (Folland, *Real Analysis*, 6.27; Grafakos, *Classical
Fourier Analysis*, 1.3.4): let `(X, μ)`, `(Y, ν)` be σ-finite measure spaces,
`1 ≤ p₀, q₀, p₁, q₁ ≤ ∞`, and let `T` be a linear operator defined on `L^{p₀}(μ) + L^{p₁}(μ)`
with values in measurable functions on `Y`, such that

  `‖T f‖_{L^{q₀}} ≤ C₀ ‖f‖_{L^{p₀}}` for `f ∈ L^{p₀}`,
  `‖T f‖_{L^{q₁}} ≤ C₁ ‖f‖_{L^{p₁}}` for `f ∈ L^{p₁}`.

Then for `0 ≤ θ ≤ 1` and `1/p = (1−θ)/p₀ + θ/p₁`, `1/q = (1−θ)/q₀ + θ/q₁`,

  `‖T f‖_{L^q} ≤ C₀^{1−θ} C₁^θ ‖f‖_{L^p}` for every `f ∈ L^p`

(every `f ∈ L^p` lies in `L^{p₀} + L^{p₁}`, so `T f` is defined).

* `Interpolation.MemLpSum f p₀ p₁ μ` — `f ∈ L^{p₀} + L^{p₁}`.
* `Interpolation.RieszThorinOperator μ ν T p₀ q₀ p₁ q₁ C₀ C₁` — the theorem for the operator `T`,
  stated as a predicate (hypotheses → conclusion) so that it can be hypothesised exactly as the
  sources do ("by the Riesz–Thorin interpolation theorem …").  The operator is given as a map on
  *functions* `(X → ℂ) → (Y → ℂ)`; linearity is required only a.e. and only on
  `L^{p₀} + L^{p₁}`, and `T f` is required to be a.e. strongly measurable there.

This differs from the variant that concludes only for `f ∈ L^{p₀} ∩ L^{p₁}` (enough, e.g., for
the Hausdorff–Young inequality); the present form is the one needed when the interpolated estimate
is asserted on all of `L^p` (Young's convolution inequality via interpolation,
`Toolkit/MeasureTheory/Convolution/YoungInterpolation.lean`).  The theorem itself (Thorin's
three-lines argument) is not proved in this module.
-/

open MeasureTheory
open scoped ENNReal

namespace Interpolation

variable {X : Type*} [MeasurableSpace X]

end Interpolation
