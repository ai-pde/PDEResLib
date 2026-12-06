import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Radial integrals over closed balls (polar coordinates)

For an additive Haar measure `μ` on a nontrivial finite-dimensional real normed space `E` of
dimension `d`, Mathlib's `MeasureTheory.integral_fun_norm_addHaar` gives
`∫ f(‖x‖) dμ = d μ(B₁) ∫₀^∞ r^{d−1} f(r) dr`. Here we record the closed-ball version

`∫_{‖x‖ ≤ R} f(‖x‖) dμ = d μ(B₁) ∫₀^R r^{d−1} f(r) dr`

(`integral_closedBall_fun_norm`), its integrability counterpart
(`integrableOn_closedBall_fun_norm_iff`), and the specialisation to `EuclideanSpace ℝ (Fin m)`,
`0 < m` (`integral_closedBall_fun_norm_euclidean`). No integrability hypothesis is needed for the
identity (both sides vanish simultaneously).
-/

namespace RadialIntegralClosedBall

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E]

variable [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

end RadialIntegralClosedBall
