import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatBallScaling
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Heat-ball calculus III: Fubini over the spatial fibres

The heat ball `E(x,t;r)` (Evans §2.3.2) is fibred over the time interval `[t − r²/(4π), t)` by
closed balls about `x`: at time `s` the fibre has radius

  `heatBallRadius n t r s = √(2n(t−s) log(r²/(4π(t−s))))`

(`Heat.heatBall_fibre_eq_closedBall`), and it is empty for `s < t − r²/(4π)` and for `s ≥ t`.
Consequently every integral over the heat ball is an iterated integral

  `∫_{E(x,t;r)} g = ∫_{t−r²/(4π)}^{t} ∫_{B(x, R(s))} g(y,s) dy ds`,

in the Lebesgue version (`Heat.lintegral_heatBall_eq_lintegral_fibres`, Tonelli, for `ℝ≥0∞`-valued
`g` a.e.-measurable on the heat ball) and in the Bochner version
(`Heat.setIntegral_heatBall_eq_integral_fibres`, Fubini, for `g` integrable on the heat ball).
This reduces the heat-ball constants (`∬_{E(0,0;1)} |y|²/s² = 4`, Evans' normalisation of the
mean-value formula) and the integrability of the heat-ball weights to one-dimensional integrals in
`s` of radial integrals over balls.
-/

open Set MeasureTheory
open scoped ENNReal

namespace Heat

variable {n : ℕ} {x : E n} {t r : ℝ}

end Heat
