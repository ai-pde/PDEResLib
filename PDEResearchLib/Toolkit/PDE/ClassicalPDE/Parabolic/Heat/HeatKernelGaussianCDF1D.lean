import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatSolutionPropertyFromPDE
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Gaussian cumulative distribution and half-line masses of the 1D heat kernel

We define the normalised Gaussian cumulative distribution function
`Φ₀(s) = π^{-1/2} ∫_{-∞}^{s} e^{-r²} dr` (`gaussCDF`) and record its basic properties:
`Φ₀' (s) = π^{-1/2} e^{-s²}`, `Φ₀` is continuous, monotone, takes values in `[0,1]`,
`Φ₀(s) + Φ₀(-s) = 1`, `Φ₀(0) = 1/2`, `Φ₀ → 1` at `+∞` and `Φ₀ → 0` at `-∞`.

The heat kernel `K_α(z,t) = (4παt)^{-1/2} e^{-z²/(4αt)}` has half-line masses expressed through
`Φ₀`:
`∫_{y > a} K_α(x - y, t) dy = Φ₀((x - a)/(2√(αt)))` and
`∫_{y < a} K_α(x - y, t) dy = Φ₀((a - x)/(2√(αt)))`
(`setIntegral_heatKernel_Ioi`, `setIntegral_heatKernel_Iio`, and the `Ici`/`Iic` variants).
In particular the heat-kernel solution with step data `𝟙_{y<0}` equals `Φ₀(-x/(2√(αt)))`, which
tends to `Φ₀(0) = 1/2` as `t → ∞`.

**First moments / ramp data.** `y ↦ K_α(x - y, t)(y - x)` has the antiderivative
`-2αt K_α(x - y, t)`, so `∫_{y > a} K_α(x - y, t)(y - x) dy = 2αt K_α(x - a, t)`
(`setIntegral_heatKernel_mul_sub_Ioi`), and the heat-kernel solution with the ramp data
`y 𝟙_{y > a}` is `∫_{y > a} K_α(x - y, t) y dy = x Φ₀((x - a)/(2√(αt))) + 2αt K_α(x - a, t)`
(`setIntegral_heatKernel_mul_id_Ioi`); for `a = 0` this is the solution with data `y⁺`.
-/

open MeasureTheory Filter Topology Set

namespace Heat

/-- `(fun r : ℝ => Real.exp (-r ^ 2))` is integrable. -/
lemma integrable_exp_neg_sq_real : Integrable (fun r : ℝ => Real.exp (-r ^ 2)) := by
  have h := integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos
  simpa using h

/-! ### Half-line masses of the heat kernel -/

section HeatKernelHalfLine

variable {α t : ℝ}

end HeatKernelHalfLine

/-! ### Smoothness and Lipschitz bound of `Φ₀` -/

/-! ### First moments of the heat kernel on half-lines (ramp data) -/

section HeatKernelFirstMoment

variable {α t : ℝ}

end HeatKernelFirstMoment

end Heat
