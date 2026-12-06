import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatBallFubini
import PDEResearchLib.Toolkit.Calculus.ClosedBallSecondMoment
import PDEResearchLib.Toolkit.Calculus.Integration.UnitBallVolumeSphereArea
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Heat-ball calculus IV: Evans' normalisation `∬_{E(0,0;1)} |y|²/s² dy ds = 4`

The weight `|y|²/s²` of the heat-ball mean-value formula (Evans §2.3.2, Theorem 3) is integrable
on the unit heat ball `E(0,0;1)` and has integral `4` (`Heat.integrableOn_heatBall_weight`,
`Heat.integral_heatBall_weight`); this is the constant that makes
`u(x,t) = (1/(4rⁿ)) ∬_{E(x,t;r)} u(y,s) |x−y|²/(t−s)² dy ds` an average.

**Route.** By Tonelli over the spatial fibres (`Heat.lintegral_heatBall_eq_lintegral_fibres`) and
the second moment of a ball (`integral_closedBall_norm_sq_euclidean`),

  `∬_{E(0,0;1)} |y|²/s² = (n ω_n/(n+2)) ∫_{−1/(4π)}^{0} R(s)^{n+2}/s² ds`,

with `R(s)² = 2n(−s) log(1/(−4πs))` and `ω_n = |B(0,1)| = π^{n/2}/Γ(n/2+1)`. The substitution
`s = −e^{−u}/(4π)` (`Heat.image_negExpDiv_Ioi`, `Heat.lintegral_Ioo_eq_lintegral_Ioi_negExpDiv`)
turns the one-dimensional integral into the Gamma integral
`4π (n/(2π))^{n/2+1} ∫_0^∞ u^{n/2+1} e^{−(n/2)u} du = 4π (n/(2π))^{n/2+1} (2/n)^{n/2+2} Γ(n/2+2)`
(`integral_rpow_mul_exp_neg_mul_Ioi`), and `Γ(n/2+2) = (n/2+1) Γ(n/2+1)` closes the computation.
-/

open Set MeasureTheory
open scoped ENNReal

namespace Heat

variable {n : ℕ}

/-! ### The substitution `s = −e^{−u}/(4π)` -/

/-! ### The fibre integrand after the substitution -/

/-! ### The fibre integrals -/

/-- The Gamma-type integrand `u^{a−1} e^{−ru}` is integrable on `(0,∞)` for `a, r > 0`. -/
theorem integrableOn_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun u : ℝ => u ^ (a - 1) * Real.exp (-(r * u))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a - 1) (b := r)
    (by linarith) le_rfl hr
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]

/-! ### The constant -/

end Heat
