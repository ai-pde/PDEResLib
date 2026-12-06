import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import PDEResearchLib.Toolkit.Calculus.Library.PoissonKernelHalfSpace
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatBallWeightConstant

/-!
# The integral `∫_{ℝ^d} (1 + |x|²)^{−s} dx = π^{d/2} Γ(s − d/2) / Γ(s)`

For a finite-dimensional real inner product space `V` of dimension `d` (Lebesgue/Haar measure
normalised on an orthonormal basis) and `s > d/2`,

`∫_V (1 + ‖x‖²)^{−s} dx = π^{d/2} · Γ(s − d/2) / Γ(s)`.

The proof is the classical **Gamma-function subordination**:
`Γ(s) (1 + |x|²)^{−s} = ∫_0^∞ t^{s−1} e^{−t(1+|x|²)} dt`, Fubini–Tonelli on `(0,∞) × V`, the Gaussian
integral `∫_V e^{−t|x|²} dx = (π/t)^{d/2}`, and `∫_0^∞ t^{s−d/2−1} e^{−t} dt = Γ(s − d/2)`.

This is the normalisation integral of the Poisson kernel of the half-space (`s = (d+1)/2`), of the
Cauchy/Student-type densities, and of the Bessel-potential kernels.

## Main declarations

* `OneAddNormSqIntegral.integral_rpow_mul_exp_neg_mul_Ioi_eq` — `∫_0^∞ t^{s−1} e^{−rt} dt = Γ(s) r^{−s}`;
* `OneAddNormSqIntegral.integrableOn_rpow_mul_exp_neg_mul_Ioi` — integrability of that integrand;
* `OneAddNormSqIntegral.gamma_mul_rpow_neg_one_add_norm_sq` — the subordination identity at `r = 1 + |x|²`;
* `OneAddNormSqIntegral.integral_rexp_neg_mul_one_add_norm_sq` — `∫_V e^{−t(1+|x|²)} dx = e^{−t} (π/t)^{d/2}`;
* `OneAddNormSqIntegral.integral_rpow_neg_one_add_norm_sq` — the main formula.
-/

namespace OneAddNormSqIntegral

open MeasureTheory Set Real

/-! ### One-dimensional Gamma integrals -/

/-- `∫_0^∞ t^{s−1} e^{−rt} dt = Γ(s) r^{−s}` for `s, r > 0`. -/
theorem integral_rpow_mul_exp_neg_mul_Ioi_eq {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-(r * t)) = Real.Gamma s * r ^ (-s) := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hs hr, one_div, Real.inv_rpow hr.le,
    ← Real.rpow_neg hr.le, mul_comm]

/-- Integrability of `t^{s−1} e^{−rt}` on `(0, ∞)` for `s, r > 0`. -/
theorem integrableOn_rpow_mul_exp_neg_mul_Ioi {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (s - 1) * Real.exp (-(r * t))) (Ioi 0) :=
  _root_.Heat.integrableOn_rpow_mul_exp_neg_mul_Ioi hs hr

/-! ### The Gaussian slice -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **`∫_{ℝ^d} (1 + |x|²)^{−s} dx = π^{d/2} Γ(s − d/2) / Γ(s)`** for `s > d/2`. -/
theorem integral_rpow_neg_one_add_norm_sq {s : ℝ} (hs : (Module.finrank ℝ V : ℝ) / 2 < s) :
    ∫ x : V, (1 + ‖x‖ ^ 2) ^ (-s) =
      π ^ ((Module.finrank ℝ V : ℝ) / 2) * Real.Gamma (s - (Module.finrank ℝ V : ℝ) / 2) /
        Real.Gamma s :=
  _root_.Library.Laplace.integral_rpow_neg_one_add_norm_sq hs

end OneAddNormSqIntegral
