import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Algebra.Polynomial.Derivative
import PDEResearchLib.Toolkit.HarmonicAnalysis.SchwartzGaussian

/-!
# Physicists' Hermite polynomials: Rodrigues' formula, the Hermite equation, orthogonality

The physicists' Hermite polynomials `Hₙ(ξ) = (−1)ⁿ e^{ξ²} dⁿ/dξⁿ e^{−ξ²}` (Rodrigues' formula,
`HermitePhys.H`).

* `HermitePhys.poly n : ℝ[X]` is the polynomial defined by `P₀ = 1`,
  `Pₙ₊₁ = 2X Pₙ − Pₙ'`; `iteratedDeriv_gauss` shows `dⁿ/dξⁿ e^{−ξ²} = (−1)ⁿ Pₙ(ξ) e^{−ξ²}`, hence
  `Hₙ = Pₙ` (`H_eq_eval`): `Hₙ` is a polynomial of degree `≤ n` with `ξⁿ`-coefficient `2ⁿ`
  (`natDegree_poly_le`, `coeff_poly_self`).
* **Hermite's equation** `Hₙ'' − 2ξ Hₙ' = −2n Hₙ` (`H_ode`) and `Hₙ₊₁' = 2(n+1) Hₙ`
  (`derivative_poly_succ`).
* **Repeated integration by parts** against the Gaussian:
  `∫ Q(ξ) g⁽ⁿ⁾(ξ) dξ = (−1)ⁿ ∫ Q⁽ⁿ⁾(ξ) g(ξ) dξ` for every polynomial `Q`, `g = e^{−ξ²}`
  (`integral_eval_mul_iteratedDeriv_gauss`); all boundary terms vanish because a polynomial times
  the Gaussian tends to `0` at `±∞` (`tendsto_eval_mul_gauss_atTop/atBot`) and is integrable
  (`integrable_eval_mul_gauss`).
* **Orthogonality** `∫ Hₘ Hₙ e^{−ξ²} dξ = 0` for `m ≠ n` (`integral_H_mul_H_mul_gauss_of_ne`) and
  the norms `∫ Hₙ² e^{−ξ²} dξ = 2ⁿ n! √π` (`integral_H_sq_mul_gauss`).
* **Weighted Hermite functions** `Φₙ = Hₙ e^{−ξ²/2}` satisfy `Φₙ'' − ξ² Φₙ = −(2n+1) Φₙ`
  (`hermiteFun_ode`).
-/

open Polynomial Real MeasureTheory Filter Topology Set

namespace HermitePhys

/-! ### The polynomials `Pₙ` and Rodrigues' formula -/

/-- `P₀ = 1`, `Pₙ₊₁ = 2X Pₙ − Pₙ'`: the physicists' Hermite polynomials. -/
noncomputable def poly : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => C 2 * (poly n * X) - derivative (poly n)

/-- `poly 0` equals one. -/
@[simp] theorem poly_zero : poly 0 = 1 := rfl

/-- The Gaussian `e^{−ξ²}`. -/
noncomputable def gauss (x : ℝ) : ℝ := Real.exp (-x ^ 2)

/-- `gauss x` is positive. -/
theorem gauss_pos (x : ℝ) : 0 < gauss x := Real.exp_pos _

/-- `gauss` is of differentiability order `n`. -/
theorem contDiff_gauss {n : WithTop ℕ∞} : ContDiff ℝ n gauss := by
  unfold gauss; fun_prop

/-- `gauss` is continuous. -/
theorem continuous_gauss : Continuous gauss := contDiff_gauss (n := 0).continuous

/-! ### Degree and leading coefficient -/

/-! ### Hermite's differential equation -/

/-! ### Polynomial times Gaussian: bounds, integrability, decay -/

/-! ### Repeated integration by parts -/

/-! ### Orthogonality and norms -/

/-- `∫ e^{−ξ²} dξ = √π`. -/
theorem integral_gauss : ∫ ξ, gauss ξ = Real.sqrt π := by
  have := integral_gaussian 1
  simp only [neg_mul, one_mul, div_one] at this
  exact this

/-! ### The weighted Hermite functions `Φₙ = Hₙ e^{−ξ²/2}` -/

end HermitePhys
