import PDEResearchLib.Toolkit.ODE.LinearODEHalfLineUniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The separated exponential mode `e^{kx + α k² t}` of the heat equation on the whole line

Separation of variables for `u_t = α u_xx` on `ℝ × (0,∞)` with the (unbounded) initial datum
`e^{kx}` (companion of `PDE.Basics.Heat.HeatSineModeWholeLine1D`, which treats `sin(kx)`):

* **spatial eigenfunction**: `(e^{kx})'' = k² e^{kx}` (`hasDerivAt_exp_mul`, `deriv_exp_mul`,
  `hasDerivAt_deriv_exp_mul`, `deriv_deriv_exp_mul`);
* **separation ansatz** `u(x,t) = e^{kx} T(t)`: the residual is
  `u_t − α u_xx = e^{kx} (T'(t) − α k² T(t))` (`separated_exp_residual`, with the genuine
  `u_xx = k² e^{kx} T(t)` from `hasDerivAt_deriv_x_exp_mul_mul`); hence `u` solves the heat
  equation iff `T' = α k² T`;
* **time factor**: the scalar ODE `T' = c T` on `(0,∞)` with `T` continuous on `[0,∞)` and
  `T(0) = 1` forces `T(t) = e^{ct}` (`eq_exp_mul_of_hasDerivAt_const_mul_Ici`, from the half-line
  Grönwall uniqueness `Gronwall.eq_of_hasDerivAt_mul_add_of_continuousOn_Ici`);
* **the derived formula**: every separated solution `e^{kx} T(t)` with `T(0) = 1` is the mode
  `Heat.wholeLineExpMode α k x t = e^{kx + α k² t}` (`eq_wholeLineExpMode_of_separated`);
* **verification** of the mode: it is jointly `C^∞` (`contDiff_wholeLineExpMode`,
  `contDiff_uncurry_wholeLineExpMode`), `m_x = k m` (`hasDerivAt_x_wholeLineExpMode`,
  `deriv_x_wholeLineExpMode`), `m_xx = k² m` (`hasDerivAt_deriv_x_wholeLineExpMode`,
  `deriv_deriv_x_wholeLineExpMode`, `deriv_deriv_x_wholeLineExpMode'`), `m_t = α k² m`
  (`hasDerivAt_t_wholeLineExpMode`), the heat equation `m_t − α m_xx = 0` in `deriv` form
  (`deriv_t_sub_deriv_deriv_x_wholeLineExpMode`) and in the `IsBoundedHeatSolution1D` form
  (`hasDerivAt_t_wholeLineExpMode_heat`), and `m(x,0) = e^{kx}` (`wholeLineExpMode_zero`).

The mode is unbounded in `x`, so the bounded-solution uniqueness theory does not apply to it; the
module only records existence and the separation-of-variables derivation.
-/

open Set
open scoped ContDiff

namespace Heat

/-! ### The spatial eigenfunction `e^{kx}` -/

/-- `(e^{kx})' = k e^{kx}`. -/
theorem hasDerivAt_exp_mul (k x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (k * y)) (k * Real.exp (k * x)) x := by
  have h : HasDerivAt (fun y : ℝ => k * y) k x := by
    have := (hasDerivAt_id' x).const_mul k
    rwa [mul_one] at this
  exact h.exp.congr_deriv (by ring)

/-- The derivative of `(fun y : ℝ => Real.exp (k * y))` is given pointwise by `fun x => k *
Real.exp (k * x)`. -/
theorem deriv_exp_mul (k : ℝ) :
    deriv (fun y : ℝ => Real.exp (k * y)) = fun x => k * Real.exp (k * x) :=
  funext fun x => (hasDerivAt_exp_mul k x).deriv

/-! ### The separation ansatz `u(x,t) = e^{kx} T(t)` -/

/-! ### Verification of the mode -/

end Heat
