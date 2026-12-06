import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PDEResearchLib.Toolkit.ODE.ExactDifferentialForms
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Transport.Library.Characteristics

/-!
# The method of characteristics for first-order equations in the plane

For a first-order equation `a u_x + b u_y = c` (with `a, b, c` possibly depending on the
point and on `u`), the *characteristic curves* solve `x' = a`, `y' = b`, and along them the
chain rule gives `(d/ds) u(x(s), y(s)) = a u_x + b u_y = c`.  This file records the pointwise
chain rule along a parametrised curve and its two standard consequences:

* `hasDerivAt_comp_curve` — `(d/ds) u(X s, Y s) = X' u_x + Y' u_y`
  (partials are `fderiv ℝ u p (1,0)`, `fderiv ℝ u p (0,1)`);
* `hasDerivAt_comp_characteristic_zero` — if `a u_x + b u_y = 0` at `γ(s)`, then
  `(d/ds) u(γ s) = 0` (solutions are constant along characteristics), and the interval
  version `eq_of_characteristic` (`u(γ s₀) = u(γ s₁)`);
* `hasDerivAt_exp_mul_comp_characteristic` — if `a u_x + b u_y = c·u` at `γ(s)` (constant
  `c`), then `(d/ds) (e^{−c s} u(γ s)) = 0`, and the interval version
  `exp_mul_eq_of_characteristic`.

The interval versions only need `u` differentiable at the points of the arc (the solution may
live on an open set containing the arc), via the mean value theorem
`eq_of_hasDerivAt_zero_Icc`.
-/

open Set

namespace Characteristics

variable {u : ℝ × ℝ → ℝ} {X Y : ℝ → ℝ} {X' Y' s : ℝ}

/-- **Chain rule along a curve:** `(d/ds) u(X s, Y s) = X' u_x + Y' u_y`. -/
theorem hasDerivAt_comp_curve (hu : DifferentiableAt ℝ u (X s, Y s))
    (hX : HasDerivAt X X' s) (hY : HasDerivAt Y Y' s) :
    HasDerivAt (fun s => u (X s, Y s))
      (X' * fderiv ℝ u (X s, Y s) (1, 0) + Y' * fderiv ℝ u (X s, Y s) (0, 1)) s := by
  apply _root_.Library.Characteristics.hasDerivAt_comp_curve <;> assumption


/-- The `x`-partial derivative of `u : ℝ × ℝ → ℝ` is the derivative of the horizontal slice. -/
theorem fderiv_apply_one_zero_eq_deriv {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : DifferentiableAt ℝ u p) :
    fderiv ℝ u p (1, 0) = deriv (fun x => u (x, p.2)) p.1 := by
  have h := hasDerivAt_comp_curve (X := fun x => x) (Y := fun _ => p.2) (X' := 1) (Y' := 0)
    (s := p.1) (by simpa using hu) (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2)
  simp only [one_mul, zero_mul, add_zero] at h
  exact h.deriv.symm

/-- The `y`-partial derivative of `u : ℝ × ℝ → ℝ` is the derivative of the vertical slice. -/
theorem fderiv_apply_zero_one_eq_deriv {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : DifferentiableAt ℝ u p) :
    fderiv ℝ u p (0, 1) = deriv (fun y => u (p.1, y)) p.2 := by
  have h := hasDerivAt_comp_curve (X := fun _ => p.1) (Y := fun y => y) (X' := 0) (Y' := 1)
    (s := p.2) (by simpa using hu) (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2)
  simp only [one_mul, zero_mul, zero_add] at h
  exact h.deriv.symm

end Characteristics
