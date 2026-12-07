import Mathlib.Tactic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Wave.WaveGeneralSolution1D

/-!
# Conservation of the Total Energy for the 1D Wave Equation

This file formalizes conservation of the total (kinetic + potential) energy for
$C^2$ solutions of the 1D wave equation $u_{tt} = \frac{T}{\rho} u_{xx}$ on the
whole line, following Rustom Choksi's Partial Differential Equations book
(Chapter 3.5).

We also expose the energy method in a reusable form: for the zeroth-order
perturbation $u_{tt} = c^2 u_{xx} - k u$ ($k \ge 0$) we define the modified
energy $E_k$, prove its conservation, and derive uniqueness of the initial
value problem. The case $k = 0$ recovers the classical statements; $k = 2$ is
the form needed for the energy-method uniqueness in problem 8.

Solutions are assumed to have *cone support*: $u(x,t) = 0$ whenever
$|x| \ge R + c|t|$. For compactly supported initial data this is automatic by
D'Alembert's formula, and taking it as a hypothesis keeps this file independent
of the solution formula.

## Main declarations

* `Wave.kineticEnergy`, `Wave.potentialEnergy`, `Wave.totalEnergy` — the
  energies $KE(t)$, $PE(t)$, $E(t)$ of the string at time $t$.
* `Wave.totalEnergy_eq_const` — conservation of the total energy.
* `Wave.modifiedEnergy`, `Wave.modifiedEnergy_eq_const` — the energy
  $E_k(t) = \frac12 \int u_t^2 + c^2 u_x^2 + k u^2 \,dx$ and its conservation.
* `Wave.eq_zero_of_initialData_zero`, `Wave.uniqueness_energy_method` — the
  energy method: vanishing data force the zero solution; uniqueness for the
  IVP of $u_{tt} = c^2 u_{xx} - k u + f$.

## Conventions

A solution is a function `u : ℝ → ℝ → ℝ` with `u x t` the displacement at
position `x` and time `t`. Partial derivatives are spelled with `deriv`:
`deriv (fun τ => u x τ) t` is $u_t$ and `deriv (fun ξ => u ξ t) x` is $u_x$.

## Reference

Chapter 3.5, ["Partial Differential Equations, A First Course"](https://bookstore.ams.org/amstext-54/)
by Professor [Rustom Choksi](https://scholar.google.com/citations?user=Fk1zaTgAAAAJ&hl=en).
-/

open MeasureTheory

namespace Wave

/-- The time derivative $u_t(x,t)$ of a solution `u : ℝ → ℝ → ℝ`. -/
noncomputable def dt (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun τ => u x τ) t

/-- The space derivative $u_x(x,t)$ of a solution `u : ℝ → ℝ → ℝ`. -/
noncomputable def dx (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun ξ => u ξ t) x

/-- The second time derivative $u_{tt}(x,t)$. -/
noncomputable def dtt (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun τ => dt u x τ) t

/-- The second space derivative $u_{xx}(x,t)$. -/
noncomputable def dxx (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun ξ => dx u ξ t) x

/-- `u` solves the 1D wave equation $u_{tt} = c^2 u_{xx} - k u + f$ classically:
`u` is $C^2$ as a function of $(x, t)$ and the equation holds pointwise.
`k = 0`, `f = 0` is the homogeneous wave equation. -/
structure IsWaveSolution (c k : ℝ) (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- `(fun p : ℝ × ℝ => u p.1 p.2)` is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2)
  /-- For every `x t`, `dtt u x t` equals `c ^ 2 * dxx u x t - k * u x t + f x t`. -/
  eqn : ∀ x t, dtt u x t = c ^ 2 * dxx u x t - k * u x t + f x t

/-! ### Scaffold for the conservation proofs

Private stubs decomposing `modifiedEnergy_eq_const` (and via it
`totalEnergy_eq_const`) following the blueprint chapter proof: cone support
kills the derivatives outside the cone, differentiation under the integral
sign gives $E_k'(t)$, the PDE turns the integrand into the flux derivative
$c^2 (u_t u_x)_x$, and the flux integrates to zero by compact support. -/

end Wave
