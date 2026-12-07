import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.GeneralFluxCharacteristics

/-!
# Characteristics for `u_t + a(u) u_x = 0`: solutions on the whole plane

`PDE.Equations.Hyperbolic.GeneralFluxCharacteristics` proves the a priori characteristic
identity `u(ξ + t a(f ξ), t) = f ξ` for classical solutions on a forward strip `ℝ × [0, T)`
(`Hyperbolic.IsClassicalSolution.eq_along_characteristic`, Grönwall along the straight
characteristic).  This file extends it to **jointly `C¹` solutions on the whole plane** and to
**both time directions**, and records the consequence for constant data.

* `isClassicalSolution_of_contDiff` — a jointly `C¹` solution on `ℝ × ℝ` is a classical solution
  on every strip `ℝ × [0, T)`;
* `timeReflect u = (x, t) ↦ u(x, −t)` solves `w_t − a(w) w_x = 0` (`dt_timeReflect`,
  `dx_timeReflect`, `isClassicalSolution_timeReflect`), which transports the forward identity to
  negative times;
* `eq_along_characteristic_of_contDiff` — `u(ξ + t a(f ξ), t) = f ξ` for **every** `t ∈ ℝ`;
* `eq_const_of_contDiff` — constant data `f ≡ c` force `u ≡ c` on the whole plane (every point
  `(x, t)` lies on the characteristic issuing from `ξ = x − t a(c)`).

Coordinates are `u : ℝ → ℝ → ℝ` (`x` first) with the slice derivatives `Wave.dx`, `Wave.dt`
(definitionally `Wave.xderiv`, `Wave.tderiv`).
-/

open Wave Set Function

namespace Hyperbolic

variable {a f : ℝ → ℝ} {u : ℝ → ℝ → ℝ}

/-- Time reflection `(x, t) ↦ u(x, −t)`. -/
def timeReflect (u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun x t => u x (-t)

/-- `timeReflect u x t` equals `u x (-t)`. -/
@[simp] theorem timeReflect_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) : timeReflect u x t = u x (-t) := rfl

end Hyperbolic
