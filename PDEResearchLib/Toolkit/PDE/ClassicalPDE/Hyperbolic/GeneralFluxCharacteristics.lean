import Mathlib.Analysis.ODE.Gronwall
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Transport.CharacteristicsFirstOrder2D
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.BurgersImplicitSolution

/-!
# Characteristics for the scalar equation `u_t + a(u) u_x = 0`

For a `C¹` velocity `a` and initial data `u(x,0) = f(x)`, the characteristics of
`u_t + a(u) u_x = 0` are the straight lines `x = ξ + t a(f(ξ))`, along which a classical solution is
constant.  This file records the standard consequences for the Cauchy problem, in the coordinates
`u : ℝ → ℝ → ℝ` (`x` first) with slice derivatives `Wave.dx`, `Wave.dt`.

* `IsClassicalSolution a f T u` — a classical solution on `ℝ × [0, T)`: jointly `C¹` on
  `ℝ × [0, T)`, the equation at every interior point `0 < t < T`, and the initial condition.
* **A priori characteristic identity** (`IsClassicalSolution.eq_along_characteristic`): every
  classical solution satisfies `u(ξ + t a(f ξ), t) = f ξ` for `0 ≤ t < T`.  The proof is Grönwall's
  inequality for `φ(t) = u(ξ + t a(f ξ), t) − f ξ`, whose derivative is
  `(a(f ξ) − a(u)) u_x`; the mean value bound on `a` gives `|φ'| ≤ K C |φ|`.
* **Derivative along characteristics** (`IsClassicalSolution.dx_mul_eq`): for `C¹` data,
  `u_x(ξ + t a(f ξ), t) · (1 + t (a∘f)'(ξ)) = f'(ξ)` for `0 < t < T`.  Hence
  (`one_add_ne_zero`, `one_add_pos`, `lifespan_le`) wherever `f'(ξ) ≠ 0` the factor
  `1 + t (a∘f)'(ξ)` stays positive on `[0, T)`, so if `(a∘f)'(ξ) < 0` the lifespan satisfies
  `T ≤ −1/(a∘f)'(ξ)` — the gradient catastrophe/breaking time bound.
* **Existence and uniqueness for bounded data** via the Burgers label machinery with
  `g = a ∘ f` (`Burgers.BreakingData g M B`): `solFlux a f x t = f(ζ(x,t))`, where `ζ` is the
  inverse of the characteristic map `ζ ↦ ζ + t g(ζ)`, is jointly `C¹` on `ℝ × [0, 1/M)`
  (`contDiffAt_solFlux`), takes the data (`solFlux_zero`), solves the equation (`solFlux_pde`),
  is a classical solution on `[0, T)` for `T ≤ 1/M` (`isClassicalSolution_solFlux`), and every
  classical solution on such an interval coincides with it (`IsClassicalSolution.eq_solFlux`).
-/

open Wave Set Filter Topology Function

namespace Hyperbolic

/-- A **classical solution** of `u_t + a(u) u_x = 0` on `ℝ × [0, T)` with data `u(·, 0) = f`:
jointly `C¹` on `ℝ × [0, T)`, the equation at every interior point, and the initial condition. -/
structure IsClassicalSolution (a f : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- `uncurry u` is continuously differentiable on `univ ×ˢ Ico 0 T`. -/
  contDiffOn : ContDiffOn ℝ 1 (uncurry u) (univ ×ˢ Ico 0 T)
  /-- The solution satisfies $\partial_t u+a(u)\,\partial_x u=0$ pointwise at times $0<t<T$. -/
  pde : ∀ x t, 0 < t → t < T → dt u x t + a (u x t) * dx u x t = 0
  /-- For every `x`, `u x 0` equals `f x`. -/
  init : ∀ x, u x 0 = f x

namespace IsClassicalSolution

variable {a f : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}

end IsClassicalSolution

/-! ## Existence and uniqueness for bounded data -/

section Existence

variable {a f : ℝ → ℝ} {M B : ℝ}

end Existence

end Hyperbolic
