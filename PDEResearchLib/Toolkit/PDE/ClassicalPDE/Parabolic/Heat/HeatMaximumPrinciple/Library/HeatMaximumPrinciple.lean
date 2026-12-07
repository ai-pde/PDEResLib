import Mathlib
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.MaximumPrinciples.Library.ParabolicMaximumPrinciples
import PDEResearchLib.Toolkit.Calculus.Library.BoundaryGeometry
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.MaximumPrinciples.Library.MaximumPrinciples

/-!
# Maximum principles for the heat equation on bounded domains

Classical solutions on `Ω × (0, ∞)` for `Ω ⊆ ℝⁿ = Heat.E n` open, written with the Library's
`Heat.laplacian` (trace of the Hessian of the space slice `fun y => u y t`) and ambient
Mathlib derivatives in time: a function `u : E n → ℝ → ℝ` (space first, as in
`Library.Heat.heatConvolutionHKND`), continuous on `closure Ω ×ˢ Ici 0`, `C²` in `x` at the
points of `Ω` for `t > 0`.

End of file: `exists_isMaxOn_closure_diff_of_not_isMaxOn` (a continuous function on
`closure (Ω × (0,T])`, `Ω` bounded in a proper space, with no maximiser in `Ω × (0,T)` nor on the
top attains its maximum on `closure Ω_T \ Ω_T`), its rectangle form
`exists_isMaxOn_rectangle_parabolicBoundary_of_not_isMaxOn`, the weak maximum principle for
`u_t ≤ g(x,t) u_xx`, `g ≥ 0` (`le_of_le_on_parabolicBoundary1D_varCoeff`), and the supremum
identity on `[a,b] × [0,T)` (`sSup_image_eq_sSup_image_parabolicBoundary1DOpenTop`); then
`deriv_deriv_sub_of_contDiffAt` (second derivative of a difference of `C²` functions), the
sub/supersolution comparison with explicit time derivatives on a bounded cylinder
(`comparison_le_of_subsolution_supersolution_Ioo`), and the half-strip `[0,L] × [0,∞)` comparisons
`le_of_comparison_interior_strip_pos` (ordered sources), `le_of_heat_comparison_interior_strip`
and the minimum principle `nonneg_of_heat_nonneg_parabolic_data`.

Adapted from the reference snapshot `PDE/Basics/Heat/HeatComparisonZerothOrder.lean`.
-/

namespace Library

/-! ## L93: The heat equation on bounded domains: weak minimum principle -/

open Set Filter Topology Bornology Metric

namespace Heat

variable {n : ℕ}

end Heat

end Library

/-! ### Maximum principles with pointwise slice hypotheses: rectangles of the line, hook paths, bounded cylinders

Hypotheses are the regularity a classical solution supplies without any joint `C²` assumption.
A function of space and time is `u : X → ℝ → ℝ`, `u x t` (space first); joint continuity is
`ContinuousOn (fun p => u p.1 p.2) _`; on the line `u_xx` is `deriv (deriv (fun y => u y t)) x`,
in higher dimension the spatial Laplacian is Mathlib's `Δ (fun y => u y t) x`; time derivatives
are ambient `HasDerivAt`/`HasDerivWithinAt`/`DifferentiableAt` with `deriv (u x) t`. No
subsolution predicate is introduced, and parabolic boundaries are written out as unions of
products.
-/

namespace Library

open Set Filter Topology Bornology
open scoped Laplacian

namespace Heat

end Heat

end Library

namespace Library

section
open Set Filter Topology Bornology
open scoped Laplacian

namespace Heat

end Heat

end

end Library

/-!
### Weak maximum and minimum principles on a rectangle with interior regularity; classical
solutions of `u_t = u_xx` on the half-strip with prescribed parabolic data

Rectangle lemmas (any `a < b`, `T > 0`, diffusion coefficient `g(x) > 0`), with regularity and
the differential inequality only in the **open** rectangle `(a,b) × (0,T)` (no time derivative at
`t = T`, unlike `Library.Heat.le_of_le_on_parabolicBoundary1D_closedTop`):

* `Heat.exists_isMaxOn_parabolicBoundary1D` / `Heat.exists_isMinOn_parabolicBoundary1D` — the
  maximum (minimum) of a sub- (super-) solution over `[a,b] × [0,T]` is attained on the parabolic
  boundary `([a,b] × {0}) ∪ ({a,b} × [0,T])`.

The class `Heat.IsHeatDirichletDataClassical1D L f g h u` of classical solutions of `u_t = u_xx`
on `(0,L) × (0,∞)` with `u(·,0) = f`, `u(0,·) = g`, `u(L,·) = h`, and for it:

* `sub` — differences of solutions solve the problem with the differences of the data;
* `le_of_data_le`, `ge_of_data_ge` — weak maximum / minimum principles (bound form) on
  `[0,L] × [0,T]`;
* `sSup_image_eq_max_data`, `sInf_image_eq_min_data` — the explicit formulas
  `max_{Q_T} u = max {max f, max g, max h}`, `min_{Q_T} u = min {min f, min g, min h}`.

Encoding: `u : ℝ → ℝ → ℝ`, `u x t` (space first, as in L93/L80); the parabolic boundary is the
explicit union `(Icc a b ×ˢ {0}) ∪ ({a, b} ×ˢ Icc 0 T)` (the set of
`Library.Heat.exists_isMaxOn_closure_diff_heat1D`), not a named set.
Reference: `PDE/Basics/Heat/HeatDirichletDataClassical1D.lean`,
`PDE/Basics/Heat/HeatMaximumPrincipleInterior1D.lean`.
-/

namespace Library

section
open Set Filter Topology

namespace Heat

variable {a b T : ℝ} {u : ℝ → ℝ → ℝ} {g : ℝ → ℝ}


/-- **Classical solution of `u_t = u_xx` on `(0,L) × (0,∞)` with parabolic data** `(f, g, h)`:
`u` is continuous on the closed half-strip `[0,L] × [0,∞)`, the slices `u(·,t)` are `C²` at every
`x ∈ (0,L)` for `t > 0`, `u_t = u_xx` there (a genuine two-sided time derivative), and
`u(x,0) = f(x)` on `[0,L]`, `u(0,t) = g(t)`, `u(L,t) = h(t)` for `t ≥ 0`. Every
`u ∈ C(Ω̄) ∩ C^{2,1}(Ω)`, `Ω = (0,L) × (0,∞)`, solving the problem belongs to the class.

Encoding: a `Prop` structure because every statement about the problem consumes all six fields
together and callers hold them together; the data `f, g, h` are plain functions (their continuity
is a consequence: traces of `cont`). It differs from `Library.Heat.IsDirichletHeatIcc` (zero lateral
data, finite horizon, no continuity at `t = 0`, continuous `u_xx`) and from
`Library.Heat.IsHeatSolution1DOn` (whole line).
Reference: `Heat.IsHeatDirichletDataClassical1D`
(`PDE/Basics/Heat/HeatDirichletDataClassical1D.lean`, lines 214–220). -/
structure IsHeatDirichletDataClassical1D (L : ℝ) (f g h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- `(fun p : ℝ × ℝ => u p.1 p.2)` is continuous on `Icc 0 L ×ˢ Ici 0`. -/
  cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc 0 L ×ˢ Ici 0)
  /-- For every `x ∈ Ioo 0 L`, for every `t : ℝ`, if `t` is positive, then the map `fun y => u y
  t` is twice continuously differentiable at `x`. -/
  space : ∀ x ∈ Ioo 0 L, ∀ t : ℝ, 0 < t → ContDiffAt ℝ 2 (fun y => u y t) x
  /-- For every `x ∈ Ioo 0 L`, for every `t : ℝ`, if `t` is positive, then the derivative of `u x`
  at `t` is `deriv (deriv (fun y => u y t)) x`. -/
  time : ∀ x ∈ Ioo 0 L, ∀ t : ℝ, 0 < t → HasDerivAt (u x) (deriv (deriv (fun y => u y t)) x) t
  /-- For every `x ∈ Icc 0 L`, `u x 0` equals `f x`. -/
  init : ∀ x ∈ Icc 0 L, u x 0 = f x
  /-- For every `t : ℝ`, if `t` is nonnegative, then `u 0 t` equals `g t`. -/
  left : ∀ t : ℝ, 0 ≤ t → u 0 t = g t
  /-- For every `t : ℝ`, if `t` is nonnegative, then `u L t` equals `h t`. -/
  right : ∀ t : ℝ, 0 ≤ t → u L t = h t

namespace IsHeatDirichletDataClassical1D

variable {L : ℝ} {f h : ℝ → ℝ}

end IsHeatDirichletDataClassical1D

end Heat

end

end Library

namespace Library

section
open Set Filter Topology Bornology

namespace Heat

end Heat

end

end Library

namespace Library

open Set Filter Topology Bornology
open scoped Laplacian

namespace Heat

/-! ### Comparison for semilinear heat equations with a nondecreasing reaction -/

end Heat

end Library

namespace Library

open Set Filter Topology Bornology Metric
open scoped Laplacian ContDiff

namespace Heat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Heat

end Library

/-! ### Interior-regularity comparisons: equation on the open cylinder, the 1D half-strip -/

namespace Library

open Set Filter Topology Bornology
open scoped Laplacian

namespace Heat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Heat

end Library

/-! ### Uniqueness for the Dirichlet problem with prescribed parabolic data -/

namespace Library

open Set Filter Topology MeasureTheory intervalIntegral

namespace Heat

end Heat

end Library

/-!
Classical heat solutions on `Ω × (0, ∞)`: `u : E → ℝ → ℝ` (space first) continuous on
`Ω̄ × [0, ∞)`, `C²` in `x` and `∂ₜu = Δu` (Mathlib's `Δ` of the space slice, two-sided `HasDerivAt`
in time) at the points of `Ω × (0, ∞)`. Weak minimum principle and uniqueness for the Dirichlet
problem on bounded open `Ω` in any finite-dimensional real inner product space; the strong
minimum principle up to the boundary and the strict positivity statement on `ℝⁿ`.
Encoding: continuity on `closure Ω ×ˢ Ici 0` (equivalent to the reference's continuity on every
`closure Ω ×ˢ Icc 0 T`, `T > 0`), as `Library.Heat.nonneg_of_heat_supersolution`.
Adapted from `PDE/Equations/Parabolic/MaximumPrinciples/StrongParabolicMinimumPrinciple.lean`.
-/

namespace Library

open Set Filter Topology Bornology Metric
open scoped Laplacian

namespace Heat

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end General

section Euclidean

variable {n : ℕ}

end Euclidean

end Heat

end Library

namespace Library

section
open Set Filter Topology

namespace Heat

/-- **A parabolic path** in `D ⊆ ℝ × ℝ` (coordinates `(x, t)`) from `p` to `q`: `γ` is
continuous on `[0, 1]`, starts at `p`, ends at `q`, stays in `D`, and its time coordinate is
nondecreasing — the paths along which the strong parabolic maximum principle carries a maximum
from `q` back to `p`.
Encoding: parametrised on `Icc 0 1` (values of `γ` off `[0,1]` are irrelevant), so piecewise
formulas such as `hookPath` need no `Path`/`unitInterval` coercions.
Reference: `Heat.ParabolicPath1D.IsParabolicPath`
(`PDE/Basics/Heat/HeatStrongMaximumPrincipleParabolicPath1D.lean`, lines 38–48). -/
structure IsParabolicPath (D : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) (p q : ℝ × ℝ) : Prop where
  /-- `γ` is continuous on `[0, 1]`. -/
  continuousOn : ContinuousOn γ (Icc 0 1)
  /-- `γ` starts at `p`. -/
  source : γ 0 = p
  /-- `γ` ends at `q`. -/
  target : γ 1 = q
  /-- `γ` stays in `D`. -/
  mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ D
  /-- The time coordinate is nondecreasing along `γ`. -/
  monotone : MonotoneOn (fun s => (γ s).2) (Icc 0 1)

end Heat

end

end Library

namespace Library

open Set
open scoped RealInnerProductSpace

namespace Heat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Heat

end Library

namespace Library

open Set Filter Topology

namespace Heat

end Heat

end Library
