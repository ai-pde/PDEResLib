import Mathlib
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.MaximumPrinciples.Library.MaximumPrinciples
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.MaximumPrinciples.Library.NondivergenceOperators

/-! ## L189: Maximum principles for second-order parabolic operators in non-divergence form -/

/-!
# Maximum principles for second-order parabolic operators in non-divergence form

For a bounded open `U ⊆ ℝⁿ = EuclideanSpace ℝ (Fin n)`, `T > 0` and the operator

  `u_t + Lu`,  `Lu = −Σᵢⱼ aᵢⱼ(t,x) ∂ᵢ∂ⱼu + Σᵢ bᵢ(t,x) ∂ᵢu + c(t,x) u`,

where `L = Elliptic.ellipticOp (A t) (b t) (c t)` (L39) acts on the space slice `fun y => u y t`:

* `Parabolic.exists_isMaxOn_parabolicBoundary`: a function continuous on `Ū × [0,T]` attains its
  maximum over the parabolic boundary `Γ_T = (Ū × {0}) ∪ (∂U × [0,T])`;
* `Parabolic.le_of_le_on_parabolicBoundary`, `Parabolic.ge_of_ge_on_parabolicBoundary`,
  `Parabolic.abs_le_of_solution`: the weak maximum principle with `c ≥ 0` in the forms
  `max u ≤ max_Γ u⁺`, `min u ≥ −max_Γ u⁻`, `max |u| ≤ max_Γ |u|`;
* `Parabolic.pos_of_pos_supersolution`: forward propagation of positivity for nonnegative
  supersolutions `w_t + L₀w ≥ 0` (Gaussian barrier comparison);
* `Parabolic.strong_max_principle`: the strong maximum principle for `u_t + L₀u ≤ 0` without
  zeroth-order term — an interior maximum at `(x₀, t₀)` propagates to `U × (0, t₀]`.
* `Parabolic.closure_prod_Ioc`, `Parabolic.closure_prod_Ioo`, `Parabolic.closure_Ioo_prod_Ioc`,
  `Parabolic.closure_prod_Ioc_diff`, `Parabolic.closure_prod_union_frontier_eq`,
  `Parabolic.frontier_prod_union_prod_eq`, `Parabolic.union_frontier_prod_subset`: set identities
  for the cylinders `Ω × (a,b]`, `Ω × (a,b)` over any topological space and the parabolic
  boundary, including Evans' `closure Ω_T \ Ω_T = (Ω̄ × {0}) ∪ (∂Ω × [0,T])` for open `Ω`.

Encoding (chosen to match the Library's heat-equation statements, L93, and the elliptic L40):
* functions of space and time are `u : ℝⁿ → ℝ → ℝ`, `u x t` (space first); joint continuity is
  `ContinuousOn (fun p => u p.1 p.2) _`; coefficients are time-first, `A t x`, so that the
  spatial operator at time `t` is literally `ellipticOp (A t) (b t) (c t)`;
* Evans' class `C²₁(U × (0,T])` is: `C²` in `x` at each point (`ContDiffAt ℝ 2 (fun y => u y t) x`)
  and a time derivative `ut x t` taken within `Iic T` (`HasDerivWithinAt (u x) (ut x t) (Iic T) t`,
  one-sided at the top `t = T`, two-sided below it); callers with `HasDerivAt` pass
  `ut := fun x t => deriv (u x) t` and `.hasDerivWithinAt`;
* the parabolic boundary is written out, `(closure U ×ˢ {(0:ℝ)}) ∪ (frontier U ×ˢ Icc 0 T)`;
  no set-valued definition is introduced (`Library.Heat.parabolicBoundary`, L137, is defined as
  `closure Ω_T \ Ω_T` on `Heat.E n` and coincides with it for open `U` and `T > 0`). For `T ≥ 0`
  it is the same set as the L93 spelling `(U ×ˢ {0}) ∪ (frontier U ×ˢ Icc 0 T)`
  (`closure_eq_self_union_frontier`).
* positivity of the principal part is `(A t x).PosSemidef` for the weak principles (symmetric
  uniformly elliptic matrices are positive semidefinite, `Matrix.posSemidef_iff_dotProduct_mulVec`)
  and `IsUniformlyElliptic (A t) U θ` with one `θ` for all `t` for the strong principle.

Reference: `PDE/Equations/Parabolic/MaximumPrinciples/GeneralParabolicMaximumPrinciple.lean` and
`WeakMaximumPrincipleOpenCylinder.lean`.
-/

namespace Library

section
open Set Filter Topology Bornology
open scoped ContDiff

namespace Parabolic

variable {n : ℕ}

end Parabolic

end

end Library

namespace Library

section
open Set Filter Topology Bornology
open scoped Laplacian

namespace Parabolic

variable {n : ℕ}

/-! ### Exponential decay for `uₜ − Δu + cu = 0` with `c ≥ γ` -/

end Parabolic

end

end Library

namespace Library

section
open Set

namespace Parabolic

variable {X : Type*} [TopologicalSpace X]

end Parabolic

end

end Library

/-!
### Corollaries of the L189 weak principles on the open cylinder: zeroth order and arbitrary drift

Both statements are instances of `Parabolic.le_of_le_on_parabolicBoundary` /
`Parabolic.ge_of_ge_on_parabolicBoundary` (L189) with `A = 1`, written in the operator spelling the
heat-equation callers hold: Mathlib's `Δ` of the space slice, `deriv (u x) t`, and the coordinate
drift `∑ i, b t x i * fderiv ℝ (fun y => u y t) x (EuclideanSpace.single i 1)` (the drift term
of `Elliptic.ellipticOp`, `partialDeriv i u x = fderiv ℝ u x (EuclideanSpace.single i 1)`).

Encoding (the measured rule for parabolic principles): the equation, the regularity and the sign
conditions are assumed only on the **open** cylinder `U × (0,T)` with two-sided `DifferentiableAt`
in time, so closed-top `C²₁(U × (0,T])` callers apply them directly; the parabolic boundary is the
L93 spelling `(U × {0}) ∪ (∂U × [0,T])` (the bottom on `Ū` follows by continuity). The coefficients
follow the reference nodes: `c x t` space-first, the drift `b t x i` time-first as in L189.
-/

namespace Library

section
open Set Filter Topology Bornology
open scoped Laplacian

namespace Parabolic

variable {n : ℕ}

end Parabolic

end

end Library

namespace Library


open Set Bornology InnerProductSpace
open scoped Laplacian RealInnerProductSpace

namespace Parabolic

/-! ### The weak maximum principle with an inner-product drift `⟪b, ∇u⟫` -/

variable {n : ℕ}

end Parabolic

end Library

namespace Library

section
open Set Bornology
open scoped Laplacian

namespace Parabolic

variable {n : ℕ}

end Parabolic

end

end Library

/-!
Zeroth-order coefficients bounded below (`c ≥ −λ`, absorbed by `e^{−λt}`) and the comparison
principle for semilinear heat equations `u_t − Δu = f(u)` with locally Lipschitz `f` on bounded
cylinders, with its instances against `0` and against the barrier `M e^{Kt}`.
-/

namespace Library

section
open Set Filter Topology Bornology
open scoped Laplacian NNReal

namespace Parabolic

variable {n : ℕ}

end Parabolic

end

end Library

namespace Library

open Set Filter Topology Bornology
open scoped Laplacian

namespace Parabolic

end Parabolic

end Library
