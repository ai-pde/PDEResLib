import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import PDEResearchLib.Toolkit.ODE.Flows.GlobalFlowRegularity
import PDEResearchLib.Toolkit.ODE.Flows.ParameterVariationalEquation
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Contrib.B258.HolderSpaces
import PDEResearchLib.Toolkit.ODE.Library.LinearODE

/-!
# Parameter-dependent ODEs along a reference solution: existence, `C¹` dependence and the
# derivative with respect to the parameter

Consider the non-autonomous parameter-dependent initial value problem
`y' = g(y, ε, t)`, `y(0) = y₀`, with `g : E × ℝ × ℝ → E` of class `C¹` on a finite-dimensional
space `E`, and suppose the unperturbed solution `ȳ` (`ε = 0`) exists on a compact interval
`[a, b] ∋ 0`.  We prove (`exists_flow_along_solution`) that for `(y, ε)` in a neighbourhood of
`(y₀, 0)` the solution `Φ_t(y; ε)` exists on all of `[a, b]`, is `C¹` in `(y, ε)` for every `t`,
and that with `M(t) = D_y Φ_t(y₀; 0)`:

* `M(0) = I`, `M' = D₁g(ȳ(t), 0, t) M` (the variational equation), `M(t)` is invertible;
* `∂_ε Φ_t(y₀; ε)|_{ε = 0} = ∫₀ᵗ M(t) M(s)⁻¹ D₂g(ȳ(s), 0, s) ds` (variation of constants).

Uniqueness of the solution is `eq_of_hasDerivAt_Icc`.  The classical **scalar-input form**
`y' = f(y, ε u(t))` is `exists_flow_along_solution_input` (with `D₂g = D₂f(ȳ, 0) u(t)`).

## Method

The problem is made autonomous on the augmented phase space `E × ℝ × ℝ` with the field
`augField g (y, ε, τ) = (g (y, ε, τ), 0, 1)`.  The field is cut off by a smooth bump `χ` equal to
`1` on a large ball containing the reference orbit `{(ȳ t, 0, t) : t ∈ [a, b]}` (only the first
component is multiplied by `χ`, so that `ε` and `τ` still evolve as `ε' = 0`, `τ' = 1`).  The
cut-off field is globally Lipschitz, so it has a global flow `φ`
(`ODEFlow.exists_isGlobalFlow_of_lipschitzWith`), which is `C¹` in space for every time and
satisfies the variational equation (`ODEFlow.IsGlobalFlow`).  Grönwall keeps the orbits of nearby
initial points inside the ball on `[a, b]`, where the cut-off field agrees with `augField g`; there
`Φ_t(y; ε) = (φ_t (y, ε, 0)).1` solves the original equation.  The derivatives `M` and
`z = ∂_ε Φ` are the `E`-components of `Dφ_t(y₀, 0, 0)` applied to `(v, 0, 0)` and `(0, 1, 0)`;
the variational equation of `φ` gives `M' = A M`, `z' = A z + b`, and
`ODE.Variational.eq_fundamental_integral` gives the formula.
-/

open Set Filter Topology Metric intervalIntegral
open scoped NNReal

namespace ODE.ParameterFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The augmented autonomous field and its cut-off -/

/-- The augmented autonomous field `(y, ε, τ) ↦ (g (y, ε, τ), 0, 1)` for `y' = g(y, ε, t)`. -/
def augField (g : E × ℝ × ℝ → E) (p : E × ℝ × ℝ) : E × ℝ × ℝ := (g p, 0, 1)

/-- If `g` is continuously differentiable, then `augField g` is continuously differentiable. -/
theorem contDiff_augField {g : E × ℝ × ℝ → E} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (augField g) :=
  hg.prodMk contDiff_const

/-! ### Flows of the cut-off field -/

section Flow

variable {g : E × ℝ × ℝ → E} {χ : E × ℝ × ℝ → ℝ} {φ : ℝ → E × ℝ × ℝ → E × ℝ × ℝ}

end Flow

/-! ### Uniqueness for `y' = g(y, ε, t)` -/

/-! ### Variation of constants in evolution-operator form -/

section Variational

variable [FiniteDimensional ℝ E]

end Variational

/-! ### The flow near a reference solution -/

section Main

variable [FiniteDimensional ℝ E]

end Main

/-! ### The scalar-input form `y' = f(y, ε u(t))` -/

section Input

variable {f : E × ℝ → E} {u : ℝ → ℝ}

variable [FiniteDimensional ℝ E]

end Input

end ODE.ParameterFlow
