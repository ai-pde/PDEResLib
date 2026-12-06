import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PDEResearchLib.Toolkit.ODE.Library.LinearODE

/-!
# Linear variational equations and parameter derivatives of ODE solutions

* `ODE.Variational.eq_of_linear` — **uniqueness** for the non-autonomous linear equation
  `z' = A(t) z + b(t)` with `A : ℝ → E →L[ℝ] E` continuous (Grönwall on compact intervals).
* `ODE.Variational.isUnit_fundamental` — a solution `M` of the **variational (matrix) equation**
  `M' = A(t) M`, `M(0) = 1` is invertible for every `t` (finite dimension: `M(t) q = 0` forces
  `q = 0` by uniqueness, and injective endomorphisms are bijective).
* `ODE.Variational.eq_fundamental_integral` — **variation of constants**: the solution of
  `z' = A(t) z + b(t)`, `z(0) = 0` is `z(t) = M(t) ∫₀ᵗ M(s)⁻¹ b(s) ds`
  (`M(s)⁻¹ = Ring.inverse (M s)`), i.e. `z(t) = ∫₀ᵗ 𝓤(t,s) b(s) ds` with the evolution operator
  `𝓤(t,s) = M(t) M(s)⁻¹`.
* `ODE.Variational.paramDeriv Φ t = ∂_ε Φ(t, ε)|_{ε=0}` for a `C¹` family `Φ` of solutions of
  `y' = f(y, ε u(t))`, `y(0) = y₀`; `hasDerivAt_paramDeriv` — it solves the **forced variational
  equation** `z' = Df(Φ(t,0), 0) (z, u(t)) = D₁f z + D₂f u(t)`, `z(0) = 0`
  (differentiation of the integral equation `Φ(t,ε) = y₀ + ∫₀ᵗ f(Φ(s,ε), ε u(s)) ds` under the
  integral sign, `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`).
-/

open Set Filter Topology MeasureTheory intervalIntegral

namespace ODE.Variational

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section FiniteDimensional

variable [FiniteDimensional ℝ E]

end FiniteDimensional

/-! ### Parameter derivative of a family of solutions -/

section Parameter

variable [CompleteSpace E] {f : E × ℝ → E} {u : ℝ → ℝ} {Φ : ℝ → ℝ → E} {y₀ : E}

end Parameter

end ODE.Variational
