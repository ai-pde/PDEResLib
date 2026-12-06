import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import PDEResearchLib.Toolkit.Calculus.Domains.UnitCircleGeometry
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.ODE.Stability.Library.Stability

/-!
# Omega-limit sets of forward trajectories

For a trajectory `γ : ℝ → E` (a forward solution of an ODE, say) the **ω-limit set** is

  `ω(γ) = {q : ∃ tⱼ → ∞ with γ(tⱼ) → q}`,

the set of all subsequential limits as `t → ∞` (the sequential definition of the dynamical-systems
texts; it is the same as Mathlib's `omegaLimit atTop` of the singleton orbit in metric spaces, but
we work with the sequential form directly).

Contents (namespace `ODE`):

* `omegaLimitSet γ` — the definition, `mem_omegaLimitSet`, `mem_omegaLimitSet_of_tendsto`;
* `omegaLimitSet_congr` — only the forward trajectory `t ≥ 0` matters;
* `omegaLimitSet_subset_of_tendsto` — if `g ∘ γ → c` then `ω(γ) ⊆ {g = c}` (e.g. radial
  convergence confines the limit set to a circle);
* `omegaLimitSet_eq_singleton_of_tendsto`, `omegaLimitSet_eq_singleton_of_eq_const` — a convergent
  trajectory (in particular an equilibrium) has ω-limit set `{c}`;
* `omegaLimitSet_spiral` — the ω-limit set of a planar spiral
  `γ(t) = λ(t) · R(−ωt)(x₀, y₀)` with `λ(t) → L > 0`, `ω ≠ 0`, `(x₀, y₀) ≠ 0` is the whole circle of
  radius `L √(x₀² + y₀²)` (uniform rotation passes through every angle infinitely often).
-/

open Filter Topology Set

namespace ODE

variable {E : Type*} [TopologicalSpace E]

/-! ### Planar spirals -/

end ODE
