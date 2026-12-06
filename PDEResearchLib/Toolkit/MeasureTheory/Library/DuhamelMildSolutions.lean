import Mathlib
import PDEResearchLib.Toolkit.ODE.Library.ODEMethods
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.IntegralOperatorsL2

/-! ## L557: Abstract Duhamel equations `u(t) = w(t) + ∫₀ᵗ S(t − r) N(r, u(r)) dr` with bounded propagators: the forcing term, Picard estimates, existence and uniqueness of mild solutions -/

/-!
# Mild solutions of abstract Duhamel equations

Let `X` be a real normed space, `S : ℝ → X →L[ℝ] X` a family of bounded operators with
`(s, x) ↦ S(s) x` jointly continuous and `‖S(s)‖ ≤ C` on `[0, T]` (e.g. a contraction semigroup
extended by `S(s) = I` for `s ≤ 0`, such as `Library.Heat.heatSemigroupLp 2 α`), and
`N : ℝ → X → X` jointly continuous and uniformly `M`-Lipschitz in its second variable. The
**Duhamel (Picard) map** is

  `(𝓕u)(t) = w(t) + ∫₀ᵗ S(t − r) N(r, u(r)) dr`   (`duhamelMap S N w u t`, Bochner integral).

* `continuousOn_duhamelForcing` — `t ↦ ∫₀ᵗ S(t − s) f(s) ds` is continuous on `[0, T]` for every
  `f ∈ L¹(0, T; X)`;
* `continuousOn_duhamelMap` — `𝓕` maps `C([0, T]; X)` into itself;
* `norm_duhamelMap_sub_le` — `‖𝓕u(t) − 𝓕v(t)‖ ≤ ∫₀ᵗ C M ‖u(r) − v(r)‖ dr`;
* `norm_duhamelMap_sub_le_weighted` — the weighted-norm contraction estimate
  `e^{−λt}‖𝓕u(t) − 𝓕v(t)‖ ≤ C M (1 − e^{−λt})/λ · K` when `‖u(r) − v(r)‖ ≤ K e^{λr}`;
* `exists_continuous_eq_duhamelMap` — existence of a continuous fixed point on `[0, T]` (Banach);
* `eqOn_of_eq_duhamelMap` — uniqueness of continuous fixed points on `[0, T]` (Grönwall);
* `Volterra.lintegral_mul_sq_le`, `Volterra.lintegral_sq_volterra_le` — weighted Cauchy–Schwarz
  and Young's inequality `L¹ ∗ L² ⊂ L²` for Volterra integrals on `(0, T)` (in `ℝ≥0∞`).

Encoding decisions. Curves are plain functions `ℝ → X` with `ContinuousOn … (Icc 0 T)` (not
`C(Icc 0 T, X)`), so callers holding a solution formula on `[0, T]` apply the results without
building subtypes; only the values on `[0, t]` enter `duhamelMap … u t`. The nonlinearity is
time dependent (`N r a`), so the autonomous case is `fun _ => N` and a forced linear equation
`f(r) − c(r) a` is handled by moving the (merely integrable) forcing into `w` via
`continuousOn_duhamelForcing`; a bounded potential `c(t, x)` on `L²` is
`L2Mul.mulPotential` (L564 below). The time-integral form `∫₀ᵗ S(t − r) N(r, u(r)) dr` is the
variable `r = t − s` of the textbook form `∫₀ᵗ S(s) N(t − s, u(t − s)) ds`
(`intervalIntegral.integral_comp_sub_left`).

Adapted from the reference snapshot `PDE/Methods/Semigroup/DuhamelMildSolution.lean`,
`PDE/Methods/Semigroup/DuhamelMildSolutionTimeDependent.lean` (there with `‖S(s)‖ ≤ 1`
for all `s`) and `PDE/Background/MeasureTheory/VolterraKernelL2Bound.lean`.
-/

namespace Library

namespace Duhamel

open MeasureTheory Set Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

end Duhamel

namespace Volterra

open MeasureTheory Set
open scoped ENNReal

end Volterra

end Library

/-! ## L564: Bounded time-dependent potentials `c(t, x)` as multiplication operators on `L²(μ)`: the operator `v ↦ c(t,·) v`, its bound and joint continuity, clamped `C²` potentials -/

/-!
# Time-dependent bounded multipliers (bounded potentials) on `L²(μ)`

For the heat equation with a bounded potential `∂ₜu − Δu + c(t,x) u = f` the zeroth-order term
enters the Duhamel formulation through `v ↦ c(t,·) v` on `L²`. Built on the Library's
multiplication operator `L2Mul.mulCLM` (L30, `Library/FunctionalAnalysis/IntegralOperatorsL2.lean`):

* `L2Mul.IsBoundedPotential μ c M L` — `c(t,·)` is a.e.-strongly measurable, `|c| ≤ M` a.e.
  (`M ≥ 0`) and `c` is `L`-Lipschitz in time a.e. in `x`;
* `L2Mul.mulPotential hc t = L2Mul.mulCLM …` — the operator `v ↦ c(t,·) v` (its action is
  `L2Mul.coeFn_mulCLM`, its norm bound `L2Mul.norm_mulCLM_le`, both by `rfl`-unfolding);
* `L2Mul.norm_mulPotential_apply_le` — `‖c(t,·) v‖ ≤ M ‖v‖`;
* `L2Mul.continuous_mulPotential_uncurry` — joint continuity of `(t, v) ↦ c(t,·) v`;
* `L2Mul.isBoundedPotential_clamp` — a potential `C²` on `[0, ∞) × V` with
  `|c| + ‖Dc‖ + ‖D²c‖ ≤ K`, extended to `t < 0` by `c(max t 0, x)`, is a bounded potential with
  `M = L = K`.

Encoding decisions. The class is a `Prop` structure whose fields are exactly what
`L2Mul.mulCLM` consumes (a.e. measurability and an a.e. bound for each `t`) plus the a.e.
time-Lipschitz bound giving joint continuity, on any measure space; the operator is the Library
multiplier, not a new construction. The clamp is written inline as `fun t x => c (max t 0) x`
(no extra definition): only the values on `[0, ∞)` matter.

Reference: `Heat.BoundedPotential.IsBoundedPotential`, `mulPotential`,
`norm_mulPotential_apply_le`, `continuous_mulPotential_uncurry`
(`PDE/Basics/Heat/HeatBoundedPotentialMildL2.lean`, there on `ℝⁿ` with pointwise bounds) and
`isBoundedPotential_clamp` (`PDE/Basics/Heat/HeatBoundedPotentialBridge.lean`).
-/

namespace Library


end Library
