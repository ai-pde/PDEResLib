import Mathlib
import PDEResearchLib.Toolkit.ODE.Library.AutonomousAsymptotics
import PDEResearchLib.Toolkit.Calculus.Library.SmoothCutoff
import PDEResearchLib.Toolkit.Calculus.Library.Ellipsoids

/-!
# Forward solutions of autonomous equations: stability, ω-limit sets, types of equilibria

For an autonomous equation `x' = F(x)` on a real normed space `E`:

* `Library.ODE.IsForwardSolution F γ` — `γ' = F(γ)` on `[0, ∞)` (derivatives within `Ici 0`);
* `Library.ODE.IsStable F p` — Lyapunov stability of `p`, and
  `Library.ODE.isStable_of_lyapunov_ball` — Lyapunov's theorem with a Lyapunov function on a ball;
* `Library.ODE.omegaLimitSet γ` — the sequential ω-limit set of a trajectory, with the linear-escape
  criteria `omegaLimitSet_eq_empty_of_le_linear` / `omegaLimitSet_eq_empty_of_linear_le`;
* the types of an equilibrium in the full nonlinear system: `IsSink`, `IsSource` (sink of the
  time-reversed field), `IsCenter` (punctured neighbourhood filled by nonconstant periodic orbits
  surrounding `p`) and `IsSaddle` (stable and unstable invariant curves with independent tangents);
* `IsAsymptoticallyStable F p` (`IsStable ∧ IsSink`), Lyapunov monotonicity
  `IsForwardSolution.antitoneOn_comp`, invariance of the ω-limit set of a precompact orbit
  `IsForwardSolution.exists_mem_omegaLimitSet`, and convergence once `ω(γ) ⊆ {p}`
  (`tendsto_of_omegaLimitSet_subset`) — the ingredients of LaSalle's invariance principle.
* stable manifolds `stableManifold F a` (`mem_stableManifold_iff`) and ω-limit sets of points
  `omegaLimitPoint F x` (`mem_omegaLimitPoint`, constancy along forward orbits
  `IsForwardSolution.omegaLimitPoint_apply` and along solution segments
  `omegaLimitPoint_eq_of_segment`), time shifts `omegaLimitSet_comp_add`,
  `IsForwardSolution.comp_add`, gluing `exists_isForwardSolution_glue`;
* compact-interval uniqueness for `C¹` fields `eqOn_Icc_of_contDiff_right` / `_left` / `_of_mem`,
  `IsPeriodicOrbit.isClosed`, `IsPeriodicOrbit.mem_of_isForwardSolution`;
* `omegaLimitSet_spiral` — the ω-limit set of a rotating planar spiral is a whole circle.

Adapted from the reference snapshot `PDE/Methods/ODEMethods/` (`Stability`, `LyapunovStabilityBall`,
`OmegaLimitSet`, `OmegaLimitSetEscape`).
-/

open Set Filter Topology Metric

namespace Library

/-! ## L210: Forward solutions of autonomous equations: Lyapunov stability, ω-limit sets,
classification of equilibria -/

namespace ODE

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `γ` is a **forward solution** of the autonomous equation `x' = F(x)`: `γ' t = F (γ t)` for
every `t ≥ 0`, as a derivative within `[0, ∞)` (one-sided at `t = 0`).

Encoding: derivatives within `Ici 0` — the convention of the forward Picard–Lindelöf apparatus
`Library.ODE.IsLocallyLipschitzField` / `Library.ODE.eqOn_Ico_of_forward` (`t₀ = 0`), so forward
uniqueness applies verbatim; a global solution (`∀ t, HasDerivAt γ (F (γ t)) t`) enters by
`fun t _ => (h t).hasDerivWithinAt`. Nothing is assumed for `t < 0`.
Reference name: `ODE.IsSolutionOn` (`PDE/Methods/ODEMethods/Stability.lean` lines 24–25, there
with two-sided derivatives at `t ≥ 0`; the one-sided form allows strictly more trajectories). -/
def IsForwardSolution (F : E → E) (γ : ℝ → E) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt γ (F (γ t)) (Ici 0) t

end Normed

section Topological

variable {E : Type*} [TopologicalSpace E]

/-- [tbnode: ref:8838816d7f5be8e951d037cd] The (sequential) **ω-limit set** of a trajectory
`γ : ℝ → E`: the points `q` for which there are times `τ j → ∞` with `γ (τ j) → q`.
Encoding: the sequential definition of the dynamical-systems texts (equal to the cluster points
`MapClusterPt q atTop γ` in first-countable spaces); only the trajectory for large `t` matters.
Source: `PDE/Methods/ODEMethods/OmegaLimitSet.lean` lines 37–38. -/
def omegaLimitSet (γ : ℝ → E) : Set E :=
  {q | ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧ Tendsto (fun j => γ (τ j)) atTop (𝓝 q)}

end Topological

/-! ### Asymptotic stability, Lyapunov monotonicity, invariance of ω-limit sets -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end Normed

end ODE

end Library

section

open Set Filter Topology Metric

namespace Library

namespace ODE

section Topological

variable {X : Type*} [TopologicalSpace X]

end Topological


end ODE

end Library

end

section

open Set Filter Topology

namespace Library

namespace ODE

variable {E : Type*} [NormedAddCommGroup E]

end ODE

end Library

end

section

open Set Filter Topology

namespace Library

namespace ODE

end ODE

end Library

end

section

open Set Filter Topology

namespace Library

namespace ODE

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **ω-limit set of the point `x`** for `x' = F(x)`: the union of the ω-limit sets
`Library.ODE.omegaLimitSet γ` of the forward solutions `γ` with `γ 0 = x`.

Encoding: quantified over forward solutions (`Library.ODE.IsForwardSolution`), so it is empty
when no forward solution through `x` exists (finite-time blow-up), the usual convention; for a
locally Lipschitz field it is the ω-limit set of *the* trajectory through `x`
(`IsForwardSolution.omegaLimitPoint_apply`). This is the `ω(x)` of the planar-dynamics texts.
Reference: `ODE.omegaLimitPoint` (`PDE/Methods/ODEMethods/OmegaLimitPoint.lean` lines 72–74, there
with two-sided derivatives at `t ≥ 0`). -/
def omegaLimitPoint (F : E → E) (x : E) : Set E :=
  {q | ∃ γ : ℝ → E, IsForwardSolution F γ ∧ γ 0 = x ∧ q ∈ omegaLimitSet γ}

end Normed

end ODE

end Library

end

section

open Set Filter Topology Metric
open scoped NNReal

namespace Library

namespace ODE

section Topological

variable {X : Type*} [TopologicalSpace X]

end Topological

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [ProperSpace E]

end Normed

end ODE

end Library

end
