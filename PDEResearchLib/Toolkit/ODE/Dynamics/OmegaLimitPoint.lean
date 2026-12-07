import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.Deriv.Shift
import PDEResearchLib.Toolkit.ODE.Dynamics.Stability
import PDEResearchLib.Toolkit.ODE.Dynamics.OmegaLimitSet
import PDEResearchLib.Toolkit.ODE.Existence.LocallyLipschitzUniqueness
import PDEResearchLib.Toolkit.ODE.Stability.Library.Stability

/-!
# ω-limit set of a point and periodic orbits of an autonomous field

Companion to `pde_latex/PDE/Methods/ODEMethods/` (ω-limit sets, periodic orbits).  For the
autonomous equation `x' = F(x)` the **ω-limit set of a point** `x` is the ω-limit set of the
forward trajectory through `x`:

  `ω(x) = {q : ∃ γ forward solution on [0, ∞) with γ 0 = x and q ∈ ω(γ)}`

(`ODE.omegaLimitPoint F x`).  If the forward solution through `x` ceases to exist in finite time
(blow-up) there is no global forward solution and `ω(x) = ∅`, the usual convention.  For a `C¹`
field forward solutions are unique, so `ω(x) = ω(γ)` for *the* forward solution `γ` through `x`
(`ODE.IsSolutionOn.omegaLimitPoint_eq`), and `ω` is constant along the forward orbit
(`ODE.IsSolutionOn.omegaLimitPoint_apply`).

A **periodic orbit** of `F` (`ODE.IsPeriodicOrbit F Γ`) is the range of a non-constant periodic
solution `p : ℝ → E` of `p' = F(p)`; it is compact, hence closed (`ODE.IsPeriodicOrbit.isClosed`),
and nonempty.

Contents (namespace `ODE`):

* `omegaLimitPoint`, `mem_omegaLimitPoint`, `omegaLimitSet_subset_omegaLimitPoint`;
* `omegaLimitSet_comp_add` — a time shift does not change the ω-limit set of a trajectory;
* `omegaLimitSet_subset_of_forall_le` — a lower bound `c ≤ g (γ t)` on the forward trajectory
  confines `ω(γ)` to the closed set `{c ≤ g}`;
* `IsSolutionOn.comp_add` — the time shift of a forward solution is a forward solution;
* `IsSolutionOn.omegaLimitPoint_eq`, `IsSolutionOn.omegaLimitPoint_apply` (`C¹` fields);
* `IsPeriodicOrbit`, `IsPeriodicOrbit.nonempty`, `IsPeriodicOrbit.isClosed`.
-/

open Filter Topology Set

namespace ODE

section Topological

variable {X : Type*} [TopologicalSpace X]

end Topological

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Periodic orbit.** `Γ` is a periodic orbit of `x' = F(x)` if it is the range of a
non-constant periodic solution `p : ℝ → E` (period `T > 0`). -/
def IsPeriodicOrbit (F : E → E) (Γ : Set E) : Prop :=
  ∃ (p : ℝ → E) (T : ℝ), 0 < T ∧ (∀ t, HasDerivAt p (F (p t)) t) ∧ (∀ t, p (t + T) = p t) ∧
    (∃ t, p t ≠ p 0) ∧ Γ = range p

/-- A periodic orbit contains a point. -/
theorem IsPeriodicOrbit.nonempty {F : E → E} {Γ : Set E} (h : IsPeriodicOrbit F Γ) :
    Γ.Nonempty := by
  obtain ⟨p, T, -, -, -, -, rfl⟩ := h
  exact ⟨p 0, mem_range_self 0⟩

/-- A periodic orbit is compact (image of one period), hence closed. -/
theorem IsPeriodicOrbit.isCompact {F : E → E} {Γ : Set E} (h : IsPeriodicOrbit F Γ) :
    IsCompact Γ := by
  obtain ⟨p, T, hT, hp, hper, -, rfl⟩ := h
  have hcont : Continuous p := continuous_iff_continuousAt.2 fun t => (hp t).continuousAt
  have hP : Function.Periodic p T := hper
  rw [← hP.image_Icc hT 0]
  exact isCompact_Icc.image hcont

variable [ProperSpace E]

end ODE
