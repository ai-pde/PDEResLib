import PDEResLib.Toolkit.ODE.Dynamics.Stability
import PDEResLib.Toolkit.ODE.Dynamics.OmegaLimitSet
import PDEResLib.Toolkit.ODE.Existence.LocallyLipschitzUniqueness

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

/-- A time shift does not change the ω-limit set: `ω(t ↦ γ (t + c)) = ω(γ)`. -/
theorem omegaLimitSet_comp_add (γ : ℝ → X) (c : ℝ) :
    omegaLimitSet (fun s ↦ γ (s + c)) = omegaLimitSet γ := by
  ext q
  constructor
  · rintro ⟨τ, hτ, hq⟩
    exact ⟨fun j ↦ τ j + c, tendsto_atTop_add_const_right _ c hτ, hq⟩
  · rintro ⟨τ, hτ, hq⟩
    refine ⟨fun j ↦ τ j - c, ?_, ?_⟩
    · have := tendsto_atTop_add_const_right _ (-c) hτ
      simpa [sub_eq_add_neg] using this
    · simpa [sub_add_cancel] using hq

/-- **Confinement by a lower bound.** If `c ≤ g (γ t)` for every `t ≥ 0` and `g` is continuous,
then `ω(γ) ⊆ {q | c ≤ g q}`. -/
theorem omegaLimitSet_subset_of_forall_le {γ : ℝ → X} {g : X → ℝ} (hg : Continuous g) {c : ℝ}
    (h : ∀ t, 0 ≤ t → c ≤ g (γ t)) : omegaLimitSet γ ⊆ {q | c ≤ g q} := by
  rintro q ⟨τ, hτ, hq⟩
  refine (isClosed_le continuous_const hg).mem_of_tendsto hq ?_
  filter_upwards [hτ.eventually_ge_atTop 0] with j hj
  exact h _ hj

end Topological

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **ω-limit set of the point `x`** for the autonomous equation `x' = F(x)`: the ω-limit set
of the forward trajectory through `x`.  (Empty if no global forward solution through `x` exists.) -/
def omegaLimitPoint (F : E → E) (x : E) : Set E :=
  {q | ∃ γ : ℝ → E, IsSolutionOn F γ ∧ γ 0 = x ∧ q ∈ omegaLimitSet γ}

/-- Membership in the `ω`-limit set of a point. -/
theorem mem_omegaLimitPoint {F : E → E} {x q : E} :
    q ∈ omegaLimitPoint F x ↔
      ∃ γ : ℝ → E, IsSolutionOn F γ ∧ γ 0 = x ∧ q ∈ omegaLimitSet γ := Iff.rfl

/-- The `ω`-limit set of a solution is contained in that of its initial point. -/
theorem omegaLimitSet_subset_omegaLimitPoint {F : E → E} {γ : ℝ → E} (h : IsSolutionOn F γ) :
    omegaLimitSet γ ⊆ omegaLimitPoint F (γ 0) := fun _ hq ↦ ⟨γ, h, rfl, hq⟩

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
  have hcont : Continuous p := continuous_iff_continuousAt.2 fun t ↦ (hp t).continuousAt
  have hP : Function.Periodic p T := hper
  rw [← hP.image_Icc hT 0]
  exact isCompact_Icc.image hcont

/-- A periodic orbit is closed. -/
theorem IsPeriodicOrbit.isClosed {F : E → E} {Γ : Set E} (h : IsPeriodicOrbit F Γ) :
    IsClosed Γ := h.isCompact.isClosed

/-- The time shift `s ↦ γ (s + c)`, `c ≥ 0`, of a forward solution is a forward solution. -/
theorem IsSolutionOn.comp_add {F : E → E} {γ : ℝ → E} (h : IsSolutionOn F γ) {c : ℝ}
    (hc : 0 ≤ c) : IsSolutionOn F (fun s ↦ γ (s + c)) := fun s hs ↦
  (h (s + c) (by linarith)).comp_add_const s c

variable [ProperSpace E]

/-- For a `C¹` field, `ω(γ 0) = ω(γ)` for every forward solution `γ` (uniqueness of forward
solutions). -/
theorem IsSolutionOn.omegaLimitPoint_eq {F : E → E} (hF : ContDiff ℝ 1 F) {γ : ℝ → E}
    (h : IsSolutionOn F γ) : omegaLimitPoint F (γ 0) = omegaLimitSet γ := by
  refine Subset.antisymm ?_ (omegaLimitSet_subset_omegaLimitPoint h)
  rintro q ⟨γ', h', h0, hq⟩
  have heq : ∀ t, 0 ≤ t → γ' t = γ t := fun t ht ↦
    LocallyLipschitzODE.eq_of_contDiff_forward hF h' h h0 ht
  rwa [omegaLimitSet_congr heq] at hq

/-- For a `C¹` field, the ω-limit set is constant along the forward orbit:
`ω(γ t) = ω(γ)` for `t ≥ 0`. -/
theorem IsSolutionOn.omegaLimitPoint_apply {F : E → E} (hF : ContDiff ℝ 1 F) {γ : ℝ → E}
    (h : IsSolutionOn F γ) {t : ℝ} (ht : 0 ≤ t) : omegaLimitPoint F (γ t) = omegaLimitSet γ := by
  have h' := (h.comp_add ht).omegaLimitPoint_eq hF
  simp only [zero_add] at h'
  rw [h', omegaLimitSet_comp_add]

end ODE
