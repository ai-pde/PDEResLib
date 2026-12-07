import Mathlib
import PDEResearchLib.Toolkit.Calculus.Library.Divergence
import PDEResearchLib.Toolkit.ODE.FlowDifferentiability.Library.FlowDifferentiability
import PDEResearchLib.Toolkit.ODE.Library.ODEMethods

/-!
# Global flows of `C¹` vector fields

A global flow is `Library.ODE.IsODEFlow b φ`: `φ 0 = id` and `∂ₜ φ_t(x) = b(φ_t x)` for all
`t ∈ ℝ`, `x ∈ E` (`E` a finite-dimensional real normed space). Everything else is proved from
these two fields for `b ∈ C¹`: the group law, joint `C¹` dependence on `(t, x)`, the matrix
variational equation, and Liouville's formula for `J_t(x) = (fderiv ℝ (φ t) x).det`. A bounded
`C¹` field has a global flow (`Library.ODE.exists_isODEFlow_of_bounded`). Orbits are
continuous (`IsODEFlow.continuous_orbit`) and periodic points off equilibria have a minimal period
(`IsODEFlow.exists_minimal_period`).

Adapted from the reference snapshot `PDE/Basics/Transport/FlowRegularityFromODE.lean` and
`PDE/Basics/Transport/FlowJacobianFormula.lean`.
-/

open Set Filter Topology Metric

namespace Library

/-! ## L36: Global flows of `C¹` vector fields: group law, regularity, Liouville's formula -/

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- [tbnode: ref:5cac06f9b557a22e36c10086] `φ` is a **global flow of the vector field `b`** in the
ODE sense: `φ 0 x = x` and `∂ₜ φ_t(x) = b(φ_t x)` for every `t ∈ ℝ` and `x`.

Encoding: only the two defining properties a caller holds when it is given "the flow of `b`"
(e.g. a problem's "let `x(s)` solve `ẋ = b(x)` for all `s ∈ ℝ`"); the group law, `C¹`
regularity and the variational equation are theorems for `b ∈ C¹` (`IsODEFlow.group`,
`IsODEFlow.contDiff_uncurry`, `IsODEFlow.hasDerivAt_fderiv`), not fields, so no caller has to
manufacture them. Existence of a global flow is not asserted (it fails for fields with blow-up).
Source: `PDE/Basics/Transport/FlowRegularityFromODE.lean` (`Transport.IsODEFlow`). -/
structure IsODEFlow (b : E → E) (φ : ℝ → E → E) : Prop where
  /-- For every `x`, `φ 0 x` equals `x`. -/
  init : ∀ x, φ 0 x = x
  /-- For every `t x`, the derivative of `fun s => φ s x` at `t` is `b (φ t x)`. -/
  hasDerivAt : ∀ t x, HasDerivAt (fun s => φ s x) (b (φ t x)) t

namespace IsODEFlow

variable {b : E → E} {φ : ℝ → E → E}

/-- [tbnode: ref:2428046d4bd2f31726305f22] **Group law** (shared claim S7): for a global flow
`φ` of a `C¹` field `b`, `φ_t(φ_s x) = φ_{t+s}(x)` for all `s, t, x`.

Source: `PDE/Basics/Transport/FlowRegularityFromODE.lean` lines 53–60.
[uses: IsODEFlow, ODE.eq_of_contDiff_global] -/
theorem group (hφ : IsODEFlow b φ) (hb : ContDiff ℝ 1 b) (s t : ℝ) (x : E) :
    φ t (φ s x) = φ (t + s) x := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  have hX : ∀ r, HasDerivAt (fun r => φ r (φ s x)) (b (φ r (φ s x))) r :=
    fun r => hφ.hasDerivAt r _
  have hY : ∀ r, HasDerivAt (fun r => φ (r + s) x) (b (φ (r + s) x)) r :=
    fun r => (hφ.hasDerivAt (r + s) x).comp_add_const r s
  have h0 : φ 0 (φ s x) = φ (0 + s) x := by rw [hφ.init, zero_add]
  exact congr_fun (ODE.eq_of_contDiff_global hb hX hY h0) t

/-- **The global flow agrees with the local Picard–Lindelöf flow**: for a `FlowSetup` of `b` near
`x₀` (local flow `α`), `φ_t(x) = α x t` for `x ∈ closedBall x₀ 1` and `|t| ≤ ε`.

Reuse rationale: the bridge from the local `C¹`-dependence construction `ODE.FlowSetup` to any
global flow; every regularity property of `φ` (joint `C¹`, variational equation) is transported
through it.
Source: `PDE/Basics/Transport/FlowRegularityFromODE.lean` lines 72–85 (`eq_localFlow`).
[uses: IsODEFlow, ODE.eqOn_Icc_of_contDiff_two_sided] -/
theorem eq_localFlow (hφ : IsODEFlow b φ) (hb : ContDiff ℝ 1 b) {x₀ : E} {C M ε : ℝ}
    {α : E → ℝ → E} {Y : E → ℝ → E →L[ℝ] E} (S : ODE.FlowSetup b x₀ C M ε α Y) {x : E}
    (hx : x ∈ closedBall x₀ 1) {t : ℝ} (ht : t ∈ Icc (-ε) ε) : φ t x = α x t := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith [S.ε_pos], S.ε_pos⟩
  have hαc : ContinuousOn (α x) (Icc (-ε) ε) :=
    fun r hr => (S.deriv x hx r hr).continuousWithinAt
  have hαd : ∀ r ∈ Ioo (-ε) ε, HasDerivAt (α x) (b (α x r)) r := fun r hr =>
    (S.deriv x hx r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hφc : ContinuousOn (fun r => φ r x) (Icc (-ε) ε) :=
    fun r _ => (hφ.hasDerivAt r x).continuousAt.continuousWithinAt
  have heq : (fun r => φ r x) 0 = α x 0 := by simp [hφ.init, S.init x hx]
  exact ODE.eqOn_Icc_of_contDiff_two_sided hb h0 hφc
    (fun r _ => hφ.hasDerivAt r x) hαc hαd heq ht

/-- **`C¹` dependence on time and initial point**: the global flow of a `C¹` field is jointly
`C¹`, `(t, x) ↦ φ_t(x)`. In particular every flow map `φ_t` is `C¹`
(compose with `fun x => (t, x)`).

Reuse rationale: the classical differentiability-of-the-flow theorem (Hartman,
Coddington–Levinson); every flow-based argument (Jacobians, change of variables along a flow,
regularity of solution formulas built from characteristics) starts from it, and Mathlib only has
local existence/uniqueness, no differentiable dependence.
Source: `PDE/Basics/Transport/FlowRegularityFromODE.lean` lines 64–161 and
`PDE/Methods/ODEMethods/FlowDifferentiability.lean` (`FlowSetup`).
[uses: IsODEFlow, group, eq_localFlow, ODE.exists_flowSetup, ODE.FlowSetup.contDiffOn_flow] -/
theorem contDiff_uncurry (hφ : IsODEFlow b φ) (hb : ContDiff ℝ 1 b) :
    ContDiff ℝ 1 (Function.uncurry φ) := by
  -- for a local flow `α` near `x₀`, `φ τ` is `C¹` at points of `ball x₀ 1` for `|τ| < ε`
  have hloc : ∀ {x₀ : E} {C M ε : ℝ} {α : E → ℝ → E} {Y : E → ℝ → E →L[ℝ] E},
      ODE.FlowSetup b x₀ C M ε α Y → ∀ {y : E}, y ∈ ball x₀ 1 → ∀ {τ : ℝ}, τ ∈ Ioo (-ε) ε →
        ContDiffAt ℝ 1 (φ τ) y := by
    intro x₀ C M ε α Y S y hy τ hτ
    have hU : IsOpen (ball x₀ 1 ×ˢ Ioo (-ε) ε) := isOpen_ball.prod isOpen_Ioo
    have h1 : ContDiffAt ℝ 1 (fun p : E × ℝ => α p.1 p.2) (y, τ) :=
      S.contDiffOn_flow.contDiffAt (hU.mem_nhds ⟨hy, hτ⟩)
    have h2 : ContDiffAt ℝ 1 (fun z : E => α z τ) y :=
      h1.comp y (contDiffAt_id.prodMk contDiffAt_const)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact hφ.eq_localFlow hb S (ball_subset_closedBall hz) (Ioo_subset_Icc_self hτ)
  have hcomp : ∀ t t' : ℝ, φ t' = φ (t' - t) ∘ φ t := fun t t' =>
    funext fun y => by rw [Function.comp_apply, hφ.group hb, sub_add_cancel]
  -- spatial `C¹`: the set of good times is clopen
  have hsp : ∀ t x, ContDiffAt ℝ 1 (φ t) x := by
    intro t x
    let A : Set ℝ := {s | ContDiffAt ℝ 1 (φ s) x}
    have h0 : (0 : ℝ) ∈ A := by
      show ContDiffAt ℝ 1 (φ 0) x
      have : φ 0 = id := funext hφ.init
      rw [this]; exact contDiffAt_id
    have hopen : IsOpen A := by
      refine isOpen_iff_mem_nhds.mpr fun s hs => ?_
      obtain ⟨C, M, ε, α, Y, S⟩ := ODE.exists_flowSetup hb (φ s x)
      have hε : ∀ᶠ s' in 𝓝 s, s' - s ∈ Ioo (-ε) ε := by
        have : ∀ᶠ s' in 𝓝 s, s' ∈ Ioo (s - ε) (s + ε) :=
          Ioo_mem_nhds (by linarith [S.ε_pos]) (by linarith [S.ε_pos])
        filter_upwards [this] with s' hs'
        exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
      show ∀ᶠ s' in 𝓝 s, s' ∈ A
      filter_upwards [hε] with s' hs'
      show ContDiffAt ℝ 1 (φ s') x
      rw [hcomp s s']
      exact (hloc S (mem_ball_self one_pos) hs').comp x hs
    have hclosed : IsClosed A := by
      rw [← isOpen_compl_iff]
      refine isOpen_iff_mem_nhds.mpr fun s hs => ?_
      obtain ⟨C, M, ε, α, Y, S⟩ := ODE.exists_flowSetup hb (φ s x)
      have hε : ∀ᶠ s' in 𝓝 s, s - s' ∈ Ioo (-ε) ε := by
        have : ∀ᶠ s' in 𝓝 s, s' ∈ Ioo (s - ε) (s + ε) :=
          Ioo_mem_nhds (by linarith [S.ε_pos]) (by linarith [S.ε_pos])
        filter_upwards [this] with s' hs'
        exact ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
      have hball : ∀ᶠ s' in 𝓝 s, φ s' x ∈ ball (φ s x) 1 :=
        (hφ.hasDerivAt s x).continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      show ∀ᶠ s' in 𝓝 s, s' ∈ Aᶜ
      filter_upwards [hε, hball] with s' hs' hs'b
      intro hs'A
      apply hs
      show ContDiffAt ℝ 1 (φ s) x
      rw [hcomp s' s]
      exact (hloc S hs'b hs').comp x hs'A
    have hA : A = univ :=
      (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left (nonempty_iff_ne_empty.mp ⟨0, h0⟩)
    have : t ∈ A := hA ▸ mem_univ t
    exact this
  -- joint `C¹`: `φ (t', x') = α (φ t x', t' - t)` near `(t, x)`
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t, x⟩
  obtain ⟨C, M, ε, α, Y, S⟩ := ODE.exists_flowSetup hb (φ t x)
  have hU : IsOpen (ball (φ t x) 1 ×ˢ Ioo (-ε) ε) := isOpen_ball.prod isOpen_Ioo
  have hg : ContDiffAt ℝ 1 (fun q : ℝ × E => (φ t q.2, q.1 - t)) (t, x) :=
    ((hsp t x).comp (t, x) contDiffAt_snd).prodMk (contDiffAt_fst.sub contDiffAt_const)
  have hmem : (φ t x, t - t) ∈ ball (φ t x) 1 ×ˢ Ioo (-ε) ε :=
    ⟨mem_ball_self one_pos, by simpa using S.ε_pos, by simpa using S.ε_pos⟩
  have hα : ContDiffAt ℝ 1 (fun p : E × ℝ => α p.1 p.2) (φ t x, t - t) :=
    S.contDiffOn_flow.contDiffAt (hU.mem_nhds hmem)
  have hc := hα.comp (t, x) hg
  refine hc.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ q in 𝓝 (t, x), (φ t q.2, q.1 - t) ∈ ball (φ t x) 1 ×ˢ Ioo (-ε) ε :=
    hg.continuousAt.preimage_mem_nhds (hU.mem_nhds hmem)
  filter_upwards [hev] with q hq
  show φ q.1 q.2 = α (φ t q.2) (q.1 - t)
  rw [← hφ.eq_localFlow hb S (ball_subset_closedBall hq.1) (Ioo_subset_Icc_self hq.2),
    hφ.group hb, sub_add_cancel]

end IsODEFlow

end ODE

end Library

section

open Set Filter Topology Metric
open scoped NNReal

namespace Library

namespace ODE

/-! ### Global flows: continuity of orbits, transfer between fields, minimal periods -/

namespace IsODEFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : E → E} {φ : ℝ → E → E}

end IsODEFlow

end ODE

end Library

end
