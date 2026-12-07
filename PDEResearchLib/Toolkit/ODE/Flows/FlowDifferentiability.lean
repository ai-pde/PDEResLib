import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.HeineCantor
import PDEResearchLib.Toolkit.ODE.Existence.LipschitzGlobalExistence
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Transport.CharacteristicFlow2D
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.ODE.FlowDifferentiability.Library.FlowDifferentiability

/-!
# `C¹` dependence of ODE solutions on the initial point

For a `C¹` vector field `F : E → E` on a finite-dimensional real normed space we construct the
local flow `α x t` near a point `x₀` (Picard–Lindelöf on the ball `closedBall x₀ 2`, times
`|t| ≤ ε`) and prove that `(x, t) ↦ α x t` is jointly `C¹` — the classical **differentiability of
the flow** / **variational equation** theorem (Hartman, Coddington–Levinson).

* `ODEFlow.norm_le_of_norm_deriv_le_Icc` — a two-sided Grönwall estimate on `[-ε, ε]`.
* `ODEFlow.FlowSetup` — the data of the construction: constants `C` (bound of `‖DF‖` on the ball),
  `M` (bound of `‖F‖`), the time `ε`, the flow `α`, and the solution `Y x` of the **variational
  equation** `Y' = DF(α x t) ∘ Y`, `Y 0 = id`; `ODEFlow.exists_flowSetup` constructs it.
* `ODEFlow.FlowSetup.norm_flow_sub_flow_le` — Lipschitz dependence on the initial point.
* `ODEFlow.FlowSetup.exists_forall_norm_flow_sub_sub_le` — the `o(‖h‖)` estimate
  `‖α (x + h) t - α x t - Y x t h‖ ≤ c ‖h‖`, uniformly in `t` (Grönwall on the difference).
* `ODEFlow.FlowSetup.hasFDerivAt_flow` — the joint derivative `(v, τ) ↦ Y x t v + τ F (α x t)`.
* `ODEFlow.FlowSetup.contDiffOn_flow` — joint `C¹` regularity on `ball x₀ 1 ×ˢ Ioo (-ε) ε`.
* `Characteristics.hasC1LocalFlow_of_contDiff` — every `C¹` field has a `C¹` local flow.
* `Characteristics.QuasilinearFirstOrder2D.localCauchy` — the **unconditional local Cauchy
  theorem** for quasilinear first-order equations in the plane.
-/

open Set Filter Topology Metric Real
open scoped NNReal

namespace ODEFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### A two-sided Grönwall estimate -/

/-! ### The flow and the variational equation -/

/-- The data of the local flow construction near `x₀` for the `C¹` field `F`: `‖fderiv ℝ F‖ ≤ C`
and `‖F‖ ≤ M` on `closedBall x₀ 2`; for every initial point `x ∈ closedBall x₀ 1` the flow
`α x : ℝ → E` solves `α' = F α`, `α 0 = x` on `[-ε, ε]` staying in `closedBall x₀ 2`, and
`Y x : ℝ → (E →L[ℝ] E)` solves the variational equation `Y' = DF (α x t) ∘ Y`, `Y 0 = id`. -/
structure FlowSetup (F : E → E) (x₀ : E) (C M ε : ℝ) (α : E → ℝ → E)
    (Y : E → ℝ → E →L[ℝ] E) : Prop where
  /-- `F` is continuously differentiable. -/
  contDiff : toolkit_field% (@_root_.Library.ODE.FlowSetup.mk E _ _ F x₀ C M ε α Y)
  /-- `C` is positive. -/
  C_pos : toolkit_field% (@_root_.Library.ODE.FlowSetup.mk E _ _ F x₀ C M ε α Y contDiff)
  /-- `M` is nonnegative. -/
  M_nonneg : toolkit_field% (@_root_.Library.ODE.FlowSetup.mk E _ _ F x₀ C M ε α Y contDiff C_pos)
  /-- `ε` is positive. -/
  ε_pos : toolkit_field% (@_root_.Library.ODE.FlowSetup.mk E _ _ F x₀ C M ε α Y contDiff C_pos M_nonneg)
  /-- For every `p ∈ closedBall x₀ 2`, the norm of `F p` is bounded above by `M`. -/
  normF : toolkit_field% (@_root_.Library.ODE.FlowSetup.mk E _ _ F x₀ C M ε α Y contDiff C_pos M_nonneg ε_pos)
  /-- For every `p ∈ closedBall x₀ 2`, the norm of `fderiv ℝ F p` is bounded above by `C`. -/
  normDF : toolkit_field% (@_root_.Library.ODE.FlowSetup.mk E _ _ F x₀ C M ε α Y contDiff C_pos M_nonneg ε_pos normF)
  /-- For every `x ∈ closedBall x₀ 1`, `α x 0` equals `x`. -/
  init : toolkit_field% (@_root_.Library.ODE.FlowSetup.mk E _ _ F x₀ C M ε α Y contDiff C_pos M_nonneg ε_pos normF normDF)
  /-- For every `x ∈ closedBall x₀ 1`, for every `t ∈ Icc (-ε) ε`, the derivative of `α x` within
  `Icc (-ε) ε` at `t` is `F (α x t)`. -/
  deriv : toolkit_field% (@_root_.Library.ODE.FlowSetup.mk E _ _ F x₀ C M ε α Y contDiff C_pos M_nonneg ε_pos normF normDF init)
  /-- For every `x ∈ closedBall x₀ 1`, for every `t ∈ Icc (-ε) ε`, `α x t` belongs to `closedBall
  x₀ 2`. -/
  mem : toolkit_field% (@_root_.Library.ODE.FlowSetup.mk E _ _ F x₀ C M ε α Y contDiff C_pos M_nonneg ε_pos normF normDF init deriv)
  /-- For every `x ∈ closedBall x₀ 1`, `Y x 0` equals `ContinuousLinearMap.id ℝ E`. -/
  Yinit : toolkit_field% (@_root_.Library.ODE.FlowSetup.mk E _ _ F x₀ C M ε α Y contDiff C_pos M_nonneg ε_pos normF normDF init deriv mem)
  /-- For every `x ∈ closedBall x₀ 1`, for every `t ∈ Icc (-ε) ε`, the derivative of `Y x` within
  `Icc (-ε) ε` at `t` is `(fderiv ℝ F (α x t)).comp (Y x t)`. -/
  Yderiv : toolkit_field% (@_root_.Library.ODE.FlowSetup.mk E _ _ F x₀ C M ε α Y contDiff C_pos M_nonneg ε_pos normF normDF init deriv mem Yinit)

/-- Fieldwise conversion to the migrated predicate. -/
theorem FlowSetup.iffMigrated (F : E → E) (x₀ : E) (C M ε : ℝ) (α : E → ℝ → E)
    (Y : E → ℝ → E →L[ℝ] E) :
    @FlowSetup E _ _ F x₀ C M ε α Y ↔ @_root_.Library.ODE.FlowSetup E _ _ F x₀ C M ε α Y :=
  ⟨fun h => ⟨h.contDiff, h.C_pos, h.M_nonneg, h.ε_pos, h.normF, h.normDF, h.init, h.deriv, h.mem, h.Yinit, h.Yderiv⟩,
   fun h => ⟨h.contDiff, h.C_pos, h.M_nonneg, h.ε_pos, h.normF, h.normDF, h.init, h.deriv, h.mem, h.Yinit, h.Yderiv⟩⟩

section Construction

variable [FiniteDimensional ℝ E]

/-- **Construction of the local flow and of the variational solution** (Picard–Lindelöf). -/
theorem exists_flowSetup {F : E → E} (hF : ContDiff ℝ 1 F) (x₀ : E) :
    ∃ (C M ε : ℝ) (α : E → ℝ → E) (Y : E → ℝ → E →L[ℝ] E), FlowSetup F x₀ C M ε α Y := by
  simp only [ODEFlow.FlowSetup.iffMigrated] at *
  exact _root_.Library.ODE.exists_flowSetup hF x₀

end Construction

namespace FlowSetup

variable {F : E → E} {x₀ : E} {C M ε : ℝ} {α : E → ℝ → E} {Y : E → ℝ → E →L[ℝ] E}

/-- The joint derivative of the flow at `(x, t)`. -/
noncomputable def jointDeriv (F : E → E) (α : E → ℝ → E) (Y : E → ℝ → E →L[ℝ] E)
    (p : E × ℝ) : E × ℝ →L[ℝ] E :=
  toolkit_unfold% (_root_.Library.ODE.FlowSetup.jointDeriv F α Y p)

/-- `jointDeriv F α Y p v` equals `Y p.1 p.2 v.1 + v.2 • F (α p.1 p.2)`. -/
theorem jointDeriv_apply (F : E → E) (α : E → ℝ → E) (Y : E → ℝ → E →L[ℝ] E) (p : E × ℝ)
    (v : E × ℝ) : jointDeriv F α Y p v = Y p.1 p.2 v.1 + v.2 • F (α p.1 p.2) :=
  _root_.Library.ODE.FlowSetup.jointDeriv_apply F α Y p v

/-- **Joint differentiability of the flow**: at `(x, t)` with `‖x - x₀‖ < 1`, `|t| < ε`, the map
`(x, t) ↦ α x t` has derivative `(v, τ) ↦ Y x t v + τ • F (α x t)`. -/
theorem hasFDerivAt_flow [FiniteDimensional ℝ E] (S : FlowSetup F x₀ C M ε α Y) {x : E}
    (hx : x ∈ ball x₀ 1) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
    HasFDerivAt (fun p : E × ℝ => α p.1 p.2) (jointDeriv F α Y (x, t)) (x, t) := by
  simp only [ODEFlow.FlowSetup.iffMigrated] at *
  exact _root_.Library.ODE.FlowSetup.hasFDerivAt_flow S hx ht

/-- **Joint `C¹` regularity of the flow** on `ball x₀ 1 ×ˢ Ioo (-ε) ε`. -/
theorem contDiffOn_flow [FiniteDimensional ℝ E] (S : FlowSetup F x₀ C M ε α Y) :
    ContDiffOn ℝ 1 (fun p : E × ℝ => α p.1 p.2) (ball x₀ 1 ×ˢ Ioo (-ε) ε) := by
  simp only [ODEFlow.FlowSetup.iffMigrated] at *
  exact _root_.Library.ODE.FlowSetup.contDiffOn_flow S

end FlowSetup

end ODEFlow

namespace Characteristics

end Characteristics

-- Keep the generated equation and congruence lemmas available to importers.
toolkit_realize
  ODEFlow.FlowSetup.jointDeriv.eq_1
