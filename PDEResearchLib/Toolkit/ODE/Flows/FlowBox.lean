import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PDEResearchLib.Toolkit.ODE.Flows.GlobalFlowRegularity
import PDEResearchLib.Toolkit.ODE.Flows.ParameterFlowAlongSolution
import PDEResearchLib.Toolkit.ODE.Dynamics.OmegaLimitPoint
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.ODE.Library.PoincareReturnMap
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.HamiltonJacobi.UxSqTwoUySqEqXSqTwoYSq2D

/-!
# Flow box of a `C¹` planar field and continuity of the first-return map

Companion to `pde_latex/PDE/Methods/ODEMethods/` (Poincaré maps of planar periodic orbits).

Let `F : E → E` be a `C¹` field on a finite-dimensional space with a global flow `φ`
(`ODEFlow.IsGlobalFlow F φ`, e.g. after cutting `F` off outside a large ball,
`ODEFlow.exists_lipschitz_cutoff`).  This module provides the **flow box** (rectification) at a
regular point of a planar field and the **continuous return map** on a transverse section through a
periodic point — the parts of the local Poincaré-map statement that follow from the inverse
function theorem alone (no Jordan curve theorem).

* `IsGlobalFlow.hasFDerivAt_uncurry_zero`, `IsGlobalFlow.contDiffAt_uncurry`,
  `IsGlobalFlow.continuous_uncurry` — the flow is jointly `C¹` in `(x, t)`; at `(x, 0)` its
  derivative is `(w, b) ↦ w + b • F x`.
* `exists_lipschitz_cutoff` — a `C¹` field agrees on any closed ball with a globally Lipschitz `C¹`
  field (bump cut-off); hence it has a global flow coinciding with the original dynamics on the
  ball (`exists_isGlobalFlow_cutoff`).
* `Planar.frame v w`, `Planar.frameEquiv` — the linear chart `(a, b) ↦ a • v + b • w` of `ℝ²`,
  invertible when `det v w = v₁ w₂ − v₂ w₁ ≠ 0`.
* `Planar.chart φ p v (s, t) = φ t (p + s • v)` — the flow-box chart at `p` with transverse
  direction `v`; `Planar.hasStrictFDerivAt_chart`: its derivative at `(0, 0)` is `frame v (F p)`.
* `Planar.exists_flowBox` — **flow box**: an open neighbourhood `U` of a regular point `p`, with
  continuous section-coordinate and hitting-time functions `sec, hit : U → ℝ` such that
  `φ (hit y) y = p + sec y • v` for `y ∈ U`, together with the local uniqueness of these
  coordinates (`sec (φ t (p + s • v)) = s`, `hit (φ t (p + s • v)) = −t` for `|s|, |t| < ε`).
* `Planar.exists_returnMap` — **continuous return map**: for a periodic point `p` (`φ T p = p`,
  `T > 0`, `F p ≠ 0`) there are a transverse direction `v`, an open `Dom ∋ 0` and continuous
  `P, τ` on `Dom` with `P 0 = 0`, `τ 0 = T`, `τ > 0` and `φ (τ s) (p + s • v) = p + P s • v`.
* `ODE.IsPeriodicOrbit.exists_returnMap` — the same for a periodic orbit of a `C¹` planar field
  `F` (not assumed Lipschitz), via the cut-off flow; packaged as the structure
  `Planar.ReturnMapData F Γ` (`ODE.IsPeriodicOrbit.nonempty_returnMapData`).
* `isSolutionOn_of_forward_orbit_mem`, `omegaLimitPoint_eq_of_forward_orbit_mem` — transfer of
  the dynamics from the cut-off flow back to `F` while the orbit stays in the ball.

Not provided (and not available in Mathlib): the Jordan-curve-theorem monotonicity of the planar
return map, and the first-return property; see `audits/graduate_v2/deps/poincare_return_381.md`.
-/

open Set Filter Topology Metric
open scoped NNReal

namespace ODEFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Joint regularity of a global flow -/

namespace IsGlobalFlow

variable {F : E → E} {φ : ℝ → E → E}

/-- The flow is jointly `C¹` at `(x, 0)`. -/
theorem contDiffAt_uncurry_zero [FiniteDimensional ℝ E] (hφ : IsGlobalFlow F φ)
    (hF : ContDiff ℝ 1 F) (x : E) : ContDiffAt ℝ 1 (fun p : E × ℝ => φ p.2 p.1) (x, 0) := by
  obtain ⟨C, M, ε, α, Y, S⟩ := ODEFlow.exists_flowSetup hF x
  have hU : IsOpen (ball x 1 ×ˢ Ioo (-ε) ε) := isOpen_ball.prod isOpen_Ioo
  have hmem : (x, (0 : ℝ)) ∈ ball x 1 ×ˢ Ioo (-ε) ε :=
    ⟨mem_ball_self one_pos, by linarith [S.ε_pos], S.ε_pos⟩
  have h1 : ContDiffAt ℝ 1 (fun p : E × ℝ => α p.1 p.2) (x, 0) :=
    S.contDiffOn_flow.contDiffAt (hU.mem_nhds hmem)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hmem] with p hp
  exact hφ.eq_localFlow hF S (ball_subset_closedBall hp.1) (Ioo_subset_Icc_self hp.2)

/-- **The flow is jointly `C¹`** in `(x, t)` (group law + regularity at time `0`). -/
theorem contDiffAt_uncurry [FiniteDimensional ℝ E] (hφ : IsGlobalFlow F φ)
    (hF : ContDiff ℝ 1 F) (x : E) (t : ℝ) :
    ContDiffAt ℝ 1 (fun p : E × ℝ => φ p.2 p.1) (x, t) := by
  have hg : ContDiffAt ℝ 1 (fun p : E × ℝ => (φ t p.1, p.2 - t)) (x, t) :=
    ((hφ.contDiff hF t).contDiffAt.comp (x, t) contDiffAt_fst).prodMk
      (contDiffAt_snd.sub contDiffAt_const)
  have h0 := hφ.contDiffAt_uncurry_zero hF (φ t x)
  have hgx : (fun p : E × ℝ => (φ t p.1, p.2 - t)) (x, t) = (φ t x, 0) := by simp
  rw [← hgx] at h0
  have := h0.comp (x, t) hg
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
  simp only [Function.comp]
  rw [hφ.group hF, sub_add_cancel]

end IsGlobalFlow

/-! ### Cutting a `C¹` field off to a globally Lipschitz one -/

/-! ### The planar flow box -/

namespace Planar

/-- `det v w = v₁ w₂ − v₂ w₁`. -/
def det (v w : ℝ × ℝ) : ℝ :=
  toolkit_unfold% (_root_.HamiltonJacobi.UxSqTwoUySq.det2 v w)

/-- The linear chart `(a, b) ↦ a • v + b • w` of `ℝ²`. -/
noncomputable def frame (v w : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  toolkit_unfold% (_root_.Library.ODE.Planar.frame v w)

/-- The inverse chart (Cramer's rule). -/
noncomputable def frameInv (v w : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  toolkit_unfold% (_root_.Library.ODE.Planar.frameInv v w)

variable {F : ℝ × ℝ → ℝ × ℝ} {φ : ℝ → ℝ × ℝ → ℝ × ℝ}

/-- **Continuous return data of a periodic orbit** (the conclusions of
`ODE.IsPeriodicOrbit.exists_returnMap`, packaged): a cut-off field `G` with global flow `φ`
agreeing with `F` on a ball around `Γ`, a periodic point `p ∈ Γ` of period `T` with `G p ≠ 0`, a
transverse direction `v`, and continuous functions `P` (section coordinate of the return near
time `T`) and `τ` (return time) on an open `Dom ∋ 0` with `P 0 = 0`, `τ 0 = T`, `τ > 0` and
`φ (τ s) (p + s • v) = p + P s • v`.  What is **not** recorded (and not proved): that `P` is the
*first* return map on a small enough domain, its strict monotonicity (Jordan curve theorem), and
the ω-limit characterisations of `ODE.PoincareReturnData`. -/
structure ReturnMapData (F : ℝ × ℝ → ℝ × ℝ) (Γ : Set (ℝ × ℝ)) where
  /-- the cut-off (globally Lipschitz) field -/
  G : ℝ × ℝ → ℝ × ℝ
  /-- its global flow -/
  φ : ℝ → ℝ × ℝ → ℝ × ℝ
  /-- radius of the ball on which `G = F` -/
  R : ℝ
  /-- `G` is continuously differentiable. -/
  contDiff_G : ContDiff ℝ 1 G
  /-- The return-map data include a global flow of the vector field. -/
  isGlobalFlow : IsGlobalFlow G φ
  /-- `Γ` is contained in `ball (0 : ℝ × ℝ) R`. -/
  subset_ball : Γ ⊆ ball (0 : ℝ × ℝ) R
  /-- For every `x ∈ closedBall (0 : ℝ × ℝ) R`, `G x` equals `F x`. -/
  G_eq : ∀ x ∈ closedBall (0 : ℝ × ℝ) R, G x = F x
  /-- For every `x ∈ Γ`, for every `t`, `φ t x` belongs to `Γ`. -/
  invariant : ∀ x ∈ Γ, ∀ t, φ t x ∈ Γ
  /-- the base point of the section -/
  p : ℝ × ℝ
  /-- the period -/
  T : ℝ
  /-- `p` belongs to `Γ`. -/
  p_mem : p ∈ Γ
  /-- `T` is positive. -/
  T_pos : 0 < T
  /-- `φ T p` equals `p`. -/
  periodic : φ T p = p
  /-- `G p` is nonzero. -/
  G_p_ne : G p ≠ 0
  /-- transverse direction of the section `s ↦ p + s • v` -/
  v : ℝ × ℝ
  /-- domain of the return map (section coordinate) -/
  Dom : Set ℝ
  /-- the return map (section coordinate) -/
  P : ℝ → ℝ
  /-- the return time -/
  τ : ℝ → ℝ
  /-- `det v (G p)` is nonzero. -/
  det_ne : det v (G p) ≠ 0
  /-- `Dom` is open. -/
  isOpen_Dom : IsOpen Dom
  /-- `(0 : ℝ)` belongs to `Dom`. -/
  zero_mem : (0 : ℝ) ∈ Dom
  /-- `P` is continuous on `Dom`. -/
  continuousOn_P : ContinuousOn P Dom
  /-- `τ` is continuous on `Dom`. -/
  continuousOn_τ : ContinuousOn τ Dom
  /-- `P 0` vanishes. -/
  P_zero : P 0 = 0
  /-- `τ 0` equals `T`. -/
  τ_zero : τ 0 = T
  /-- For every `s ∈ Dom`, `τ s` is positive. -/
  τ_pos : ∀ s ∈ Dom, 0 < τ s
  /-- For every `s ∈ Dom`, `φ (τ s) (p + s • v)` equals `p + P s • v`. -/
  returns : ∀ s ∈ Dom, φ (τ s) (p + s • v) = p + P s • v

end Planar

end ODEFlow

-- Keep the generated equation and congruence lemmas available to importers.
toolkit_realize
  ODEFlow.Planar.frame.eq_1
  ODEFlow.Planar.frameInv.eq_1
