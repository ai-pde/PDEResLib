import PDEResLib.Toolkit.ODE.Flows.ParameterFlowAlongSolution
import PDEResLib.Toolkit.ODE.Dynamics.OmegaLimitPoint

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

/-- **Joint derivative of the flow at time `0`**: `(w, b) ↦ w + b • F x`. -/
theorem hasFDerivAt_uncurry_zero [FiniteDimensional ℝ E] (hφ : IsGlobalFlow F φ)
    (hF : ContDiff ℝ 1 F) (x : E) :
    HasFDerivAt (fun p : E × ℝ ↦ φ p.2 p.1)
      (ContinuousLinearMap.fst ℝ E ℝ + (ContinuousLinearMap.snd ℝ E ℝ).smulRight (F x)) (x, 0) := by
  obtain ⟨C, M, ε, α, Y, S⟩ := ODEFlow.exists_flowSetup hF x
  have hx : x ∈ ball x 1 := mem_ball_self one_pos
  have hx' : x ∈ closedBall x 1 := mem_closedBall_self zero_le_one
  have ht : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith [S.ε_pos], S.ε_pos⟩
  have h := S.hasFDerivAt_flow hx ht
  have hJ : ODEFlow.FlowSetup.jointDeriv F α Y (x, 0) =
      ContinuousLinearMap.fst ℝ E ℝ + (ContinuousLinearMap.snd ℝ E ℝ).smulRight (F x) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [ODEFlow.FlowSetup.jointDeriv_apply]
    simp [S.Yinit x hx', S.init x hx']
  rw [hJ] at h
  refine h.congr_of_eventuallyEq ?_
  have hU : IsOpen (ball x 1 ×ˢ Ioo (-ε) ε) := isOpen_ball.prod isOpen_Ioo
  filter_upwards [hU.mem_nhds ⟨hx, ht⟩] with p hp
  exact hφ.eq_localFlow hF S (ball_subset_closedBall hp.1) (Ioo_subset_Icc_self hp.2)

/-- The flow is jointly `C¹` at `(x, 0)`. -/
theorem contDiffAt_uncurry_zero [FiniteDimensional ℝ E] (hφ : IsGlobalFlow F φ)
    (hF : ContDiff ℝ 1 F) (x : E) : ContDiffAt ℝ 1 (fun p : E × ℝ ↦ φ p.2 p.1) (x, 0) := by
  obtain ⟨C, M, ε, α, Y, S⟩ := ODEFlow.exists_flowSetup hF x
  have hU : IsOpen (ball x 1 ×ˢ Ioo (-ε) ε) := isOpen_ball.prod isOpen_Ioo
  have hmem : (x, (0 : ℝ)) ∈ ball x 1 ×ˢ Ioo (-ε) ε :=
    ⟨mem_ball_self one_pos, by linarith [S.ε_pos], S.ε_pos⟩
  have h1 : ContDiffAt ℝ 1 (fun p : E × ℝ ↦ α p.1 p.2) (x, 0) :=
    S.contDiffOn_flow.contDiffAt (hU.mem_nhds hmem)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hmem] with p hp
  exact hφ.eq_localFlow hF S (ball_subset_closedBall hp.1) (Ioo_subset_Icc_self hp.2)

/-- **The flow is jointly `C¹`** in `(x, t)` (group law + regularity at time `0`). -/
theorem contDiffAt_uncurry [FiniteDimensional ℝ E] (hφ : IsGlobalFlow F φ)
    (hF : ContDiff ℝ 1 F) (x : E) (t : ℝ) :
    ContDiffAt ℝ 1 (fun p : E × ℝ ↦ φ p.2 p.1) (x, t) := by
  have hg : ContDiffAt ℝ 1 (fun p : E × ℝ ↦ (φ t p.1, p.2 - t)) (x, t) :=
    ((hφ.contDiff hF t).contDiffAt.comp (x, t) contDiffAt_fst).prodMk
      (contDiffAt_snd.sub contDiffAt_const)
  have h0 := hφ.contDiffAt_uncurry_zero hF (φ t x)
  have hgx : (fun p : E × ℝ ↦ (φ t p.1, p.2 - t)) (x, t) = (φ t x, 0) := by simp
  rw [← hgx] at h0
  have := h0.comp (x, t) hg
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
  simp only [Function.comp]
  rw [hφ.group hF, sub_add_cancel]

/-- The flow is jointly continuous. -/
theorem continuous_uncurry [FiniteDimensional ℝ E] (hφ : IsGlobalFlow F φ)
    (hF : ContDiff ℝ 1 F) : Continuous fun p : E × ℝ ↦ φ p.2 p.1 :=
  continuous_iff_continuousAt.2 fun p ↦ (hφ.contDiffAt_uncurry hF p.1 p.2).continuousAt

end IsGlobalFlow

/-! ### Cutting a `C¹` field off to a globally Lipschitz one -/

/-- **Cut-off.** A `C¹` field on a finite-dimensional space agrees on `closedBall 0 R` with a
globally Lipschitz `C¹` field (multiply by a smooth bump equal to `1` on the ball). -/
theorem exists_lipschitz_cutoff [FiniteDimensional ℝ E] {F : E → E} (hF : ContDiff ℝ 1 F)
    (R : ℝ) :
    ∃ G : E → E, ContDiff ℝ 1 G ∧ (∃ K : ℝ≥0, LipschitzWith K G) ∧
      ∀ x ∈ closedBall (0 : E) R, G x = F x := by
  have hR : 0 ≤ max R 0 := le_max_right _ _
  let χ : ContDiffBump (0 : E) := ⟨max R 0 + 1, max R 0 + 2, by linarith, by linarith⟩
  refine ⟨fun x ↦ χ x • F x, χ.contDiff.smul hF, ?_, fun x hx ↦ ?_⟩
  · exact ODE.ParameterFlow.exists_lipschitzWith_of_hasCompactSupport (χ.contDiff.smul hF)
      χ.hasCompactSupport.smul_right
  · have h1 : χ x = 1 := by
      refine χ.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff] at hx ⊢
      exact hx.trans (by linarith [le_max_left R 0])
    simp [h1]

/-- A `C¹` field has a global `C¹` flow agreeing with its own dynamics on `closedBall 0 R`: there
is a globally Lipschitz `C¹` field `G` equal to `F` on the ball, with a global flow `φ`. -/
theorem exists_isGlobalFlow_cutoff [FiniteDimensional ℝ E] {F : E → E} (hF : ContDiff ℝ 1 F)
    (R : ℝ) :
    ∃ (G : E → E) (φ : ℝ → E → E), ContDiff ℝ 1 G ∧ IsGlobalFlow G φ ∧
      ∀ x ∈ closedBall (0 : E) R, G x = F x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨G, hG, ⟨K, hK⟩, hGF⟩ := exists_lipschitz_cutoff hF R
  obtain ⟨φ, hφ⟩ := exists_isGlobalFlow_of_lipschitzWith hK
  exact ⟨G, φ, hG, hφ, hGF⟩

/-- **Transfer of the dynamics.**  If `G = F` on `S` and the forward `φ`-orbit of `x` (`φ` a
global flow of `G`) stays in `S`, then `t ↦ φ t x` is a forward solution of `x' = F x`. -/
theorem isSolutionOn_of_forward_orbit_mem {F G : E → E} {S : Set E} (hGF : ∀ x ∈ S, G x = F x)
    {φ : ℝ → E → E} (hφ : IsGlobalFlow G φ) {x : E} (hx : ∀ t, 0 ≤ t → φ t x ∈ S) :
    ODE.IsSolutionOn F fun t ↦ φ t x := fun t ht ↦ by
  have := hφ.hasDerivAt t x
  rwa [hGF _ (hx t ht)] at this

/-- **Transfer of ω-limit sets.**  For a `C¹` field `F`, if `G = F` on `S` and the forward
`φ`-orbit of `x` stays in `S`, then `ω_F(x) = ω(t ↦ φ t x)`. -/
theorem omegaLimitPoint_eq_of_forward_orbit_mem [ProperSpace E] {F G : E → E}
    (hF : ContDiff ℝ 1 F) {S : Set E} (hGF : ∀ x ∈ S, G x = F x) {φ : ℝ → E → E}
    (hφ : IsGlobalFlow G φ) {x : E} (hx : ∀ t, 0 ≤ t → φ t x ∈ S) :
    ODE.omegaLimitPoint F x = ODE.omegaLimitSet fun t ↦ φ t x := by
  have := (isSolutionOn_of_forward_orbit_mem hGF hφ hx).omegaLimitPoint_eq hF
  simpa [hφ.init] using this

/-- A non-constant global solution of a `C¹` field passes only through regular points. -/
theorem field_ne_zero_of_nonconst [ProperSpace E] {F : E → E} (hF : ContDiff ℝ 1 F) {z : ℝ → E}
    (hz : ∀ t, HasDerivAt z (F (z t)) t) (hnc : ∃ t, z t ≠ z 0) (t : ℝ) : F (z t) ≠ 0 := by
  intro h0
  have hc : ∀ s, HasDerivAt (fun _ : ℝ ↦ z t) (F ((fun _ : ℝ ↦ z t) s)) s := fun s ↦ by
    simp only [h0]; exact hasDerivAt_const s _
  have := LocallyLipschitzODE.eq_of_contDiff_global hF hz hc (t₀ := t) rfl
  obtain ⟨t', ht'⟩ := hnc
  apply ht'
  rw [this]

/-! ### The planar flow box -/

namespace Planar

/-- `det v w = v₁ w₂ − v₂ w₁`. -/
def det (v w : ℝ × ℝ) : ℝ := v.1 * w.2 - v.2 * w.1

/-- The linear chart `(a, b) ↦ a • v + b • w` of `ℝ²`. -/
noncomputable def frame (v w : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w

/-- The frame map sends `q` to `q₁ v + q₂ w`. -/
theorem frame_apply (v w q : ℝ × ℝ) : frame v w q = q.1 • v + q.2 • w := by
  simp [frame]

/-- The inverse chart (Cramer's rule). -/
noncomputable def frameInv (v w : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (w.2 / det v w, -v.2 / det v w) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-w.1 / det v w, v.1 / det v w)

/-- Formula for the inverse of the frame map. -/
theorem frameInv_apply (v w q : ℝ × ℝ) :
    frameInv v w q = ((w.2 * q.1 - w.1 * q.2) / det v w, (-v.2 * q.1 + v.1 * q.2) / det v w) := by
  simp only [frameInv]
  ext <;> simp <;> ring

/-- The inverse frame map is a left inverse. -/
theorem frameInv_frame {v w : ℝ × ℝ} (h : det v w ≠ 0) (q : ℝ × ℝ) :
    frameInv v w (frame v w q) = q := by
  rw [frame_apply, frameInv_apply]
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [div_eq_iff h]
    simp only [det]
    ring
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [div_eq_iff h]
    simp only [det]
    ring

/-- The inverse frame map is a right inverse. -/
theorem frame_frameInv {v w : ℝ × ℝ} (h : det v w ≠ 0) (q : ℝ × ℝ) :
    frame v w (frameInv v w q) = q := by
  rw [frameInv_apply, frame_apply]
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]
    simp only [det]
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]
    simp only [det]
    ring

/-- The linear chart as a continuous linear equivalence (`det v w ≠ 0`). -/
noncomputable def frameEquiv (v w : ℝ × ℝ) (h : det v w ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (frame v w) (frameInv v w)
    (ContinuousLinearMap.ext (frame_frameInv h)) (ContinuousLinearMap.ext (frameInv_frame h))

/-- The frame equivalence has the frame map as its underlying linear map. -/
theorem coe_frameEquiv (v w : ℝ × ℝ) (h : det v w ≠ 0) :
    ((frameEquiv v w h : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = frame v w := rfl

/-- `det (−w₂, w₁) w = −‖w‖² ≠ 0` for `w ≠ 0`: the perpendicular direction is transverse. -/
theorem det_perp_ne_zero {w : ℝ × ℝ} (hw : w ≠ 0) : det (-w.2, w.1) w ≠ 0 := by
  simp only [det]
  intro h
  apply hw
  have h1 : w.1 ^ 2 + w.2 ^ 2 = 0 := by nlinarith
  have hw1 : w.1 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
  have hw2 : w.2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
  exact Prod.ext hw1 hw2

variable {F : ℝ × ℝ → ℝ × ℝ} {φ : ℝ → ℝ × ℝ → ℝ × ℝ}

/-- The flow-box chart at `p` with transverse direction `v`: `(s, t) ↦ φ t (p + s • v)`. -/
def chart (φ : ℝ → ℝ × ℝ → ℝ × ℝ) (p v : ℝ × ℝ) (q : ℝ × ℝ) : ℝ × ℝ := φ q.2 (p + q.1 • v)

/-- The flow-box chart sends the origin to `p`. -/
theorem chart_zero (hφ : IsGlobalFlow F φ) (p v : ℝ × ℝ) : chart φ p v (0, 0) = p := by
  simp [chart, hφ.init]

/-- The flow-box chart is strictly differentiable at `(0, 0)` with derivative `frame v (F p)`
(invertible when `det v (F p) ≠ 0`). -/
theorem hasStrictFDerivAt_chart (hφ : IsGlobalFlow F φ) (hF : ContDiff ℝ 1 F) {p v : ℝ × ℝ}
    (h : det v (F p) ≠ 0) :
    HasStrictFDerivAt (chart φ p v)
      ((frameEquiv v (F p) h : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
  set g : ℝ × ℝ → (ℝ × ℝ) × ℝ := fun q ↦ (p + q.1 • v, q.2) with hg_def
  have hg : ContDiffAt ℝ 1 g (0, 0) :=
    (contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_const)).prodMk contDiffAt_snd
  have hg' : HasFDerivAt g
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
      (0, 0) := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ p + q.1 • v)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v)
        (0, 0) := by
      exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).smul_const v).const_add p
    exact h1.prodMk hasFDerivAt_snd
  have h0 : g (0, 0) = (p, 0) := by simp [hg_def]
  have hu := hφ.contDiffAt_uncurry_zero hF p
  have hu' := hφ.hasFDerivAt_uncurry_zero hF p
  rw [← h0] at hu hu'
  have hc : ContDiffAt ℝ 1 (chart φ p v) (0, 0) := hu.comp (0, 0) hg
  have hd := hu'.comp (0, 0) hg'
  have hs := hc.hasStrictFDerivAt hd one_ne_zero
  refine hs.congr_fderiv ?_
  rw [coe_frameEquiv]
  refine ContinuousLinearMap.ext fun q ↦ ?_
  simp [frame_apply]

/-- **Flow box at a regular point** of a planar `C¹` field with global flow `φ`.  If
`det v (F p) ≠ 0`, there are an open neighbourhood `U` of `p`, continuous functions
`sec hit : U → ℝ` (section coordinate and hitting time) with `sec p = hit p = 0` and
`φ (hit y) y = p + sec y • v` for `y ∈ U`, and `ε > 0` such that for `|s|, |t| < ε` the point
`φ t (p + s • v)` lies in `U` with coordinates `sec = s`, `hit = −t` (local uniqueness of the
crossing). -/
theorem exists_flowBox (hφ : IsGlobalFlow F φ) (hF : ContDiff ℝ 1 F) {p v : ℝ × ℝ}
    (h : det v (F p) ≠ 0) :
    ∃ (U : Set (ℝ × ℝ)) (sec hit : ℝ × ℝ → ℝ) (ε : ℝ), IsOpen U ∧ p ∈ U ∧ 0 < ε ∧
      ContinuousOn sec U ∧ ContinuousOn hit U ∧ sec p = 0 ∧ hit p = 0 ∧
      (∀ y ∈ U, φ (hit y) y = p + sec y • v) ∧
      ∀ s t : ℝ, |s| < ε → |t| < ε →
        φ t (p + s • v) ∈ U ∧ sec (φ t (p + s • v)) = s ∧ hit (φ t (p + s • v)) = -t := by
  set H := (hasStrictFDerivAt_chart hφ hF h).toOpenPartialHomeomorph with hH
  have hHcoe : ∀ q, H q = chart φ p v q := fun q ↦ by
    rw [hH, HasStrictFDerivAt.toOpenPartialHomeomorph_coe]
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ H.source :=
    (hasStrictFDerivAt_chart hφ hF h).mem_toOpenPartialHomeomorph_source
  have hp : p ∈ H.target := by
    have := H.map_source h00
    rwa [hHcoe, chart_zero hφ] at this
  have hsymm0 : H.symm p = (0, 0) := by
    have := H.left_inv h00
    rwa [hHcoe, chart_zero hφ] at this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 H.open_source (0, 0) h00
  refine ⟨H.target, fun y ↦ (H.symm y).1, fun y ↦ -(H.symm y).2, ε, H.open_target, hp, hε,
    (continuous_fst.comp_continuousOn H.continuousOn_symm),
    (continuous_snd.comp_continuousOn H.continuousOn_symm).neg, by simp [hsymm0],
    by simp [hsymm0], fun y hy ↦ ?_, fun s t hs ht ↦ ?_⟩
  · have h1 : chart φ p v (H.symm y) = y := by rw [← hHcoe]; exact H.right_inv hy
    simp only [chart] at h1
    change φ (-(H.symm y).2) y = p + (H.symm y).1 • v
    calc φ (-(H.symm y).2) y
        = φ (-(H.symm y).2) (φ (H.symm y).2 (p + (H.symm y).1 • v)) := by rw [h1]
      _ = p + (H.symm y).1 • v := by rw [hφ.group hF, neg_add_cancel, hφ.init]
  · have hmem : ((s, t) : ℝ × ℝ) ∈ ball ((0 : ℝ), (0 : ℝ)) ε := by
      rw [mem_ball, Prod.dist_eq]
      simp only [Real.dist_eq, sub_zero]
      exact max_lt hs ht
    have hsrc : ((s, t) : ℝ × ℝ) ∈ H.source := hball hmem
    have hH : H (s, t) = φ t (p + s • v) := by rw [hHcoe]; rfl
    have hli := H.left_inv hsrc
    rw [hH] at hli
    refine ⟨?_, ?_, ?_⟩
    · have := H.map_source hsrc; rwa [hH] at this
    · change (H.symm (φ t (p + s • v))).1 = s
      rw [hli]
    · change -(H.symm (φ t (p + s • v))).2 = -t
      rw [hli]

/-- **Continuous return map on a transverse section through a periodic point.**  Let `φ` be a
global flow of the `C¹` planar field `F`, and `p` a periodic point (`φ T p = p`, `T > 0`) with
`F p ≠ 0`.  Then with the transverse direction `v ⟂ F p` there are an open `Dom ∋ 0` and
continuous functions `P τ : Dom → ℝ` (section coordinate of the return, return time) with
`P 0 = 0`, `τ 0 = T`, `τ > 0` on `Dom` and `φ (τ s) (p + s • v) = p + P s • v`. -/
theorem exists_returnMap (hφ : IsGlobalFlow F φ) (hF : ContDiff ℝ 1 F) {p : ℝ × ℝ} {T : ℝ}
    (hT : 0 < T) (hp : φ T p = p) (hFp : F p ≠ 0) :
    ∃ (v : ℝ × ℝ) (Dom : Set ℝ) (P τ : ℝ → ℝ), det v (F p) ≠ 0 ∧ IsOpen Dom ∧ (0 : ℝ) ∈ Dom ∧
      ContinuousOn P Dom ∧ ContinuousOn τ Dom ∧ P 0 = 0 ∧ τ 0 = T ∧ (∀ s ∈ Dom, 0 < τ s) ∧
      ∀ s ∈ Dom, φ (τ s) (p + s • v) = p + P s • v := by
  set v : ℝ × ℝ := (-(F p).2, (F p).1) with hv
  have hdet : det v (F p) ≠ 0 := det_perp_ne_zero hFp
  obtain ⟨U, sec, hit, ε, hU, hpU, -, hsec, hhit, hsec0, hhit0, hret, -⟩ :=
    exists_flowBox hφ hF hdet
  set g : ℝ → ℝ × ℝ := fun s ↦ φ T (p + s • v) with hg
  have hgc : Continuous g :=
    (hφ.contDiff hF T).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hg0 : g 0 = p := by simp [hg, hp]
  set Dom₀ : Set ℝ := g ⁻¹' U with hDom₀
  have hDom₀o : IsOpen Dom₀ := hU.preimage hgc
  have h0 : (0 : ℝ) ∈ Dom₀ := by simp [hDom₀, hg0, hpU]
  have hmaps : MapsTo g Dom₀ U := fun s hs ↦ hs
  set τ : ℝ → ℝ := fun s ↦ T + hit (g s) with hτ
  set P : ℝ → ℝ := fun s ↦ sec (g s) with hP
  have hτc : ContinuousOn τ Dom₀ := continuousOn_const.add (hhit.comp hgc.continuousOn hmaps)
  have hPc : ContinuousOn P Dom₀ := hsec.comp hgc.continuousOn hmaps
  have hτ0 : τ 0 = T := by simp [hτ, hg0, hhit0]
  set Dom : Set ℝ := Dom₀ ∩ τ ⁻¹' Ioi 0 with hDom
  have hDomo : IsOpen Dom := hτc.isOpen_inter_preimage hDom₀o isOpen_Ioi
  refine ⟨v, Dom, P, τ, hdet, hDomo, ⟨h0, by simp [hτ0, hT]⟩, hPc.mono inter_subset_left,
    hτc.mono inter_subset_left, by simp [hP, hg0, hsec0], hτ0, fun s hs ↦ hs.2,
    fun s hs ↦ ?_⟩
  have := hret (g s) hs.1
  simp only [hg] at this
  rw [hφ.group hF, add_comm] at this
  exact this

/-- **Continuous return map for a periodic orbit of a `C¹` planar field** (not assumed
Lipschitz).  There are a globally Lipschitz `C¹` field `G` agreeing with `F` on a closed ball
whose interior contains `Γ`, a global flow `φ` of `G` (whose orbit through any point of `Γ` is the
periodic solution, so `Γ` is `φ`-invariant), a point `p ∈ Γ` with period `T` and `G p ≠ 0`, and
the continuous return data of `exists_returnMap` for `(φ, p, T)`. -/
theorem _root_.ODE.IsPeriodicOrbit.exists_returnMap {Γ : Set (ℝ × ℝ)} (hF : ContDiff ℝ 1 F)
    (hΓ : ODE.IsPeriodicOrbit F Γ) :
    ∃ (G : ℝ × ℝ → ℝ × ℝ) (φ : ℝ → ℝ × ℝ → ℝ × ℝ) (R : ℝ), ContDiff ℝ 1 G ∧ IsGlobalFlow G φ ∧
      Γ ⊆ ball (0 : ℝ × ℝ) R ∧ (∀ x ∈ closedBall (0 : ℝ × ℝ) R, G x = F x) ∧
      (∀ x ∈ Γ, ∀ t, φ t x ∈ Γ) ∧
      ∃ (p : ℝ × ℝ) (T : ℝ), p ∈ Γ ∧ 0 < T ∧ φ T p = p ∧ G p ≠ 0 ∧
        ∃ (v : ℝ × ℝ) (Dom : Set ℝ) (P τ : ℝ → ℝ), det v (G p) ≠ 0 ∧ IsOpen Dom ∧
          (0 : ℝ) ∈ Dom ∧ ContinuousOn P Dom ∧ ContinuousOn τ Dom ∧ P 0 = 0 ∧ τ 0 = T ∧
          (∀ s ∈ Dom, 0 < τ s) ∧ ∀ s ∈ Dom, φ (τ s) (p + s • v) = p + P s • v := by
  obtain ⟨z, T, hT, hz, hper, hnc, rfl⟩ := hΓ
  -- the orbit is bounded
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun t ↦ (hz t).continuousAt
  have hcpt : IsCompact (range z) := by
    have hP : Function.Periodic z T := hper
    rw [← hP.image_Icc hT 0]
    exact isCompact_Icc.image hzc
  obtain ⟨R₀, hR₀⟩ := hcpt.isBounded.subset_closedBall (0 : ℝ × ℝ)
  set R : ℝ := R₀ + 1 with hR
  have hsub : range z ⊆ ball (0 : ℝ × ℝ) R := fun x hx ↦ by
    have := hR₀ hx
    rw [mem_closedBall] at this
    rw [mem_ball, hR]
    linarith
  obtain ⟨G, φ, hG, hφ, hGF⟩ := exists_isGlobalFlow_cutoff hF R
  -- the periodic solution solves the cut-off equation, hence is the `φ`-orbit
  have hzG : ∀ t, HasDerivAt z (G (z t)) t := fun t ↦ by
    rw [hGF _ (ball_subset_closedBall (hsub (mem_range_self t)))]; exact hz t
  have horbit : ∀ t₀ t, φ t (z t₀) = z (t + t₀) := by
    intro t₀ t
    have h1 : ∀ s, HasDerivAt (fun s ↦ φ s (z t₀)) (G (φ s (z t₀))) s := fun s ↦
      hφ.hasDerivAt s _
    have h2 : ∀ s, HasDerivAt (fun s ↦ z (s + t₀)) (G (z (s + t₀))) s := fun s ↦
      (hzG (s + t₀)).comp_add_const s t₀
    have := LocallyLipschitzODE.eq_of_contDiff_global hG h1 h2 (t₀ := 0) (by simp [hφ.init])
    exact congrFun this t
  have hinv : ∀ x ∈ range z, ∀ t, φ t x ∈ range z := by
    rintro x ⟨t₀, rfl⟩ t
    rw [horbit]; exact mem_range_self _
  have hzne : ∃ t, z t ≠ z 0 := hnc
  have hG0 : G (z 0) ≠ 0 := field_ne_zero_of_nonconst hG hzG hzne 0
  have hpT : φ T (z 0) = z 0 := by
    rw [horbit, add_zero]
    have := hper 0
    rwa [zero_add] at this
  obtain ⟨v, Dom, P, τ, hdet, hDom, h0, hPc, hτc, hP0, hτ0, hτpos, hret⟩ :=
    ODEFlow.Planar.exists_returnMap hφ hG hT hpT hG0
  exact ⟨G, φ, R, hG, hφ, hsub, hGF, hinv, z 0, T, mem_range_self 0, hT, hpT, hG0, v, Dom, P, τ,
    hdet, hDom, h0, hPc, hτc, hP0, hτ0, hτpos, hret⟩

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
  /-- the cut-off field is `C¹` -/
  contDiff_G : ContDiff ℝ 1 G
  /-- `φ` is the global flow of `G` -/
  isGlobalFlow : IsGlobalFlow G φ
  /-- the orbit lies in the ball of radius `R` -/
  subset_ball : Γ ⊆ ball (0 : ℝ × ℝ) R
  /-- `G` agrees with `F` on the closed ball of radius `R` -/
  G_eq : ∀ x ∈ closedBall (0 : ℝ × ℝ) R, G x = F x
  /-- the orbit is invariant under the flow -/
  invariant : ∀ x ∈ Γ, ∀ t, φ t x ∈ Γ
  /-- the base point of the section -/
  p : ℝ × ℝ
  /-- the period -/
  T : ℝ
  /-- the base point lies on the orbit -/
  p_mem : p ∈ Γ
  /-- the period is positive -/
  T_pos : 0 < T
  /-- the base point returns to itself at time `T` -/
  periodic : φ T p = p
  /-- the field does not vanish at the base point -/
  G_p_ne : G p ≠ 0
  /-- transverse direction of the section `s ↦ p + s • v` -/
  v : ℝ × ℝ
  /-- domain of the return map (section coordinate) -/
  Dom : Set ℝ
  /-- the return map (section coordinate) -/
  P : ℝ → ℝ
  /-- the return time -/
  τ : ℝ → ℝ
  /-- the section is transverse to the field at the base point -/
  det_ne : det v (G p) ≠ 0
  /-- the domain of the return map is open -/
  isOpen_Dom : IsOpen Dom
  /-- the domain of the return map contains `0` -/
  zero_mem : (0 : ℝ) ∈ Dom
  /-- the return map is continuous -/
  continuousOn_P : ContinuousOn P Dom
  /-- the return time is continuous -/
  continuousOn_τ : ContinuousOn τ Dom
  /-- the base point is fixed by the return map -/
  P_zero : P 0 = 0
  /-- the return time at the base point is the period -/
  τ_zero : τ 0 = T
  /-- the return time is positive -/
  τ_pos : ∀ s ∈ Dom, 0 < τ s
  /-- the flow at the return time maps the section to itself by the return map -/
  returns : ∀ s ∈ Dom, φ (τ s) (p + s • v) = p + P s • v

/-- Every periodic orbit of a `C¹` planar field has continuous return data. -/
theorem _root_.ODE.IsPeriodicOrbit.nonempty_returnMapData {Γ : Set (ℝ × ℝ)}
    (hF : ContDiff ℝ 1 F) (hΓ : ODE.IsPeriodicOrbit F Γ) : Nonempty (ReturnMapData F Γ) := by
  obtain ⟨G, φ, R, hG, hφ, hsub, hGF, hinv, p, T, hp, hT, hpT, hG0, v, Dom, P, τ, hdet, hDom,
    h0, hPc, hτc, hP0, hτ0, hτpos, hret⟩ := hΓ.exists_returnMap hF
  exact ⟨⟨G, φ, R, hG, hφ, hsub, hGF, hinv, p, T, hp, hT, hpT, hG0, v, Dom, P, τ, hdet, hDom, h0,
    hPc, hτc, hP0, hτ0, hτpos, hret⟩⟩

end Planar

end ODEFlow
