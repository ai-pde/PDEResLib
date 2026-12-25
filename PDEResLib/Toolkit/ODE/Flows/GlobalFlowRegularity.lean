import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.ODE.Gronwall
import PDEResLib.Toolkit.ODE.Flows.FlowDifferentiability
import PDEResLib.Toolkit.ODE.Existence.LocallyLipschitzUniqueness
import PDEResLib.Toolkit.ODE.Existence.LipschitzGlobalExistenceTwoSided

/-!
# Global flows of `C¹` fields on finite-dimensional spaces: regularity for all times

Let `F : E → E` be a `C¹` vector field on a finite-dimensional real normed space and let
`φ : ℝ → E → E` be a *global flow of `F` in the ODE sense*: `φ 0 x = x` and
`∂_t φ_t(x) = F (φ_t x)` for all `t, x` (`ODEFlow.IsGlobalFlow`).  This module generalises
`Transport.IsODEFlow` (`PDE.Basics.Transport.FlowRegularityFromODE`, stated for
`EuclideanSpace ℝ (Fin n)`) to an arbitrary finite-dimensional `E`:

* `IsGlobalFlow.group` — the **group law** `φ_t ∘ φ_s = φ_{t+s}` (uniqueness for `C¹` fields);
* `IsGlobalFlow.contDiff` — **spatial `C¹` regularity** `ContDiff ℝ 1 (φ t)` for every `t`: near
  any point the flow coincides with the Picard–Lindelöf local flow of
  `PDE.Methods.ODEMethods.FlowDifferentiability` for small times, and the set of times at which
  `φ t` is `C¹` at a given point is clopen (group law + local step);
* `IsGlobalFlow.hasDerivAt_fderiv` — the **variational equation**
  `∂_t Dφ_t(x) = DF(φ_t x) ∘ Dφ_t(x)` for all `t`, with `Dφ_0(x) = id`
  (`IsGlobalFlow.fderiv_zero`);
* `exists_isGlobalFlow_of_lipschitzWith` — a globally Lipschitz field has a global flow;
* `IsGlobalFlow.dist_le_of_lipschitzWith` — **Grönwall**: `dist (φ_t x) (φ_t y) ≤ dist x y · e^{K|t|}`
  for a `K`-Lipschitz field.
-/

open Filter Topology Set Metric
open scoped NNReal

namespace ODEFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A global flow of `F` in the ODE sense: `φ 0 = id` and `∂_t φ_t(x) = F (φ_t x)`. -/
structure IsGlobalFlow (F : E → E) (φ : ℝ → E → E) : Prop where
  init : ∀ x, φ 0 x = x
  hasDerivAt : ∀ t x, HasDerivAt (fun s => φ s x) (F (φ t x)) t

/-- **Global existence**: a globally Lipschitz field on a complete space has a global flow. -/
theorem exists_isGlobalFlow_of_lipschitzWith [CompleteSpace E] {F : E → E} {K : ℝ≥0}
    (hF : LipschitzWith K F) : ∃ φ : ℝ → E → E, IsGlobalFlow F φ := by
  choose α hα using fun x => ODE.exists_forall_hasDerivAt_of_lipschitzWith hF x 0
  exact ⟨fun t x => α x t, fun x => (hα x).1, fun t x => (hα x).2 t⟩

namespace IsGlobalFlow

variable {F : E → E} {φ : ℝ → E → E}

/-- The orbit `t ↦ φ t x` is continuous. -/
theorem continuous_orbit (hφ : IsGlobalFlow F φ) (x : E) : Continuous fun t => φ t x :=
  continuous_iff_continuousAt.mpr fun t => (hφ.hasDerivAt t x).continuousAt

/-- **Grönwall comparison of orbits** for a `K`-Lipschitz field:
`dist (φ_t x) (φ_t y) ≤ dist x y · exp (K |t|)`. -/
theorem dist_le_of_lipschitzWith (hφ : IsGlobalFlow F φ) {K : ℝ≥0} (hF : LipschitzWith K F)
    (x y : E) (t : ℝ) : dist (φ t x) (φ t y) ≤ dist x y * Real.exp (K * |t|) := by
  rcases le_or_gt 0 t with ht | ht
  · have h := dist_le_of_trajectories_ODE (v := fun _ => F) (K := K) (a := 0) (b := t)
      (f := fun s => φ s x) (g := fun s => φ s y) (δ := dist x y) (fun _ => hF)
      (hφ.continuous_orbit x).continuousOn
      (fun s _ => (hφ.hasDerivAt s x).hasDerivWithinAt)
      (hφ.continuous_orbit y).continuousOn
      (fun s _ => (hφ.hasDerivAt s y).hasDerivWithinAt)
      (by simp [hφ.init])
    have := h t ⟨ht, le_rfl⟩
    simpa [abs_of_nonneg ht] using this
  · -- time reversal: `s ↦ φ (-s) x` solves `x' = -F x`
    have hneg : ∀ z s, HasDerivAt (fun s => φ (-s) z) (-F (φ (-s) z)) s := by
      intro z s
      have h := (hφ.hasDerivAt (-s) z).scomp s (hasDerivAt_neg s)
      simpa [Function.comp_def] using h
    have hF' : LipschitzWith K fun z => -F z := ODE.lipschitzWith_neg_field hF
    have h := dist_le_of_trajectories_ODE (v := fun _ z => -F z) (K := K) (a := 0) (b := -t)
      (f := fun s => φ (-s) x) (g := fun s => φ (-s) y) (δ := dist x y) (fun _ => hF')
      (continuous_iff_continuousAt.mpr fun s => (hneg x s).continuousAt).continuousOn
      (fun s _ => (hneg x s).hasDerivWithinAt)
      (continuous_iff_continuousAt.mpr fun s => (hneg y s).continuousAt).continuousOn
      (fun s _ => (hneg y s).hasDerivWithinAt)
      (by simp [hφ.init])
    have := h (-t) ⟨by linarith, le_rfl⟩
    simpa [abs_of_neg ht] using this

/-- `Dφ_0(x) = id`. -/
theorem fderiv_zero (hφ : IsGlobalFlow F φ) (x : E) :
    fderiv ℝ (φ 0) x = ContinuousLinearMap.id ℝ E := by
  have : φ 0 = id := funext hφ.init
  rw [this, fderiv_id]

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- **Group law** `φ_t (φ_s x) = φ_{t+s} x`, by uniqueness for the `C¹` field `F`. -/
theorem group (hφ : IsGlobalFlow F φ) (hF : ContDiff ℝ 1 F) (s t : ℝ) (x : E) :
    φ t (φ s x) = φ (t + s) x := by
  have hX : ∀ r, HasDerivAt (fun r => φ r (φ s x)) (F (φ r (φ s x))) r :=
    fun r => hφ.hasDerivAt r _
  have hY : ∀ r, HasDerivAt (fun r => φ (r + s) x) (F (φ (r + s) x)) r :=
    fun r => (hφ.hasDerivAt (r + s) x).comp_add_const r s
  have h0 : φ 0 (φ s x) = φ (0 + s) x := by rw [hφ.init, zero_add]
  exact congr_fun (LocallyLipschitzODE.eq_of_contDiff_global hF hX hY h0) t

section LocalFlow

variable {x₀ : E} {C M ε : ℝ} {α : E → ℝ → E} {Y : E → ℝ → E →L[ℝ] E}

/-- Near `x₀` and for `|t| ≤ ε`, the global flow coincides with the local Picard–Lindelöf flow. -/
theorem eq_localFlow (hφ : IsGlobalFlow F φ) (hF : ContDiff ℝ 1 F)
    (S : ODEFlow.FlowSetup F x₀ C M ε α Y) {x : E} (hx : x ∈ closedBall x₀ 1) {t : ℝ}
    (ht : t ∈ Icc (-ε) ε) : φ t x = α x t := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith [S.ε_pos], S.ε_pos⟩
  have hαc : ContinuousOn (α x) (Icc (-ε) ε) :=
    fun r hr => (S.deriv x hx r hr).continuousWithinAt
  have hαd : ∀ r ∈ Ioo (-ε) ε, HasDerivAt (α x) (F (α x r)) r := fun r hr =>
    (S.deriv x hx r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hφc : ContinuousOn (fun r => φ r x) (Icc (-ε) ε) :=
    fun r _ => (hφ.hasDerivAt r x).continuousAt.continuousWithinAt
  have heq : (fun r => φ r x) 0 = α x 0 := by simp [hφ.init, S.init x hx]
  exact LocallyLipschitzODE.eqOn_Icc_of_contDiff_two_sided hF h0 hφc
    (fun r _ => hφ.hasDerivAt r x) hαc hαd heq ht

/-- Near `x₀` and for `|t| < ε`, `φ t` has spatial derivative `Y x t` at `x`. -/
theorem hasFDerivAt_localFlow (hφ : IsGlobalFlow F φ) (hF : ContDiff ℝ 1 F)
    (S : ODEFlow.FlowSetup F x₀ C M ε α Y) {x : E} (hx : x ∈ ball x₀ 1) {t : ℝ}
    (ht : t ∈ Ioo (-ε) ε) : HasFDerivAt (φ t) (Y x t) x := by
  have h0 := S.hasFDerivAt_flow hx ht
  have h1 := h0.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
  have h2 : (ODEFlow.FlowSetup.jointDeriv F α Y (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ) =
      Y x t := by
    ext v; simp [ODEFlow.FlowSetup.jointDeriv_apply]
  rw [h2] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact hφ.eq_localFlow hF S (ball_subset_closedBall hy) (Ioo_subset_Icc_self ht)

/-- Near `x₀` and for `|t| < ε`, `φ t` is `C¹` at `x`. -/
theorem contDiffAt_localFlow (hφ : IsGlobalFlow F φ) (hF : ContDiff ℝ 1 F)
    (S : ODEFlow.FlowSetup F x₀ C M ε α Y) {x : E} (hx : x ∈ ball x₀ 1) {t : ℝ}
    (ht : t ∈ Ioo (-ε) ε) : ContDiffAt ℝ 1 (φ t) x := by
  have hU : IsOpen (ball x₀ 1 ×ˢ Ioo (-ε) ε) := isOpen_ball.prod isOpen_Ioo
  have h1 : ContDiffAt ℝ 1 (fun p : E × ℝ => α p.1 p.2) (x, t) :=
    S.contDiffOn_flow.contDiffAt (hU.mem_nhds ⟨hx, ht⟩)
  have h2 : ContDiffAt ℝ 1 (fun y : E => α y t) x :=
    h1.comp x (contDiffAt_id.prodMk contDiffAt_const)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact hφ.eq_localFlow hF S (ball_subset_closedBall hy) (Ioo_subset_Icc_self ht)

end LocalFlow

/-- `φ_{t'} = φ_{t' - t} ∘ φ_t`. -/
theorem eq_comp (hφ : IsGlobalFlow F φ) (hF : ContDiff ℝ 1 F) (t t' : ℝ) :
    φ t' = φ (t' - t) ∘ φ t :=
  funext fun y => by rw [Function.comp_apply, hφ.group hF, sub_add_cancel]

/-- **Spatial `C¹` regularity of the flow at every point and time.**  The set of times `t` such
that `φ t` is `C¹` at `x` contains `0`, and is open and closed in `ℝ` by the group law together
with the local `C¹` dependence on initial data. -/
theorem contDiffAt (hφ : IsGlobalFlow F φ) (hF : ContDiff ℝ 1 F) (t : ℝ) (x : E) :
    ContDiffAt ℝ 1 (φ t) x := by
  let A : Set ℝ := {s | ContDiffAt ℝ 1 (φ s) x}
  have h0 : (0 : ℝ) ∈ A := by
    show ContDiffAt ℝ 1 (φ 0) x
    have : φ 0 = id := funext hφ.init
    rw [this]; exact contDiffAt_id
  have hopen : IsOpen A := by
    refine isOpen_iff_mem_nhds.mpr fun s hs => ?_
    obtain ⟨C, M, ε, α, Y, S⟩ := ODEFlow.exists_flowSetup hF (φ s x)
    have hε : ∀ᶠ s' in 𝓝 s, s' - s ∈ Ioo (-ε) ε := by
      have : ∀ᶠ s' in 𝓝 s, s' ∈ Ioo (s - ε) (s + ε) :=
        Ioo_mem_nhds (by linarith [S.ε_pos]) (by linarith [S.ε_pos])
      filter_upwards [this] with s' hs'
      exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    show ∀ᶠ s' in 𝓝 s, s' ∈ A
    filter_upwards [hε] with s' hs'
    show ContDiffAt ℝ 1 (φ s') x
    rw [hφ.eq_comp hF s s']
    exact (hφ.contDiffAt_localFlow hF S (mem_ball_self one_pos) hs').comp x hs
  have hclosed : IsClosed A := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.mpr fun s hs => ?_
    obtain ⟨C, M, ε, α, Y, S⟩ := ODEFlow.exists_flowSetup hF (φ s x)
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
    rw [hφ.eq_comp hF s' s]
    exact (hφ.contDiffAt_localFlow hF S hs'b hs').comp x hs'A
  have hA : A = univ :=
    (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left (nonempty_iff_ne_empty.mp ⟨0, h0⟩)
  have : t ∈ A := hA ▸ mem_univ t
  exact this

/-- Every flow map `φ t` is `C¹`. -/
theorem contDiff (hφ : IsGlobalFlow F φ) (hF : ContDiff ℝ 1 F) (t : ℝ) : ContDiff ℝ 1 (φ t) :=
  contDiff_iff_contDiffAt.mpr (hφ.contDiffAt hF t)

/-- **The variational equation** `∂_t Dφ_t(x) = DF(φ_t x) ∘ Dφ_t(x)`, for every `t`. -/
theorem hasDerivAt_fderiv (hφ : IsGlobalFlow F φ) (hF : ContDiff ℝ 1 F) (t : ℝ) (x : E) :
    HasDerivAt (fun s => fderiv ℝ (φ s) x) ((fderiv ℝ F (φ t x)).comp (fderiv ℝ (φ t) x)) t := by
  obtain ⟨C, M, ε, α, Y, S⟩ := ODEFlow.exists_flowSetup hF (φ t x)
  have hp : φ t x ∈ closedBall (φ t x) 1 := mem_closedBall_self zero_le_one
  -- the variational solution at time `0`
  have hY : HasDerivAt (Y (φ t x)) (fderiv ℝ F (φ t x)) 0 := by
    have h := (S.Yderiv (φ t x) hp 0 ⟨by linarith [S.ε_pos], S.ε_pos.le⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [S.ε_pos]) S.ε_pos)
    rwa [S.init (φ t x) hp, S.Yinit (φ t x) hp, ContinuousLinearMap.comp_id] at h
  -- `Dφ_{t+h}(x) = Y (φ_t x) h ∘ Dφ_t(x)` for small `h`
  have hloc : (fun h : ℝ => fderiv ℝ (φ (t + h)) x) =ᶠ[𝓝 0]
      fun h => (Y (φ t x) h).comp (fderiv ℝ (φ t) x) := by
    filter_upwards [Ioo_mem_nhds (show -ε < (0 : ℝ) by linarith [S.ε_pos]) S.ε_pos] with h hh
    have hcomp : φ (t + h) = φ h ∘ φ t :=
      funext fun y => by rw [Function.comp_apply, hφ.group hF, add_comm]
    have hd1 : HasFDerivAt (φ h) (Y (φ t x) h) (φ t x) :=
      hφ.hasFDerivAt_localFlow hF S (mem_ball_self one_pos) hh
    have hd2 : DifferentiableAt ℝ (φ t) x := (hφ.contDiffAt hF t x).differentiableAt one_ne_zero
    rw [hcomp, fderiv_comp x hd1.differentiableAt hd2, hd1.fderiv]
  have hder : HasDerivAt (fun h : ℝ => (Y (φ t x) h).comp (fderiv ℝ (φ t) x))
      ((fderiv ℝ F (φ t x)).comp (fderiv ℝ (φ t) x)) 0 := by
    have h := hY.clm_comp (hasDerivAt_const (0 : ℝ) (fderiv ℝ (φ t) x))
    simpa using h
  have hg : HasDerivAt (fun h : ℝ => fderiv ℝ (φ (t + h)) x)
      ((fderiv ℝ F (φ t x)).comp (fderiv ℝ (φ t) x)) 0 :=
    hder.congr_of_eventuallyEq hloc
  rw [← sub_self t] at hg
  have h := hg.comp_sub_const t t
  have hfun : (fun s : ℝ => fderiv ℝ (φ (t + (s - t))) x) = fun s => fderiv ℝ (φ s) x := by
    funext s; simp
  rw [hfun] at h
  exact h

/-- The spatial derivative `t ↦ Dφ_t(x)` is continuous. -/
theorem continuous_fderiv (hφ : IsGlobalFlow F φ) (hF : ContDiff ℝ 1 F) (x : E) :
    Continuous fun s => fderiv ℝ (φ s) x :=
  continuous_iff_continuousAt.mpr fun t => (hφ.hasDerivAt_fderiv hF t x).continuousAt

end FiniteDimensional

end IsGlobalFlow

end ODEFlow
