import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import PDE.Methods.ODEMethods.GronwallInequalities
import PDE.Equations.Parabolic.DynamicBoundaryEnergy

/-!
# Energy conservation for the wave equation on `ℝⁿ`

For a smooth solution `u` of `u_tt = a² Δu` on `ℝⁿ × (0, ∞)` whose time slices are
compactly supported (finite propagation speed for compactly supported data), the energy

    E(t) = ∫_{ℝⁿ} ( u_t(x,t)² + a² ‖∇u(x,t)‖² ) dx

is conserved: `E(t) = E(0) = ∫ (ψ² + a² ‖∇φ‖²)` for the data `u(·,0) = φ`, `u_t(·,0) = ψ`.

Proof: differentiate under the integral (all slices live in a fixed ball on bounded time
intervals, so the integrands are dominated by constants there), use `u_tt = a²Δu`, the
commutation `∂_t ∇u = ∇ u_t` (symmetry of second derivatives of the jointly smooth `u`),
and integrate by parts on `ℝⁿ` (`∫ ⟪∇f, ∇g⟫ = −∫ f Δg` for smooth compactly supported
`f, g`, via the Schwartz-space integration by parts `SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left`):

    E'(t) = 2∫ (u_t u_tt + a² ⟪∇u, ∇u_t⟫) = 2a² ∫ (u_t Δu + ⟪∇u, ∇u_t⟫) = 0.

## Main statements

* `IsSmoothWaveSolutionND` — smooth solution with finite-speed support property.
* `energyND` — the energy.
* `IsSmoothWaveSolutionND.energy_eq` — `E(t) = E(0)` for `t ≥ 0`.
* `IsSmoothWaveSolutionND.energy_zero_eq` — `E(0)` in terms of the data.
-/

open Real MeasureTheory InnerProductSpace Laplacian Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Wave

variable {n : ℕ}

/-- A smooth solution of `u_tt = a² Δu` on `ℝⁿ × (0,∞)` (jointly `C^∞` on `ℝⁿ × ℝ`) whose
time slices are compactly supported, uniformly on bounded time intervals.  The last
property is the *finite propagation speed* consequence (3) of the source: for compactly
supported data the support of `u(·,t)` stays in a fixed ball on `[0, T]`. -/
structure IsSmoothWaveSolutionND (a : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop where
  /-- joint smoothness in `(x, t)` -/
  smooth : ContDiff ℝ ∞ (Function.uncurry u)
  /-- the wave equation `u_tt = a² Δu` for `t > 0` -/
  waveEq : ∀ x t, 0 < t → HasDerivAt (fun s => deriv (u x) s) (a ^ 2 * Δ (fun y => u y t) x) t
  /-- finite propagation speed: on `[0, T]` all slices vanish outside a fixed ball -/
  finiteSpeed : ∀ T : ℝ, ∃ R : ℝ, ∀ t ∈ Icc 0 T, ∀ x, R < ‖x‖ → u x t = 0

/-- The wave energy `E(t) = ∫ (u_t² + a² ‖∇u‖²) dx`. -/
noncomputable def energyND (a : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, ((deriv (u x) t) ^ 2 + a ^ 2 * ‖gradient (fun y => u y t) x‖ ^ 2)

namespace IsSmoothWaveSolutionND

variable {a : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}

/-- Time slices are smooth. -/
theorem slice_contDiff (hu : IsSmoothWaveSolutionND a u) (t : ℝ) :
    ContDiff ℝ ∞ (fun x => u x t) :=
  hu.smooth.comp (contDiff_id.prodMk contDiff_const)

/-! ### Auxiliary: relating `deriv (u x)` to `fderiv` of the joint map -/

private abbrev E' (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `deriv (u x) t = fderiv ℝ (uncurry u) (x, t) (0, 1)` -/
private lemma deriv_eq_fderiv_apply (hu : IsSmoothWaveSolutionND a u)
    (x : E' n) (t : ℝ) :
    deriv (u x) t = fderiv ℝ (Function.uncurry u) (x, t) (0, 1) := by
  have hd : DifferentiableAt ℝ (Function.uncurry u) (x, t) :=
    (hu.smooth.differentiable (by simp)).differentiableAt
  have h1 : HasDerivAt (fun s : ℝ => ((x : E' n), s)) ((0 : E' n), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact (hd.hasFDerivAt.comp_hasDerivAt t h1).deriv

/-- Time slices of `u_t` are smooth. -/
theorem slice_deriv_contDiff (hu : IsSmoothWaveSolutionND a u) (t : ℝ) :
    ContDiff ℝ ∞ (fun x => deriv (u x) t) := by
  have heq : (fun x => deriv (u x) t) = (fun x => fderiv ℝ (Function.uncurry u) (x, t) (0, 1)) :=
    funext fun x => deriv_eq_fderiv_apply hu x t
  rw [heq]
  exact ((hu.smooth.fderiv_right le_rfl).clm_apply contDiff_const).comp
    (contDiff_id.prodMk contDiff_const)

/-- Time slices have compact support. -/
theorem slice_hasCompactSupport (hu : IsSmoothWaveSolutionND a u) {t : ℝ} (ht : 0 ≤ t) :
    HasCompactSupport (fun x => u x t) := by
  obtain ⟨R, hR⟩ := hu.finiteSpeed t
  have hRnn : 0 ≤ max R 0 + 1 := by positivity
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E' n) (max R 0 + 1))
  intro x hx
  simp only [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  push Not at h
  have hxR : R < ‖x‖ := lt_of_le_of_lt (le_add_of_nonneg_right one_pos.le |>.trans'
    (le_max_left R 0)) h
  exact hx (hR t ⟨ht, le_refl t⟩ x hxR)

/-- Time slices of `u_t` have compact support. -/
theorem slice_deriv_hasCompactSupport (hu : IsSmoothWaveSolutionND a u) {t : ℝ} (ht : 0 ≤ t) :
    HasCompactSupport (fun x => deriv (u x) t) := by
  obtain ⟨R, hR⟩ := hu.finiteSpeed (t + 1)
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E' n) (max R 0 + 1))
  intro x hx
  simp only [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hle
  push Not at hle
  apply hx
  have hxR : R < ‖x‖ := lt_of_le_of_lt (le_add_of_nonneg_right one_pos.le |>.trans'
    (le_max_left R 0)) hle
  -- u x s = 0 for all s ∈ [0, t+1]
  have hvanish : ∀ s ∈ Icc 0 (t + 1), u x s = 0 := fun s hs => hR s hs x hxR
  -- deriv (u x) s = 0 for s ∈ (0, t+1)
  have hderiv_zero : ∀ s ∈ Ioo 0 (t + 1), deriv (u x) s = 0 := by
    intro s hs
    have hmem : Ioo 0 (t + 1) ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
    have : (fun τ => u x τ) =ᶠ[𝓝 s] fun _ => 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioo 0 (t + 1), hmem, fun τ hτ => hvanish τ (Ioo_subset_Icc_self hτ)⟩
    rw [this.deriv_eq]
    simp [deriv_const']
  -- deriv (u x) is continuous
  have hcont_deriv : Continuous (fun s => deriv (u x) s) := by
    have : ContDiff ℝ ∞ (fun s : ℝ => fderiv ℝ (Function.uncurry u) (x, s) ((0 : E' n), (1 : ℝ))) :=
      ((hu.smooth.fderiv_right le_rfl).clm_apply contDiff_const).comp
        (contDiff_const.prodMk contDiff_id)
    rw [show (fun s => deriv (u x) s) =
        fun s => fderiv ℝ (Function.uncurry u) (x, s) ((0 : E' n), (1 : ℝ)) from
        funext fun s => deriv_eq_fderiv_apply hu x s]
    exact this.continuous
  -- The zero set of a continuous function is closed; it contains Ioo 0 (t+1),
  -- hence it contains closure(Ioo 0 (t+1)) = Icc 0 (t+1) ∋ t.
  have hclosed : IsClosed {s | deriv (u x) s = 0} :=
    isClosed_eq hcont_deriv continuous_const
  have hIoo_sub : Ioo 0 (t + 1) ⊆ {s | deriv (u x) s = 0} := fun s hs => hderiv_zero s hs
  have ht_mem : t ∈ closure (Ioo (0 : ℝ) (t + 1)) := by
    rw [closure_Ioo (show (0 : ℝ) ≠ t + 1 from by linarith)]
    exact ⟨ht, by linarith⟩
  exact hclosed.closure_subset_iff.mpr hIoo_sub ht_mem

/-- **Mixed partials commute:** `∂_t ∇u(·,t)(x) = ∇(u_t(·,t))(x)`. -/
theorem hasDerivAt_gradient_slice (hu : IsSmoothWaveSolutionND a u) (x : EuclideanSpace ℝ (Fin n))
    (t : ℝ) :
    HasDerivAt (fun s => gradient (fun y => u y s) x) (gradient (fun y => deriv (u y) t) x) t := by
  set U := Function.uncurry u
  -- gradient f x = (toDual ℝ _).symm (fderiv ℝ f x), so suffices to show HasDerivAt for fderiv.
  -- Since (toDual ℝ _).symm is a CLM, if we show HasDerivAt for the fderiv-valued function,
  -- composing with the CLM gives the gradient-valued HasDerivAt.
  set ψ := (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
  -- It suffices to show HasDerivAt for s ↦ fderiv ℝ (fun y => u y s) x
  suffices h : HasDerivAt (fun s => fderiv ℝ (fun y => u y s) x)
      (fderiv ℝ (fun y => deriv (u y) t) x) t by
    have hcomp : HasDerivAt (ψ ∘ fun s => fderiv ℝ (fun y => u y s) x)
        (ψ (fderiv ℝ (fun y => deriv (u y) t) x)) t :=
      ψ.hasFDerivAt.comp_hasDerivAt t h
    -- ψ ∘ fderiv = gradient, so rewrite
    simp only [Function.comp_def, gradient] at hcomp ⊢
    exact hcomp
  -- Basic smoothness facts
  have hU_diff : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, DifferentiableAt ℝ U p :=
    fun p => (hu.smooth.differentiable (by simp)).differentiableAt
  have hDU_smooth : ContDiff ℝ ∞ (fderiv ℝ U) := hu.smooth.fderiv_right le_rfl
  have hDU_diff : DifferentiableAt ℝ (fderiv ℝ U) (x, t) :=
    (hDU_smooth.differentiable (by simp)).differentiableAt
  set inl := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  -- Step 1: fderiv ℝ (fun y => u y s) x = (fderiv ℝ U (x, s)).comp inl
  have hfderiv_slice : ∀ s, fderiv ℝ (fun y => u y s) x = (fderiv ℝ U (x, s)).comp inl := by
    intro s
    have h1 : HasFDerivAt U (fderiv ℝ U (x, s)) (x, s) := (hU_diff (x, s)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => (y, s)) inl x :=
      hasFDerivAt_prodMk_left x s
    have h : HasFDerivAt (U ∘ fun y => (y, s)) ((fderiv ℝ U (x, s)).comp inl) x :=
      h1.comp x h2
    exact h.fderiv
  -- Step 2: HasDerivAt for s ↦ (fderiv ℝ U (x, s)).comp inl
  have hder_DU : HasDerivAt (fun s => fderiv ℝ U (x, s))
      (fderiv ℝ (fderiv ℝ U) (x, t) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))) t :=
    hDU_diff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hder_comp : HasDerivAt (fun s => (fderiv ℝ U (x, s)).comp inl)
      ((fderiv ℝ (fderiv ℝ U) (x, t) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))).comp inl) t := by
    have h := hder_DU.clm_comp (hasDerivAt_const t inl)
    simp only [ContinuousLinearMap.comp_zero, add_zero] at h
    exact h
  -- Step 3: rewrite LHS
  have hder_fderiv : HasDerivAt (fun s => fderiv ℝ (fun y => u y s) x)
      ((fderiv ℝ (fderiv ℝ U) (x, t) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))).comp inl) t := by
    rw [show (fun s => fderiv ℝ (fun y => u y s) x) = (fun s => (fderiv ℝ U (x, s)).comp inl)
        from funext hfderiv_slice]
    exact hder_comp
  -- Step 4: identify the derivative value
  suffices hval : (fderiv ℝ (fderiv ℝ U) (x, t) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))).comp inl
      = fderiv ℝ (fun y => deriv (u y) t) x by
    rw [← hval]; exact hder_fderiv
  -- By ContinuousLinearMap.ext: for all v
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  -- LHS = fderiv² U (x,t) (0,1) (inl v). By symmetry:
  -- fderiv² U (x,t) (0,1) (inl v) = fderiv² U (x,t) (inl v) (0,1)
  have hsymm := (hu.smooth.contDiffAt (x := (x, t))).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)
  rw [hsymm.eq ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) (inl v)]
  -- Now need: fderiv² U (x,t) (inl v) (0,1) = fderiv (fun y => deriv (u y) t) x v
  -- RHS = fderiv (fun y => fderiv U (y,t) (0,1)) x v
  conv_rhs => rw [show (fun y => deriv (u y) t) =
    (fun y => fderiv ℝ U (y, t) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))) from
    funext fun y => deriv_eq_fderiv_apply hu y t]
  -- By chain rule: fderiv (fun y => fderiv U (y,t) (0,1)) x = fderiv (p ↦ fderiv U p (0,1)) (x,t) ∘ inl
  have hG : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      fderiv ℝ U p ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))) (x, t) :=
    ((hDU_smooth.clm_apply contDiff_const).differentiable (by simp)).differentiableAt
  -- We need: fderiv² U (x,t) (inl v) (0,1) = fderiv (fun y => deriv (u y) t) x v
  -- which, after the conv_rhs rw, is:
  -- fderiv² U (x,t) (inl v) (0,1) = fderiv (fun y => fderiv ℝ U (y,t) (0,1)) x v
  -- Use HasFDerivAt.clm_apply to get fderiv of (p ↦ fderiv U p (0,1))
  have hclm : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        fderiv ℝ U p ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)))
      ((fderiv ℝ (fderiv ℝ U) (x, t)).flip ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))) (x, t) := by
    have h := hDU_diff.hasFDerivAt.clm_apply
      (hasFDerivAt_const ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) (x, t))
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using h
  -- Chain rule for fun y => G (y, t), using G = fun p => fderiv U p (0, 1)
  have hcomp : HasFDerivAt
      ((fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        fderiv ℝ U p ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))) ∘
        fun y : EuclideanSpace ℝ (Fin n) => ((y : EuclideanSpace ℝ (Fin n)), t))
      (((fderiv ℝ (fderiv ℝ U) (x, t)).flip ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))).comp inl) x :=
    hclm.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
  -- The composed function is the same as fun y => fderiv ℝ U (y, t) (0, 1)
  have hfderiv_eq : fderiv ℝ (fun y => fderiv ℝ U (y, t) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))) x =
      ((fderiv ℝ (fderiv ℝ U) (x, t)).flip ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))).comp inl :=
    hcomp.fderiv
  rw [hfderiv_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.flip_apply]

/-- **Integration by parts on `ℝⁿ`:** `∫ ⟪∇f, ∇g⟫ = −∫ f Δg` for smooth compactly supported
`f, g`. -/
theorem integral_inner_gradient_eq_neg {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) :
    ∫ x, ⟪gradient f x, gradient g x⟫ = -∫ x, f x * Δ g x := by
  -- Convert to Schwartz maps
  let F : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ := hfc.toSchwartzMap hf
  let G : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ := hgc.toSchwartzMap hg
  -- f = ⇑F and g = ⇑G by definition
  have hFf : f = (F : EuclideanSpace ℝ (Fin n) → ℝ) := rfl
  have hGg : g = (G : EuclideanSpace ℝ (Fin n) → ℝ) := rfl
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  -- Abbreviate line derivative
  let ld (i : Fin n) (H : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) :
    SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ := LineDeriv.lineDerivOp (b i) H
  -- Step 1: ONB expansion of inner product of gradients
  have h_inner : ∀ x, ⟪gradient f x, gradient g x⟫_ℝ =
      ∑ i : Fin n, (ld i F) x * (ld i G) x := by
    intro x
    rw [hFf, hGg, ← b.sum_inner_mul_inner (𝕜 := ℝ) (gradient (F : _ → ℝ) x)
        (gradient (G : _ → ℝ) x)]
    simp only [inner_gradient_left, inner_gradient_right, conj_trivial]
    congr 1
  -- Step 2: Laplacian expansion (use LineDeriv.lineDerivOp directly to avoid ld transparency)
  have h_lap : ∀ x, Δ g x = ∑ i : Fin n,
      (LineDeriv.lineDerivOp (b i) (LineDeriv.lineDerivOp (b i) G)) x := by
    intro x
    rw [hGg, ← SchwartzMap.laplacian_apply G x, SchwartzMap.laplacian_eq_sum b G]
    simp [sum_apply]
  -- Step 3: IBP per direction (use LineDeriv.lineDerivOp directly)
  have h_ibp : ∀ i : Fin n,
      ∫ x, F x * (LineDeriv.lineDerivOp (b i) (LineDeriv.lineDerivOp (b i) G)) x =
      -(∫ x, (LineDeriv.lineDerivOp (b i) F) x * (LineDeriv.lineDerivOp (b i) G) x) :=
    fun i => SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left F
      (LineDeriv.lineDerivOp (b i) G) (b i)
  -- Step 4: Integrability
  have h_int1 : ∀ i : Fin n,
      Integrable (fun x => (LineDeriv.lineDerivOp (b i) F) x *
        (LineDeriv.lineDerivOp (b i) G) x) :=
    fun i => (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ)
      (LineDeriv.lineDerivOp (b i) F) (LineDeriv.lineDerivOp (b i) G)).integrable
  have h_int2 : ∀ i : Fin n,
      Integrable (fun x => F x *
        (LineDeriv.lineDerivOp (b i) (LineDeriv.lineDerivOp (b i) G)) x) :=
    fun i => (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) F
      (LineDeriv.lineDerivOp (b i) (LineDeriv.lineDerivOp (b i) G))).integrable
  -- Assemble
  simp_rw [h_inner, h_lap, hFf]
  rw [MeasureTheory.integral_finsetSum _ (fun i _ => h_int1 i)]
  rw [show (fun x => (F : _ → ℝ) x * ∑ i : Fin n,
      (LineDeriv.lineDerivOp (b i) (LineDeriv.lineDerivOp (b i) G)) x) =
    fun x => ∑ i : Fin n, F x *
      (LineDeriv.lineDerivOp (b i) (LineDeriv.lineDerivOp (b i) G)) x from by
    ext x; simp [Finset.mul_sum]]
  rw [MeasureTheory.integral_finsetSum _ (fun i _ => h_int2 i)]
  simp_rw [h_ibp, Finset.sum_neg_distrib, neg_neg]

-- === Joint continuity helpers ===

/-- `(x, s) ↦ deriv (u x) s` is jointly continuous. -/
private lemma continuous_ut_joint (hu : IsSmoothWaveSolutionND a u) :
    Continuous (fun p : E' n × ℝ => deriv (u p.1) p.2) := by
  rw [show (fun p : E' n × ℝ => deriv (u p.1) p.2) =
      fun p => fderiv ℝ (Function.uncurry u) p ((0 : E' n), (1 : ℝ)) from
    funext fun ⟨x, s⟩ => deriv_eq_fderiv_apply hu x s]
  have h : ContDiff ℝ ∞ (fun x => fderiv ℝ (Function.uncurry u) x ((0 : E' n), (1 : ℝ))) :=
    (hu.smooth.fderiv_right le_rfl).clm_apply contDiff_const
  exact h.continuous

/-- `(x, s) ↦ gradient (fun y => u y s) x` is jointly continuous. -/
private lemma continuous_grad_joint (hu : IsSmoothWaveSolutionND a u) :
    Continuous (fun p : E' n × ℝ => gradient (fun y => u y p.2) p.1) := by
  set U := Function.uncurry u
  set inl := ContinuousLinearMap.inl ℝ (E' n) ℝ
  rw [show (fun p : E' n × ℝ => gradient (fun y => u y p.2) p.1) =
      fun p => (InnerProductSpace.toDual ℝ (E' n)).symm ((fderiv ℝ U p).comp inl) from by
    funext ⟨x, s⟩
    simp only [gradient]
    congr 1
    exact ((hu.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left x s)).fderiv]
  have hDU : ContDiff ℝ ∞ (fderiv ℝ U) := hu.smooth.fderiv_right le_rfl
  exact (InnerProductSpace.toDual ℝ (E' n)).symm.continuous.comp
    (((ContinuousLinearMap.compL ℝ (E' n) (E' n × ℝ) ℝ).flip inl).continuous.comp
      hDU.continuous)

/-- `(x, s) ↦ deriv (fun τ => deriv (u x) τ) s` is jointly continuous. -/
private lemma continuous_utt_joint (hu : IsSmoothWaveSolutionND a u) :
    Continuous (fun p : E' n × ℝ => deriv (fun τ => deriv (u p.1) τ) p.2) := by
  set V : E' n × ℝ → ℝ := fun p =>
    fderiv ℝ (Function.uncurry u) p ((0 : E' n), (1 : ℝ))
  have hV : ContDiff ℝ ∞ V := (hu.smooth.fderiv_right le_rfl).clm_apply contDiff_const
  rw [show (fun p : E' n × ℝ => deriv (fun τ => deriv (u p.1) τ) p.2) =
      fun p => fderiv ℝ V p ((0 : E' n), (1 : ℝ)) from by
    funext ⟨x, s⟩
    rw [show (fun τ => deriv (u x) τ) = fun τ => V (x, τ) from
        funext fun τ => deriv_eq_fderiv_apply hu x τ]
    exact ((hV.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))).deriv]
  have h : ContDiff ℝ ∞ (fun x => fderiv ℝ V x ((0 : E' n), (1 : ℝ))) :=
    (hV.fderiv_right le_rfl).clm_apply contDiff_const
  exact h.continuous

/-- `(x, s) ↦ gradient (fun y => deriv (u y) s) x` is jointly continuous. -/
private lemma continuous_gradt_joint (hu : IsSmoothWaveSolutionND a u) :
    Continuous (fun p : E' n × ℝ => gradient (fun y => deriv (u y) p.2) p.1) := by
  set V : E' n × ℝ → ℝ := fun p =>
    fderiv ℝ (Function.uncurry u) p ((0 : E' n), (1 : ℝ))
  have hV : ContDiff ℝ ∞ V := (hu.smooth.fderiv_right le_rfl).clm_apply contDiff_const
  set inl := ContinuousLinearMap.inl ℝ (E' n) ℝ
  rw [show (fun p : E' n × ℝ => gradient (fun y => deriv (u y) p.2) p.1) =
      fun p => (InnerProductSpace.toDual ℝ (E' n)).symm ((fderiv ℝ V p).comp inl) from by
    funext ⟨x, s⟩
    simp only [gradient]
    congr 1
    rw [show (fun y => deriv (u y) s) = fun y => V (y, s) from
        funext fun y => deriv_eq_fderiv_apply hu y s]
    exact ((hV.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left x s)).fderiv]
  have hDV : ContDiff ℝ ∞ (fderiv ℝ V) := hV.fderiv_right le_rfl
  exact (InnerProductSpace.toDual ℝ (E' n)).symm.continuous.comp
    (((ContinuousLinearMap.compL ℝ (E' n) (E' n × ℝ) ℝ).flip inl).continuous.comp
      hDV.continuous)

/-- **Energy identity:** `E'(t) = 0` for `t > 0`. -/
theorem hasDerivAt_energy (hu : IsSmoothWaveSolutionND a u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (energyND a u) 0 t := by
  -- === SETUP ===
  obtain ⟨R, hR⟩ := hu.finiteSpeed (t + 1)
  set M := max R 0 + 1
  set δ := min (t / 2) 1
  have hδ : 0 < δ := lt_min (by linarith) one_pos
  set s₀ := Metric.ball t δ
  have hs₀ : s₀ ∈ 𝓝 t := Metric.ball_mem_nhds t hδ
  have hs_Icc : ∀ s ∈ s₀, s ∈ Icc 0 (t + 1) := by
    intro s hs; rw [Metric.mem_ball, Real.dist_eq] at hs
    obtain ⟨h1, h2⟩ := abs_lt.mp hs
    exact ⟨by linarith [min_le_left (t / 2) 1], by linarith [min_le_right (t / 2) 1]⟩
  have hs_pos : ∀ s ∈ s₀, 0 < s := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq] at hs
    obtain ⟨h1, _⟩ := abs_lt.mp hs
    linarith [min_le_left (t / 2) 1]
  have hvan : ∀ s ∈ s₀, ∀ x, M < ‖x‖ → u x s = 0 := fun s hs x hx =>
    hR s (hs_Icc s hs) x (lt_of_lt_of_le (show R < M from lt_of_le_of_lt (le_max_left R 0) (by linarith)) hx.le)
  -- Vanishing of deriv and gradient outside ball for s ∈ s₀
  have hvan_deriv : ∀ s ∈ s₀, ∀ x : E' n, M < ‖x‖ → deriv (u x) s = 0 := by
    intro s hs x hxM
    have : (fun τ => u x τ) =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨s₀, Metric.isOpen_ball.mem_nhds hs,
        fun s' hs' => hvan s' hs' x hxM⟩
    rw [this.deriv_eq]; exact deriv_const s (0 : ℝ)
  have hvan_grad : ∀ s ∈ s₀, ∀ x : E' n, M < ‖x‖ →
      gradient (fun y => u y s) x = 0 := by
    intro s hs x hxM
    have : fderiv ℝ (fun y => u y s) x = 0 := by
      have hev : (fun y => u y s) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hxM] with y hy
        exact hvan s hs y hy
      rw [hev.fderiv_eq]; exact (hasFDerivAt_const (0 : ℝ) x).fderiv
    simp [gradient, this, map_zero]
  have hvan_gradt : ∀ s ∈ s₀, ∀ x : E' n, M < ‖x‖ →
      gradient (fun y => deriv (u y) s) x = 0 := by
    intro s hs x hxM
    have : fderiv ℝ (fun y => deriv (u y) s) x = 0 := by
      have hev : (fun y => deriv (u y) s) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hxM] with y hy
        exact hvan_deriv s hs y hy
      rw [hev.fderiv_eq]; exact (hasFDerivAt_const (0 : ℝ) x).fderiv
    simp [gradient, this, map_zero]
  -- === INTEGRAND AND RAW DERIVATIVE (without PDE substitution) ===
  set F : ℝ → E' n → ℝ := fun s x =>
    (deriv (u x) s) ^ 2 + a ^ 2 * ‖gradient (fun y => u y s) x‖ ^ 2
  set F' : ℝ → E' n → ℝ := fun s x =>
    2 * deriv (u x) s * deriv (fun τ => deriv (u x) τ) s +
    a ^ 2 * (⟪gradient (fun y => u y s) x, gradient (fun y => deriv (u y) s) x⟫_ℝ +
             ⟪gradient (fun y => deriv (u y) s) x, gradient (fun y => u y s) x⟫_ℝ)
  -- Continuity of F slices
  have h_grad_slice_cont : ∀ s, Continuous (fun x => gradient (fun y => u y s) x) :=
    fun s => (continuous_grad_joint hu).comp (continuous_id.prodMk continuous_const)
  have hFcont : ∀ s, Continuous (F s) := fun s =>
    ((hu.slice_deriv_contDiff s).continuous.pow 2).add
      (continuous_const.mul ((h_grad_slice_cont s).norm.pow 2))
  -- === POINTWISE HAS_DERIV_AT ===
  have hptw : ∀ᵐ x : E' n ∂volume, ∀ s ∈ s₀, HasDerivAt (F · x) (F' s x) s := by
    refine Filter.Eventually.of_forall fun x s _ => ?_
    have hut_diff : DifferentiableAt ℝ (fun τ => deriv (u x) τ) s := by
      have : ContDiff ℝ ∞ (fun τ : ℝ =>
          fderiv ℝ (Function.uncurry u) (x, τ) ((0 : E' n), (1 : ℝ))) :=
        ((hu.smooth.fderiv_right le_rfl).clm_apply contDiff_const).comp
          (contDiff_const.prodMk contDiff_id)
      rw [show (fun τ => deriv (u x) τ) =
          fun τ => fderiv ℝ (Function.uncurry u) (x, τ) ((0 : E' n), (1 : ℝ)) from
        funext fun τ => deriv_eq_fderiv_apply hu x τ]
      exact (this.differentiable (by simp)).differentiableAt
    have h1 : HasDerivAt (fun τ => (deriv (u x) τ) ^ 2)
        (2 * deriv (u x) s * deriv (fun τ => deriv (u x) τ) s) s := by
      exact (hut_diff.hasDerivAt.pow 2).congr_deriv (by push_cast; ring)
    have h_grad := hasDerivAt_gradient_slice hu x s
    have h2 : HasDerivAt (fun τ => ‖gradient (fun y => u y τ) x‖ ^ 2)
        (⟪gradient (fun y => u y s) x, gradient (fun y => deriv (u y) s) x⟫_ℝ +
         ⟪gradient (fun y => deriv (u y) s) x, gradient (fun y => u y s) x⟫_ℝ) s := by
      have := HasDerivAt.inner (𝕜 := ℝ) h_grad h_grad
      simp_rw [real_inner_self_eq_norm_sq] at this; exact this
    exact h1.add (h2.const_mul _)
  -- === JOINT CONTINUITY OF F' ===
  have hF'_joint : Continuous (fun p : E' n × ℝ => F' p.2 p.1) := by
    show Continuous (fun p : E' n × ℝ =>
      2 * deriv (u p.1) p.2 * deriv (fun τ => deriv (u p.1) τ) p.2 +
      a ^ 2 * (⟪gradient (fun y => u y p.2) p.1, gradient (fun y => deriv (u y) p.2) p.1⟫_ℝ +
               ⟪gradient (fun y => deriv (u y) p.2) p.1, gradient (fun y => u y p.2) p.1⟫_ℝ))
    exact ((continuous_const.mul (continuous_ut_joint hu)).mul (continuous_utt_joint hu)).add
      (continuous_const.mul
        ((continuous_inner.comp ((continuous_grad_joint hu).prodMk (continuous_gradt_joint hu))).add
         (continuous_inner.comp ((continuous_gradt_joint hu).prodMk (continuous_grad_joint hu)))))
  -- === BOUND FROM COMPACTNESS ===
  have hball_Icc : ∀ s ∈ s₀, s ∈ Icc (t - δ) (t + δ) := by
    intro s hs; rw [Metric.mem_ball, Real.dist_eq] at hs
    obtain ⟨h1, h2⟩ := abs_lt.mp hs; exact ⟨by linarith, by linarith⟩
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : E' n) M).prod
    (isCompact_Icc (a := t - δ) (b := t + δ))).exists_bound_of_continuousOn
    hF'_joint.continuousOn
  have h_bound : ∀ᵐ x : E' n ∂volume, ∀ s ∈ s₀, ‖F' s x‖ ≤
      (Metric.closedBall (0 : E' n) M).indicator (fun _ => C) x := by
    refine Filter.Eventually.of_forall fun x s hs => ?_
    by_cases hxM : x ∈ Metric.closedBall (0 : E' n) M
    · rw [indicator_of_mem hxM]
      exact hC (x, s) ⟨hxM, hball_Icc s hs⟩
    · rw [mem_closedBall_zero_iff, not_le] at hxM
      rw [indicator_of_notMem (by rwa [mem_closedBall_zero_iff, not_le])]
      have h1 := hvan_deriv s hs x hxM
      have h2 := hvan_grad s hs x hxM
      have h3 := hvan_gradt s hs x hxM
      simp [F', h1, h2, h3]
  have hbound_int : Integrable ((Metric.closedBall (0 : E' n) M).indicator (fun _ => C)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (hs := (isCompact_closedBall 0 M).measure_lt_top.ne))
  -- === MEASURABILITY ===
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume :=
    Filter.Eventually.of_forall fun s => (hFcont s).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' t) volume :=
    (hF'_joint.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  -- === INTEGRABILITY AT t ===
  have hFint : Integrable (F t) := by
    apply (hFcont t).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (M + 1))
    intro x hx; rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h; push_neg at h
    simp only [Function.mem_support, F] at hx; apply hx
    have hxM : M < ‖x‖ := by linarith
    simp [hvan_deriv t (Metric.mem_ball_self hδ) x hxM,
          hvan_grad t (Metric.mem_ball_self hδ) x hxM]
  -- === APPLY DOMINATED CONVERGENCE ===
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs₀ hF_meas hFint hF'_meas
    h_bound hbound_int hptw
  have hE_eq : energyND a u = fun s => ∫ x, F s x := rfl
  rw [hE_eq]
  suffices h : (∫ x, F' t x) = 0 by rw [← h]; exact key.2
  -- === SHOW INTEGRAL OF F' AT t = 0 VIA PDE + IBP ===
  -- Substitute PDE: deriv (fun τ => deriv (u x) τ) t = a² * Δ(u·t)(x)
  have h_pde : ∀ x, deriv (fun τ => deriv (u x) τ) t = a ^ 2 * Δ (fun y => u y t) x :=
    fun x => (hu.waveEq x t ht).deriv
  -- IBP: ∫ ⟪∇(ut), ∇u⟩ = -∫ ut * Δu
  have h_ibp := integral_inner_gradient_eq_neg (hu.slice_deriv_contDiff t)
    (hu.slice_deriv_hasCompactSupport ht.le) (hu.slice_contDiff t)
    (hu.slice_hasCompactSupport ht.le)
  -- Rewrite F' pointwise using PDE and inner product symmetry
  have h_F'_eq : (fun x => F' t x) = fun x =>
      2 * a ^ 2 * (deriv (u x) t * Δ (fun y => u y t) x +
        ⟪gradient (fun y => deriv (u y) t) x, gradient (fun y => u y t) x⟫_ℝ) := by
    ext x; show F' t x = _; simp only [F']
    rw [h_pde x, real_inner_comm (gradient (fun y => u y t) x)]; ring
  rw [h_F'_eq, integral_const_mul]
  -- After IBP: inner prod integral = -∫ ut * Δu, so the sum is 0
  -- Laplacian continuity via ONB sum formula
  have h_lap_cont : Continuous (Δ (fun y => u y t)) := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    apply continuous_finset_sum
    intro i _
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E' n) ℝ
      ![(stdOrthonormalBasis ℝ (E' n)) i, (stdOrthonormalBasis ℝ (E' n)) i]).continuous.comp
      ((hu.slice_contDiff t).continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))
  have h_gradt_slice_cont : Continuous (fun x => gradient (fun y => deriv (u y) t) x) :=
    (continuous_gradt_joint hu).comp (continuous_id.prodMk continuous_const)
  have h_int_mul : Integrable (fun x => deriv (u x) t * Δ (fun y => u y t) x) :=
    ((hu.slice_deriv_contDiff t).continuous.mul h_lap_cont).integrable_of_hasCompactSupport
      ((hu.slice_deriv_hasCompactSupport ht.le).mul_right)
  have h_int_inner : Integrable (fun x =>
      ⟪gradient (fun y => deriv (u y) t) x, gradient (fun y => u y t) x⟫_ℝ) :=
    (continuous_inner.comp (h_gradt_slice_cont.prodMk
      (h_grad_slice_cont t))).integrable_of_hasCompactSupport (by
        apply (HasCompactSupport.fderiv (𝕜 := ℝ) (hu.slice_deriv_hasCompactSupport ht.le)).mono
        intro x hx
        simp only [Function.mem_support, ne_eq] at hx ⊢
        contrapose! hx; simp [gradient, hx, map_zero])
  rw [integral_add h_int_mul h_int_inner, h_ibp]
  ring

/-- The energy is continuous on `[0, ∞)`. -/
theorem energy_continuousOn (hu : IsSmoothWaveSolutionND a u) :
    ContinuousOn (energyND a u) (Ici 0) := by
  intro t₀ ht₀
  rw [ContinuousWithinAt]
  set F : ℝ → E' n → ℝ := fun s x =>
    (deriv (u x) s) ^ 2 + a ^ 2 * ‖gradient (fun y => u y s) x‖ ^ 2
  show Tendsto (fun s => ∫ x, F s x) (𝓝[Ici 0] t₀) (𝓝 (∫ x, F t₀ x))
  -- Use finiteSpeed(t₀ + 2) so (0, t₀+2) is a neighborhood of every s ∈ [0, t₀+1]
  obtain ⟨R, hR⟩ := hu.finiteSpeed (t₀ + 2)
  set M := max R 0 + 1
  -- Joint continuity of F
  have hF_joint : Continuous (fun p : E' n × ℝ => F p.2 p.1) :=
    ((continuous_ut_joint hu).pow 2).add
      (continuous_const.mul ((continuous_grad_joint hu).norm.pow 2))
  -- Bound from compactness
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : E' n) M).prod
    (isCompact_Icc (a := 0) (b := t₀ + 1))).exists_bound_of_continuousOn
    hF_joint.continuousOn
  have ht₀' : (0 : ℝ) ≤ t₀ := ht₀
  have hNhd : Icc 0 (t₀ + 1) ∈ 𝓝[Ici 0] t₀ := by
    rcases eq_or_lt_of_le ht₀' with rfl | h0
    · exact Icc_mem_nhdsGE (by linarith)
    · exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds h0 (by linarith))
  -- Vanishing of F outside closedBall 0 M for s ∈ [0, t₀+1]
  have hvan : ∀ s ∈ Icc 0 (t₀ + 1), ∀ x : E' n, M < ‖x‖ → F s x = 0 := by
    intro s hs x hxM
    have hxR : R < ‖x‖ := lt_of_lt_of_le (show R < M from lt_of_le_of_lt (le_max_left R 0) (by linarith)) hxM.le
    -- gradient vanishes: u·s is locally zero near x
    have hgrad_zero : gradient (fun y => u y s) x = 0 := by
      have : fderiv ℝ (fun y => u y s) x = 0 := by
        have : (fun y => u y s) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hxM] with y hy
          exact hR s ⟨hs.1, hs.2.trans (by linarith)⟩ y
            (lt_of_lt_of_le (show R < M from lt_of_le_of_lt (le_max_left R 0) (by linarith)) hy.le)
        rw [this.fderiv_eq]; simp
      simp [gradient, this, map_zero]
    -- time derivative vanishes by closure argument:
    -- deriv (u x) s' = 0 on (0, t₀+1) (open interval), then by continuity on [0, t₀+1]
    have hut_zero : deriv (u x) s = 0 := by
      have hcont : Continuous (fun τ => deriv (u x) τ) :=
        (continuous_ut_joint hu).comp (continuous_const.prodMk continuous_id)
      have hzero_Ioo : ∀ τ ∈ Ioo 0 (t₀ + 1), deriv (u x) τ = 0 := by
        intro τ hτ
        have : (fun s' => u x s') =ᶠ[𝓝 τ] 0 :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 (t₀ + 2),
            isOpen_Ioo.mem_nhds ⟨hτ.1, hτ.2.trans (by linarith)⟩,
            fun s' hs' => hR s' ⟨(Ioo_subset_Icc_self hs').1,
              (Ioo_subset_Icc_self hs').2⟩ x hxR⟩
        rw [this.deriv_eq]; simp
      exact (isClosed_eq hcont continuous_const).closure_subset_iff.mpr hzero_Ioo
        (closure_Ioo (show (0 : ℝ) ≠ t₀ + 1 from ne_of_lt (by linarith)) ▸ hs)
    simp [F, hut_zero, hgrad_zero]
  -- Apply tendsto_integral_filter_of_dominated_convergence
  haveI : (𝓝[Ici 0] t₀).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (subset_closure ht₀)
  apply tendsto_integral_filter_of_dominated_convergence
    ((Metric.closedBall (0 : E' n) M).indicator (fun _ => C))
  · -- measurability
    filter_upwards with s
    have h_grad_s : Continuous (fun x => gradient (fun y => u y s) x) :=
      (continuous_grad_joint hu).comp (continuous_id.prodMk continuous_const)
    exact (((hu.slice_deriv_contDiff s).continuous.pow 2).add
      (continuous_const.mul (h_grad_s.norm.pow 2))).aestronglyMeasurable
  · -- bound
    filter_upwards [hNhd] with s hs
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hxM : x ∈ Metric.closedBall (0 : E' n) M
    · rw [indicator_of_mem hxM]; exact hC (x, s) ⟨hxM, hs⟩
    · rw [mem_closedBall_zero_iff, not_le] at hxM
      rw [indicator_of_notMem (by rwa [mem_closedBall_zero_iff, not_le]),
          hvan s hs x hxM]; simp
  · -- bound integrable
    exact (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (hs := (isCompact_closedBall 0 M).measure_lt_top.ne))
  · -- pointwise convergence
    refine Filter.Eventually.of_forall fun x => ?_
    exact (hF_joint.comp (continuous_const.prodMk continuous_id)).continuousWithinAt

/-- **Conservation of energy:** `E(t) = E(0)` for all `t ≥ 0`. -/
theorem energy_eq (hu : IsSmoothWaveSolutionND a u) {t : ℝ} (ht : 0 ≤ t) :
    energyND a u t = energyND a u 0 :=
  Gronwall.eq_of_hasDerivAt_zero hu.energy_continuousOn (fun s hs => hu.hasDerivAt_energy hs) ht

/-- `E(0)` in terms of the initial data `u(·,0) = φ`, `u_t(·,0) = ψ`. -/
theorem energy_zero_eq {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ∀ x, u x 0 = φ x) (hψ : ∀ x, deriv (u x) 0 = ψ x) :
    energyND a u 0 = ∫ x, (ψ x ^ 2 + a ^ 2 * ‖gradient φ x‖ ^ 2) := by
  have hφ' : (fun y => u y 0) = φ := funext hφ
  unfold energyND
  simp_rw [hψ, hφ']

end IsSmoothWaveSolutionND

end Wave
