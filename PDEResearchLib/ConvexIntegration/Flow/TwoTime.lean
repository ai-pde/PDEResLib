import PDEResearchLib.ConvexIntegration.Diffeo.TimeDependent
import PDEResearchLib.Toolkit.ODE.Flows.FlowBox
import PDEResearchLib.Toolkit.Calculus.Differentiation.DeterminantDerivative
import PDEResearchLib.ConvexIntegration.Flow.Smooth
import PDEResearchLib.ConvexIntegration.Operators.DivergenceAlgebra

/-!
# Flows of smooth, periodic, divergence-free time-dependent fields

For a smooth periodic time-dependent field `u : ℝ → 𝕋^d → ℝ^d`, the **two-time flow**
`X s t x` is the position at time `s` of the trajectory of `u` passing through `x` at time `t`:

  `∂ₛ X(s; t, x) = u(s, X(s; t, x))`,   `X(t; t, x) = x`.

`Torus.IsTwoTimeFlow u X` records the properties used by convex-integration schemes with
Lagrangian corrections: joint smoothness in `(s, t, x)`, the cocycle law, periodicity in `x`, the
ODE, and `|det D_x X| = 1` (Liouville, `div u = 0`).

`Torus.exists_isTwoTimeFlow`: after modifying `u` outside a prescribed compact time interval
`[a, b]` (multiplying by a time cutoff, which makes the space-time field globally Lipschitz), such a
flow exists. The proof uses the `PDE` library's ODE theory (global flows of globally Lipschitz
fields, joint `C¹` regularity, the variational equation, Jacobi's formula), with the `C^∞`
regularity obtained by bootstrapping through the variational system.
-/

open MeasureTheory Set Filter Topology ConvexIntegration
open scoped ENNReal ContDiff

namespace Torus

variable {d : ℕ}

/-- `X` is the **two-time flow** of the field `u`. -/
structure IsTwoTimeFlow (u : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (X : ℝ → ℝ → (Fin d → ℝ) → Fin d → ℝ) : Prop where
  /-- `fun p : ℝ × ℝ × (Fin d → ℝ) => X p.1 p.2.1 p.2.2` is smooth. -/
  contDiff : ContDiff ℝ ∞ fun p : ℝ × ℝ × (Fin d → ℝ) => X p.1 p.2.1 p.2.2
  /-- For every `t x`, `X t t x` equals `x`. -/
  self : ∀ t x, X t t x = x
  /-- For every `s r t x`, `X s r (X r t x)` equals `X s t x`. -/
  cocycle : ∀ s r t x, X s r (X r t x) = X s t x
  /-- For every `s t x (m : Fin d → ℤ)`, `X s t (x + latticePt m)` equals `X s t x + latticePt m`.
  -/
  add_latticePt : ∀ s t x (m : Fin d → ℤ), X s t (x + latticePt m) = X s t x + latticePt m
  /-- For every `s t x`, the derivative of `fun s => X s t x` at `s` is `u s (X s t x)`. -/
  hasDerivAt : ∀ s t x, HasDerivAt (fun s => X s t x) (u s (X s t x)) s
  /-- For every `s t x`, the absolute value of `(fderiv ℝ (X s t) x).det` equals one. -/
  abs_det_fderiv : ∀ s t x, |(fderiv ℝ (X s t) x).det| = 1


/-! ### The trace of a derivative is the divergence -/

/-- If `F` is differentiable, then `LinearMap.trace ℝ (Fin d → ℝ) (fderiv ℝ F x : (Fin d → ℝ)
→ₗ[ℝ] Fin d → ℝ)` equals `div F x`. -/
theorem trace_fderiv_eq_div {F : (Fin d → ℝ) → Fin d → ℝ} (hF : Differentiable ℝ F)
    (x : Fin d → ℝ) :
    LinearMap.trace ℝ (Fin d → ℝ) (fderiv ℝ F x : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ) = div F x := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin d))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr, ContinuousLinearMap.coe_coe]
  unfold div pd
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : fderiv ℝ F x = ContinuousLinearMap.pi fun j => fderiv ℝ (fun y => F y j) x :=
    fderiv_pi (φ := fun j y => F y j) fun j => differentiableAt_pi.1 (hF x) j
  rw [h]
  rfl

/-! ### A time cutoff -/

/-- There exists `χ : ℝ → ℝ` such that `χ` is smooth and `χ` has compact support and for every `t
∈ Icc a b`, `χ t` equals one. -/
theorem exists_timeCutoff' (a b : ℝ) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ ∀ t ∈ Icc a b, χ t = 1 := by
  let f : ContDiffBump ((a + b) / 2) := ⟨|b - a| + 1, |b - a| + 2, by positivity, by linarith⟩
  refine ⟨fun t => f t, f.contDiff, f.hasCompactSupport, fun t ht => ?_⟩
  apply f.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  show |t - (a + b) / 2| ≤ |b - a| + 1
  have hab : a ≤ b := ht.1.trans ht.2
  rw [abs_of_nonneg (by linarith : 0 ≤ b - a), abs_le]
  constructor <;> linarith [ht.1, ht.2]

/-! ### The augmented autonomous field -/

/-- The autonomous field `(x, τ) ↦ (ũ(τ, x), 1)` on `ℝ^d × ℝ`. -/
def augField (ũ : ℝ → (Fin d → ℝ) → Fin d → ℝ) (q : (Fin d → ℝ) × ℝ) : (Fin d → ℝ) × ℝ :=
  (ũ q.2 q.1, 1)

variable {ũ : ℝ → (Fin d → ℝ) → Fin d → ℝ}

/-- If `ũ` is smooth and periodic, then `augField ũ` is smooth. -/
theorem contDiff_augField (hũ : IsSmoothPeriodic ũ) : ContDiff ℝ ∞ (augField ũ) :=
  (hũ.contDiff.comp (contDiff_snd.prodMk contDiff_fst)).prodMk contDiff_const

/-- If `ũ` is smooth and periodic, then `augField ũ (q + (latticePt m, 0))` equals `augField ũ q`.
-/
theorem augField_add_latticePt (hũ : IsSmoothPeriodic ũ) (q : (Fin d → ℝ) × ℝ)
    (m : Fin d → ℤ) : augField ũ (q + (latticePt m, 0)) = augField ũ q := by
  simp only [augField, Prod.fst_add, Prod.snd_add, add_zero, hũ.periodic q.2 m q.1]

/-- If `ũ` is smooth and periodic, then the Fréchet derivative of `augField ũ` at `q + (latticePt
m, 0)` equals the Fréchet derivative of `augField ũ` at `q`. -/
theorem fderiv_augField_add_latticePt (hũ : IsSmoothPeriodic ũ) (q : (Fin d → ℝ) × ℝ)
    (m : Fin d → ℤ) : fderiv ℝ (augField ũ) (q + (latticePt m, 0)) = fderiv ℝ (augField ũ) q := by
  have h1 : fderiv ℝ (fun q => augField ũ (q + (latticePt m, 0))) q
      = fderiv ℝ (augField ũ) (q + (latticePt m, 0)) := fderiv_comp_add_right _
  have h2 : (fun q => augField ũ (q + (latticePt m, 0))) = augField ũ :=
    funext fun q => augField_add_latticePt hũ q m
  rw [h2] at h1
  exact h1.symm

/-- The augmented field is globally Lipschitz when `ũ` vanishes near every time outside a compact
set `T`. -/
theorem exists_lipschitzWith_augField (hũ : IsSmoothPeriodic ũ) {T : Set ℝ} (hT : IsCompact T)
    (h0 : ∀ τ ∉ T, ∀ᶠ τ' in 𝓝 τ, ũ τ' = 0) : ∃ K : NNReal, LipschitzWith K (augField ũ) := by
  have hc : ContDiff ℝ ∞ (augField ũ) := contDiff_augField hũ
  have hDc : Continuous (fderiv ℝ (augField ũ)) := hc.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1)).prod hT).exists_bound_of_continuousOn
    hDc.continuousOn
  have hbound : ∀ q, ‖fderiv ℝ (augField ũ) q‖ ≤ max C 0 := by
    intro q
    by_cases hq : q.2 ∈ T
    · have e : q = (fract q.1, q.2) + (latticePt (floor q.1), 0) := by
        ext i
        · simp [fract_add_latticePt_floor]
        · simp
      have key : fderiv ℝ (augField ũ) q = fderiv ℝ (augField ũ) (fract q.1, q.2) := by
        conv_lhs => rw [e]
        exact fderiv_augField_add_latticePt hũ _ _
      rw [key]
      exact (hC (fract q.1, q.2) ⟨cube_subset_Icc (fract_mem_cube q.1), hq⟩).trans
        (le_max_left _ _)
    · have hev : augField ũ =ᶠ[𝓝 q] fun _ => ((0 : Fin d → ℝ), (1 : ℝ)) := by
        have := (continuous_snd.tendsto q).eventually (h0 q.2 hq)
        filter_upwards [this] with q' hq'
        simp only [augField, hq', Pi.zero_apply]
      rw [hev.fderiv_eq]
      simp only [fderiv_const_apply, norm_zero]
      exact le_max_right _ _
  refine ⟨(max C 0).toNNReal, lipschitzWith_of_nnnorm_fderiv_le (hc.differentiable (by simp))
    fun q => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (le_max_right _ _)]
  exact hbound q

/-! ### Properties of the global flow of the augmented field -/

section flow

variable {ψ : ℝ → (Fin d → ℝ) × ℝ → (Fin d → ℝ) × ℝ}

/-- If `ODEFlow.IsGlobalFlow (augField ũ) ψ`, then `(ψ r q).2` equals `q.2 + r`. -/
theorem snd_flow (hψ : ODEFlow.IsGlobalFlow (augField ũ) ψ) (r : ℝ) (q : (Fin d → ℝ) × ℝ) :
    (ψ r q).2 = q.2 + r := by
  have hd : ∀ r, HasDerivAt (fun r => (ψ r q).2 - r) 0 r := fun r => by
    have h1 := (ContinuousLinearMap.snd ℝ (Fin d → ℝ) ℝ).hasFDerivAt.comp_hasDerivAt r
      (hψ.hasDerivAt r q)
    have h2 : HasDerivAt (fun r => (ψ r q).2 - r) ((augField ũ (ψ r q)).2 - 1) r :=
      h1.sub (hasDerivAt_id r)
    simpa [augField] using h2
  have := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) r 0
  simp only [sub_zero, hψ.init] at this
  linarith

/-- If `ũ` is smooth and periodic and `ODEFlow.IsGlobalFlow (augField ũ) ψ`, then `ψ r (q +
(latticePt m, 0))` equals `ψ r q + (latticePt m, 0)`. -/
theorem flow_add_latticePt (hũ : IsSmoothPeriodic ũ) (hψ : ODEFlow.IsGlobalFlow (augField ũ) ψ)
    (r : ℝ) (q : (Fin d → ℝ) × ℝ) (m : Fin d → ℤ) :
    ψ r (q + (latticePt m, 0)) = ψ r q + (latticePt m, 0) := by
  have hF1 : ContDiff ℝ 1 (augField ũ) :=
    (contDiff_augField hũ).of_le (by exact_mod_cast le_top)
  have hy : ∀ r, HasDerivAt (fun r => ψ r q + (latticePt m, 0))
      (augField ũ (ψ r q + (latticePt m, 0))) r := fun r => by
    rw [augField_add_latticePt hũ]; exact (hψ.hasDerivAt r q).add_const _
  have h := LocallyLipschitzODE.eq_of_contDiff_global hF1
    (x := fun r => ψ r (q + (latticePt m, 0))) (fun r => hψ.hasDerivAt r _) hy
    (t₀ := 0) (by simp [hψ.init])
  exact congrFun h r

end flow

/-- **Existence of the two-time flow.** For a smooth periodic divergence-free field `u` and a
compact time interval `[a, b]`, there is a smooth periodic divergence-free field `ũ` agreeing with
`u` on `[a, b]` together with its two-time flow. -/
theorem exists_isTwoTimeFlow {u : ℝ → (Fin d → ℝ) → Fin d → ℝ} (hu : IsSmoothPeriodic u)
    (hdiv : ∀ t x, div (u t) x = 0) (a b : ℝ) :
    ∃ (ũ : ℝ → (Fin d → ℝ) → Fin d → ℝ) (X : ℝ → ℝ → (Fin d → ℝ) → Fin d → ℝ),
      IsSmoothPeriodic ũ ∧ (∀ t x, div (ũ t) x = 0) ∧ (∀ t ∈ Icc a b, ũ t = u t) ∧
        IsTwoTimeFlow ũ X := by
  obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_timeCutoff' a b
  set ũ : ℝ → (Fin d → ℝ) → Fin d → ℝ := fun τ x => χ τ • u τ x with hũdef
  have hũ : IsSmoothPeriodic ũ := (IsSmoothPeriodic.ofTime hχ).smul hu
  have hũdiv : ∀ t x, div (ũ t) x = 0 := by
    intro t x
    have e : ũ t = χ t • u t := rfl
    rw [e, div_const_smul ((hu.contDiff_slice t).differentiable (by simp)) (χ t)]
    simp [hdiv t x]
  have hũeq : ∀ t ∈ Icc a b, ũ t = u t := fun t ht => by
    funext x; simp [hũdef, hχ1 t ht]
  have h0 : ∀ τ ∉ tsupport χ, ∀ᶠ τ' in 𝓝 τ, ũ τ' = 0 := by
    intro τ hτ
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hτ] with τ' hτ'
    funext x
    simp only [hũdef, hτ', Pi.zero_apply, zero_smul]
  obtain ⟨K, hK⟩ := exists_lipschitzWith_augField hũ hχc.isCompact h0
  obtain ⟨ψ, hψ⟩ := ODEFlow.exists_isGlobalFlow_of_lipschitzWith hK
  have hFs := contDiff_augField hũ
  have hF1 : ContDiff ℝ 1 (augField ũ) := hFs.of_le (by exact_mod_cast le_top)
  have hψs := hψ.contDiff_uncurry_smooth hFs
  set X : ℝ → ℝ → (Fin d → ℝ) → Fin d → ℝ := fun s t x => (ψ (s - t) (x, t)).1 with hXdef
  have key : ∀ s t x, ψ (s - t) (x, t) = (X s t x, s) := fun s t x =>
    Prod.ext rfl (by rw [snd_flow hψ]; ring)
  have hXc : ContDiff ℝ ∞ fun p : ℝ × ℝ × (Fin d → ℝ) => X p.1 p.2.1 p.2.2 := by
    have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ × (Fin d → ℝ) =>
        ((((p.2.2, p.2.1) : (Fin d → ℝ) × ℝ)), p.1 - p.2.1) :=
      ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_fst.sub (contDiff_fst.comp contDiff_snd))
    exact contDiff_fst.comp (hψs.comp hg)
  have hself : ∀ t x, X t t x = x := fun t x => by
    simp only [hXdef, sub_self, hψ.init]
  have hcocycle : ∀ s r t x, X s r (X r t x) = X s t x := fun s r t x => by
    show (ψ (s - r) (X r t x, r)).1 = (ψ (s - t) (x, t)).1
    rw [← key r t x, hψ.group hF1]
    congr 2
    ring
  have hper : ∀ s t x (m : Fin d → ℤ), X s t (x + latticePt m) = X s t x + latticePt m := by
    intro s t x m
    show (ψ (s - t) (x + latticePt m, t)).1 = (ψ (s - t) (x, t)).1 + latticePt m
    have e : ((x + latticePt m, t) : (Fin d → ℝ) × ℝ) = (x, t) + (latticePt m, 0) := by simp
    rw [e, flow_add_latticePt hũ hψ]
    rfl
  have hder : ∀ s t x, HasDerivAt (fun s => X s t x) (ũ s (X s t x)) s := by
    intro s t x
    have h1 := (hψ.hasDerivAt (s - t) (x, t)).comp_sub_const s t
    have h2 := (ContinuousLinearMap.fst ℝ (Fin d → ℝ) ℝ).hasFDerivAt.comp_hasDerivAt s h1
    refine h2.congr_deriv ?_
    show (augField ũ (ψ (s - t) (x, t))).1 = _
    rw [key]
    rfl
  -- Liouville
  have hXslice : ∀ s t, ContDiff ℝ ∞ (X s t) := fun s t =>
    hXc.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hXd : ∀ s t, Differentiable ℝ (X s t) := fun s t => (hXslice s t).differentiable (by simp)
  have hinv : ∀ s t y, X s t (X t s y) = y := fun s t y => by rw [hcocycle s t s y, hself]
  have habs : ∀ s t x, |(fderiv ℝ (X s t) x).det| = 1 := by
    intro s t x
    set fstL := ContinuousLinearMap.fst ℝ (Fin d → ℝ) ℝ with hfstL
    set sndL := ContinuousLinearMap.snd ℝ (Fin d → ℝ) ℝ with hsndL
    set inlL := ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ with hinlL
    set M : ℝ → ((Fin d → ℝ) × ℝ) →L[ℝ] ((Fin d → ℝ) × ℝ) := fun r => fderiv ℝ (ψ r) (x, t)
      with hM
    have hψd : ∀ r, DifferentiableAt ℝ (ψ r) (x, t) := fun r =>
      (hψ.contDiff hF1 r).differentiable one_ne_zero _
    have hAeq : ∀ s, fderiv ℝ (X s t) x = fstL.comp ((M (s - t)).comp inlL) := fun s =>
      ((hψd (s - t)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)).fst.fderiv
    have hsnd : ∀ r, sndL.comp ((M r).comp inlL) = 0 := fun r => by
      have hc : HasFDerivAt (fun y => ψ r (y, t)) ((M r).comp inlL) x :=
        (hψd r).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
      have h := hc.snd
      have e : (fun y => (ψ r (y, t)).2) = fun _ => t + r :=
        funext fun y => by rw [snd_flow hψ]
      have h' : HasFDerivAt (fun _ : Fin d → ℝ => t + r) (sndL.comp ((M r).comp inlL)) x := by
        rw [← e]; exact h
      exact h'.unique (hasFDerivAt_const _ _)
    have hMinl : ∀ r, (M r).comp inlL = inlL.comp (fstL.comp ((M r).comp inlL)) := fun r => by
      refine ContinuousLinearMap.ext fun v => Prod.ext rfl ?_
      have := congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ => L v) (hsnd r)
      simpa [hsndL, hinlL] using this
    have hP : ∀ q : (Fin d → ℝ) × ℝ,
        fstL.comp ((fderiv ℝ (augField ũ) q).comp inlL) = fderiv ℝ (ũ q.2) q.1 := by
      rintro ⟨y, τ⟩
      have h1 : HasFDerivAt (augField ũ) (fderiv ℝ (augField ũ) (y, τ)) (y, τ) :=
        (hF1.differentiable one_ne_zero (y, τ)).hasFDerivAt
      have h2 : HasFDerivAt (fun e : Fin d → ℝ => ((e, τ) : (Fin d → ℝ) × ℝ)) inlL y :=
        hasFDerivAt_prodMk_left (𝕜 := ℝ) y τ
      have hc : HasFDerivAt (fun y => augField ũ (y, τ))
          ((fderiv ℝ (augField ũ) (y, τ)).comp inlL) y := by
        have h3 := HasFDerivAt.comp y (g := augField ũ) (f := fun e : Fin d → ℝ => ((e, τ) : (Fin d → ℝ) × ℝ)) h1 h2
        exact h3
      exact hc.fst.fderiv.symm
    have hA' : ∀ s, HasDerivAt (fun s => fderiv ℝ (X s t) x)
        ((fderiv ℝ (ũ s) (X s t x)).comp (fderiv ℝ (X s t) x)) s := by
      intro s
      have hMd := (hψ.hasDerivAt_fderiv hF1 (s - t) (x, t)).comp_sub_const s t
      have h := (hasDerivAt_const s fstL).clm_comp (hMd.clm_comp (hasDerivAt_const s inlL))
      have e : (fun s => fderiv ℝ (X s t) x) = fun s => fstL.comp ((M (s - t)).comp inlL) :=
        funext hAeq
      rw [e]
      refine h.congr_deriv ?_
      rw [hAeq s]
      simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, zero_add, add_zero]
      have e2 : ((fderiv ℝ (augField ũ) (ψ (s - t) (x, t))).comp (M (s - t))).comp inlL
          = (fderiv ℝ (augField ũ) (ψ (s - t) (x, t))).comp ((M (s - t)).comp inlL) := rfl
      rw [e2, hMinl (s - t), key s t x]
      have e3 := hP (X s t x, s)
      simp only at e3
      rw [← e3]
      rfl
    have hu : ∀ s, IsUnit (fderiv ℝ (X s t) x) := by
      intro s
      set C := fderiv ℝ (X t s) (X s t x)
      have h1 : (fderiv ℝ (X s t) x).comp C = ContinuousLinearMap.id ℝ _ := by
        have h := fderiv_comp (X s t x) (hXd s t (X t s (X s t x))) (hXd t s (X s t x))
        have e1 : X s t ∘ X t s = id := funext (hinv s t)
        rw [e1, fderiv_id, hinv t s x] at h
        exact h.symm
      have h2 : C.comp (fderiv ℝ (X s t) x) = ContinuousLinearMap.id ℝ _ := by
        have h := fderiv_comp x (hXd t s (X s t x)) (hXd s t x)
        have e1 : X t s ∘ X s t = id := funext (hinv t s)
        rw [e1, fderiv_id] at h
        exact h.symm
      exact ⟨⟨_, C, by rw [ContinuousLinearMap.mul_def, h1, ContinuousLinearMap.one_def],
        by rw [ContinuousLinearMap.mul_def, h2, ContinuousLinearMap.one_def]⟩, rfl⟩
    have hD : ∀ s, HasDerivAt
        (fun s => LinearMap.det (fderiv ℝ (X s t) x : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ)) 0 s := by
      intro s
      have h := DeterminantCalculus.hasDerivAt_det_comp (hA' s) (hu s)
      refine h.congr_deriv ?_
      set A := fderiv ℝ (X s t) x
      set B := fderiv ℝ (ũ s) (X s t x)
      have htr : LinearMap.trace ℝ (Fin d → ℝ)
          ((Ring.inverse A * B.comp A : (Fin d → ℝ) →L[ℝ] Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] _)
            = 0 := by
        rw [show B.comp A = B * A from rfl, ← mul_assoc, ContinuousLinearMap.toLinearMap_mul,
          LinearMap.trace_mul_comm, ← ContinuousLinearMap.toLinearMap_mul, ← mul_assoc,
          Ring.mul_inverse_cancel _ (hu s), one_mul,
          trace_fderiv_eq_div ((hũ.contDiff_slice s).differentiable (by simp)), hũdiv]
      rw [htr, mul_zero]
    have hconst := is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt)
      (fun s => (hD s).deriv) s t
    have hid : fderiv ℝ (X t t) x = ContinuousLinearMap.id ℝ _ := by
      have e : X t t = id := funext (hself t)
      rw [e, fderiv_id]
    show |LinearMap.det (fderiv ℝ (X s t) x : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ)| = 1
    rw [hconst, hid, ContinuousLinearMap.coe_id, LinearMap.det_id, abs_one]
  exact ⟨ũ, X, hũ, hũdiv, hũeq, hXc, hself, hcocycle, hper, hder, habs⟩

end Torus
