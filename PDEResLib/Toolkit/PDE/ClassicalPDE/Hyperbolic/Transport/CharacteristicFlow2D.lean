import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import PDEResLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Transport.FirstOrderLocalExistence
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The Local Cauchy Theorem via the Characteristic Flow

We prove the local existence–uniqueness theorem for the quasilinear first-order Cauchy problem
`a(x,y,u) u_x + b(x,y,u) u_y = c(x,y,u)`, `u(γ(s)) = h(s)` (the `Prop`
`Characteristics.QuasilinearFirstOrder2D.LocalCauchyFirstOrder2D`) by the method of
characteristics, **given** a `C¹` characteristic flow.

* `charField E : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ` — the characteristic vector field `(a, b, c)`.
* `IsCharacteristicFlow E γ h s₀ Φ` — `Φ (s, t)` is `C¹` at `(s₀, 0)`, solves the characteristic
  ODE `∂ₜ Φ = charField Φ` near `(s₀, 0)` and starts on the initial strip `Φ (s, 0) = (γ s, h s)`.
* `localCauchy_of_flow` — **existence and uniqueness**: with `C¹` coefficients and nonzero
  transversality at `s₀`, any `C¹` characteristic flow yields a local `C¹` solution
  `u = z ∘ (x, y)⁻¹` taking the data (inverse function theorem applied to `(s, t) ↦ (x, y)(s, t)`),
  and every local `C¹` solution with the same data agrees with it near `γ s₀` (Grönwall along
  the characteristics: `w = z − v ∘ (x, y)` satisfies `|∂ₜ w| ≤ K |w|`, `w(s, 0) = 0`).
* `HasC1CharacteristicFlows E` — every `C¹` initial strip admits a `C¹` characteristic flow.
* `localCauchy_of_hasC1CharacteristicFlows` — the local Cauchy theorem
  `E.LocalCauchyFirstOrder2D` follows from `HasC1CharacteristicFlows E`.
* `Characteristics.HasC1LocalFlow F x₀` — a vector field admits a local flow `C¹` in (initial
  point, time); `localCauchy_of_hasC1LocalFlow` derives `E.LocalCauchyFirstOrder2D` from this for
  the characteristic field.

The remaining ingredient — the `C¹` dependence of solutions of a `C¹` autonomous ODE on the
initial point (`HasC1LocalFlow E.charField x₀` for `C¹` coefficients), which Mathlib does not
provide (`Mathlib/Analysis/ODE/` gives Picard–Lindelöf flows that are only Lipschitz in the initial
point) — is supplied by `PDE.Methods.ODEMethods.FlowDifferentiability`
(`Characteristics.hasC1LocalFlow_of_contDiff`, via the variational equation and Grönwall). That
module combines it with `localCauchy_of_hasC1LocalFlow` into the **unconditional** local Cauchy
theorem `Characteristics.QuasilinearFirstOrder2D.localCauchy : E.LocalCauchyFirstOrder2D`.
-/

open Filter Topology Set

namespace Characteristics.QuasilinearFirstOrder2D

variable (E : QuasilinearFirstOrder2D)

/-- The characteristic vector field `q = ((x, y), z) ↦ ((a, b), c)(x, y, z)`. -/
def charField (q : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((E.a q.1 q.2, E.b q.1 q.2), E.c q.1 q.2)

/-- `C¹` coefficients give a `C¹` characteristic field. -/
theorem contDiff_charField (ha : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ E.a q.1 q.2))
    (hb : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ E.b q.1 q.2))
    (hc : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ E.c q.1 q.2)) : ContDiff ℝ 1 E.charField :=
  (ha.prodMk hb).prodMk hc

/-- A **`C¹` characteristic flow** for the initial strip `s ↦ (γ s, h s)` near `s₀`: `Φ (s, t)` is
`C¹` at `(s₀, 0)`, `Φ (s, 0) = (γ s, h s)` for `s` near `s₀`, and `t ↦ Φ (s, t)` solves the
characteristic ODE `Φ' = (a, b, c)(Φ)` for `(s, t)` near `(s₀, 0)`. -/
structure IsCharacteristicFlow (γ : ℝ → ℝ × ℝ) (h : ℝ → ℝ) (s₀ : ℝ)
    (Φ : ℝ × ℝ → (ℝ × ℝ) × ℝ) : Prop where
  /-- `Φ` is `C¹` at `(s₀, 0)`. -/
  contDiffAt : ContDiffAt ℝ 1 Φ (s₀, 0)
  /-- `Φ` starts on the initial strip. -/
  init : ∀ᶠ s in 𝓝 s₀, Φ (s, 0) = (γ s, h s)
  /-- `Φ` solves the characteristic ODE near `(s₀, 0)`. -/
  ode : ∀ᶠ q in 𝓝 (s₀, (0 : ℝ)), HasDerivAt (fun t ↦ Φ (q.1, t)) (E.charField (Φ q)) q.2

/-- Every `C¹` initial strip admits a `C¹` characteristic flow (the `C¹` dependence of ODE
solutions on the initial point, specialised to the characteristic system). -/
def HasC1CharacteristicFlows : Prop :=
  ∀ (γ : ℝ → ℝ × ℝ) (h : ℝ → ℝ) (s₀ : ℝ), ContDiff ℝ 1 γ → ContDiff ℝ 1 h →
    ∃ Φ : ℝ × ℝ → (ℝ × ℝ) × ℝ, E.IsCharacteristicFlow γ h s₀ Φ

variable {E}

/-! ### The plane projection of the flow is a local diffeomorphism -/

/-- The equation at `p` in terms of the characteristic field: `Du(p)(a, b) = c`. -/
private theorem isSolutionAt_iff {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} : E.IsSolutionAt u p ↔
    fderiv ℝ u p (E.charField (p, u p)).1 = (E.charField (p, u p)).2 := by
  have h : (E.charField (p, u p)).1 = E.a p (u p) • ((1 : ℝ), (0 : ℝ)) + E.b p (u p) • (0, 1) := by
    ext <;> simp [charField]
  rw [h, map_add, map_smul, map_smul]
  rfl

/-- The derivative of the plane projection `(s, t) ↦ (x, y)(s, t)` at `(s₀, 0)` sends `(1, 0)` to
`γ'(s₀)` and `(0, 1)` to `(a, b)(γ s₀, h s₀)`. -/
theorem IsCharacteristicFlow.fderiv_fst_apply {γ : ℝ → ℝ × ℝ} {h : ℝ → ℝ} {s₀ : ℝ}
    {Φ : ℝ × ℝ → (ℝ × ℝ) × ℝ} (hΦ : E.IsCharacteristicFlow γ h s₀ Φ) :
    fderiv ℝ (fun q ↦ (Φ q).1) (s₀, 0) (1, 0) = deriv γ s₀ ∧
      fderiv ℝ (fun q ↦ (Φ q).1) (s₀, 0) (0, 1) = (E.a (γ s₀) (h s₀), E.b (γ s₀) (h s₀)) := by
  have hA := (hΦ.contDiffAt.fst.differentiableAt one_ne_zero).hasFDerivAt
  constructor
  · refine ((hA.comp_hasDerivAt s₀ ((hasDerivAt_id s₀).prodMk
      (hasDerivAt_const s₀ 0))).congr_of_eventuallyEq ?_).deriv.symm
    filter_upwards [hΦ.init] with s hs
    simp [hs]
  · have h := (hA.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const 0 s₀).prodMk
      (hasDerivAt_id 0))).unique hΦ.ode.self_of_nhds.fst
    rwa [hΦ.init.self_of_nhds] at h

/-- Transversality makes the derivative of the plane projection injective. -/
theorem IsCharacteristicFlow.injective_fderiv_fst {γ : ℝ → ℝ × ℝ} {h : ℝ → ℝ} {s₀ : ℝ}
    (htr : E.transversality γ h s₀ ≠ 0) {Φ : ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (hΦ : E.IsCharacteristicFlow γ h s₀ Φ) :
    Function.Injective (fderiv ℝ (fun q ↦ (Φ q).1) (s₀, 0)) := by
  obtain ⟨h1, h2⟩ := hΦ.fderiv_fst_apply
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add,
    map_smul, map_smul, h1, h2, Prod.ext_iff] at hv
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
    Prod.snd_zero] at hv
  unfold transversality at htr
  refine Prod.ext (mul_right_cancel₀ htr ?_) (mul_right_cancel₀ htr ?_)
  · simp only [Prod.fst_zero]
    linear_combination E.a (γ s₀) (h s₀) * hv.2 - E.b (γ s₀) (h s₀) * hv.1
  · simp only [Prod.snd_zero]
    linear_combination (deriv γ s₀).2 * hv.1 - (deriv γ s₀).1 * hv.2

/-- Existence half: `u = z ∘ (x,y)⁻¹` is a local `C¹` solution with the data, and moreover the
flow parametrises a neighbourhood of `γ s₀`, on which `u ∘ (x,y) = z`. -/
theorem exists_localSolution_of_flow {γ : ℝ → ℝ × ℝ} {h : ℝ → ℝ} {s₀ : ℝ}
    (htr : E.transversality γ h s₀ ≠ 0) {Φ : ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (hΦ : E.IsCharacteristicFlow γ h s₀ Φ) :
    ∃ u : ℝ × ℝ → ℝ, E.IsLocalC1Solution u (γ s₀) ∧ CauchyDataOnCurve u γ h s₀ ∧
      ∃ χ : ℝ × ℝ → ℝ × ℝ, ContinuousAt χ (γ s₀) ∧ χ (γ s₀) = (s₀, 0) ∧
        (∀ᶠ p in 𝓝 (γ s₀), (Φ (χ p)).1 = p) ∧ ∀ p, u p = (Φ (χ p)).2 := by
  set ψ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (Φ q).1
  have hψ : ContDiffAt ℝ 1 ψ (s₀, 0) := hΦ.contDiffAt.fst
  have hψ₀ : ψ (s₀, 0) = γ s₀ := by simp only [ψ, hΦ.init.self_of_nhds]
  let A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := (LinearEquiv.ofInjectiveEndo
    (fderiv ℝ ψ (s₀, 0) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
    (hΦ.injective_fderiv_fst htr)).toContinuousLinearEquiv
  have hA : HasFDerivAt ψ (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (s₀, 0) :=
    (hψ.differentiableAt one_ne_zero).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  set Ψ := hψ.toOpenPartialHomeomorph ψ hA one_ne_zero
  have hq₀ : (s₀, (0 : ℝ)) ∈ Ψ.source := hψ.mem_toOpenPartialHomeomorph_source hA one_ne_zero
  have hp₀ : ∀ᶠ p in 𝓝 (γ s₀), p ∈ Ψ.target := Ψ.open_target.mem_nhds (hψ₀ ▸ Ψ.map_source hq₀)
  have hinv {q : ℝ × ℝ} (h : q ∈ Ψ.source) : ∀ᶠ t in 𝓝 q.2, Ψ.symm (ψ (q.1, t)) = (q.1, t) :=
    ((Continuous.prodMk_right q.1).continuousAt.eventually_mem (Ψ.open_source.mem_nhds h)).mono
      fun _ ↦ Ψ.left_inv
  have hχ : ContDiffAt ℝ 1 Ψ.symm (γ s₀) := hψ₀ ▸ hψ.to_localInverse hA one_ne_zero
  have hχ₀ : Ψ.symm (γ s₀) = (s₀, 0) := hψ₀ ▸ Ψ.left_inv hq₀
  have hu : ContDiffAt ℝ 1 (fun p ↦ (Φ (Ψ.symm p)).2) (γ s₀) :=
    ContDiffAt.comp (g := fun q ↦ (Φ q).2) _ (hχ₀ ▸ hΦ.contDiffAt.snd) hχ
  obtain ⟨V, hV, hVo, hp₀V⟩ := mem_nhds_iff.1 (hp₀.and ((hu.eventually (by simp)).and
    (hχ.continuousAt.eventually (hχ₀ ▸ hΦ.ode))))
  refine ⟨_, ⟨V, hVo, hp₀V, fun p hp ↦ (hV hp).2.1.contDiffWithinAt, fun p hp ↦ ?_⟩, ?_,
    Ψ.symm, hχ.continuousAt, hχ₀, mem_of_superset hp₀ fun _ ↦ Ψ.right_inv, fun p ↦ rfl⟩
  · -- both sides are the derivative of `t ↦ z (s, t)` at `(s, t) = χ p`
    obtain ⟨hpt, hpu, hode⟩ := hV hp
    have hψp : ψ (Ψ.symm p) = p := Ψ.right_inv hpt
    rw [isSolutionAt_iff, show (p, (Φ (Ψ.symm p)).2) = Φ (Ψ.symm p) from Prod.ext hψp.symm rfl]
    refine HasDerivAt.unique (HasFDerivAt.comp_hasDerivAt_of_eq _
      (hpu.differentiableAt one_ne_zero).hasFDerivAt hode.fst hψp.symm)
      (HasDerivAt.congr_of_eventuallyEq (f := fun t ↦ (Φ ((Ψ.symm p).1, t)).2) hode.snd ?_)
    filter_upwards [hinv (Ψ.map_target hpt)] with t ht
    simp only [Function.comp, ψ] at ht ⊢
    rw [ht]
  · filter_upwards [(Continuous.prodMk_left (0 : ℝ)).continuousAt.eventually_mem
      (Ψ.open_source.mem_nhds hq₀), hΦ.init] with s hs hi
    have h := Ψ.left_inv hs
    change Ψ.symm (Φ (s, 0)).1 = _ at h
    rw [hi] at h
    simp only [h, hi]

/-! ### Uniqueness along characteristics -/

/-- **Linear differential inequalities have unique solutions**, on both sides of the initial time:
if `‖f'‖ ≤ K ‖f‖` on `(a, b)` and `f t₀ = 0` for some `t₀ ∈ (a, b)`, then `f = 0` on `(a, b)`. -/
theorem eq_zero_of_norm_deriv_le_mul_norm_of_mem_Ioo {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f f' : ℝ → F} {K a b t₀ : ℝ} (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hK : ∀ t ∈ Ioo a b, ‖f' t‖ ≤ K * ‖f t‖) (ht₀ : t₀ ∈ Ioo a b) (h0 : f t₀ = 0) :
    ∀ t ∈ Ioo a b, f t = 0 := fun t ht ↦ by
  rcases le_total t₀ t with h | h
  · have hI : Icc t₀ t ⊆ Ioo a b := Icc_subset_Ioo ht₀.1 ht.2
    exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (HasDerivAt.continuousOn fun s hs ↦ hf s (hI hs))
      (fun s hs ↦ (hf s (hI (Ico_subset_Icc_self hs))).hasDerivWithinAt) h0
      (fun s hs ↦ hK s (hI (Ico_subset_Icc_self hs))) t (right_mem_Icc.2 h)
  · have hI {s : ℝ} (hs : s ∈ Icc (-t₀) (-t)) : -s ∈ Ioo a b :=
      Icc_subset_Ioo ht.1 ht₀.2 ⟨le_neg.1 hs.2, neg_le.1 hs.1⟩
    have hg {s : ℝ} (hs : s ∈ Icc (-t₀) (-t)) : HasDerivAt (fun s ↦ f (-s)) (-f' (-s)) s := by
      simpa [Function.comp_def] using (hf _ (hI hs)).scomp s (hasDerivAt_neg s)
    simpa using eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (HasDerivAt.continuousOn fun s hs ↦ hg hs)
      (fun s hs ↦ (hg (Ico_subset_Icc_self hs)).hasDerivWithinAt) (by simpa using h0)
      (fun s hs ↦ by simpa using hK _ (hI (Ico_subset_Icc_self hs))) (-t)
      (right_mem_Icc.2 (neg_le_neg h))

/-- Uniqueness half: any local `C¹` solution `v` with the data satisfies `v ∘ (x,y) = z` near
`(s₀, 0)`. -/
theorem eq_along_flow_of_flow {γ : ℝ → ℝ × ℝ} {h : ℝ → ℝ} {s₀ : ℝ}
    (hF : ContDiffAt ℝ 1 E.charField (γ s₀, h s₀)) {Φ : ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (hΦ : E.IsCharacteristicFlow γ h s₀ Φ) {v : ℝ × ℝ → ℝ}
    (hv : E.IsLocalC1Solution v (γ s₀)) (hvd : CauchyDataOnCurve v γ h s₀) :
    ∀ᶠ q in 𝓝 (s₀, (0 : ℝ)), v (Φ q).1 = (Φ q).2 := by
  obtain ⟨W, hWo, hp₀W, hvC1, hvPDE⟩ := hv
  have hW := hWo.mem_nhds hp₀W
  have hΦ₀ : Φ (s₀, 0) = (γ s₀, h s₀) := hΦ.init.self_of_nhds
  have hv₀ : v (γ s₀) = h s₀ := hvd.self_of_nhds
  -- a Lipschitz constant for the characteristic field and a bound for the derivative of `v`
  obtain ⟨L, T, hT, hLip⟩ := hF.exists_lipschitzOnWith
  have hfd := (hvC1.continuousOn_fderiv_of_isOpen hWo le_rfl).continuousAt hW
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ p in 𝓝 (γ s₀), ‖fderiv ℝ v p‖ ≤ M :=
    ⟨_, by positivity, (hfd.norm.eventually_lt_const (lt_add_one _)).mono fun p hp ↦ hp.le⟩
  have hΦc : Tendsto Φ (𝓝 (s₀, 0)) (𝓝 (γ s₀, h s₀)) := hΦ₀ ▸ hΦ.contDiffAt.continuousAt
  have hvc : Tendsto (fun p ↦ (p, v p)) (𝓝 (γ s₀)) (𝓝 (γ s₀, h s₀)) :=
    tendsto_id.prodMk_nhds (hv₀ ▸ hvC1.continuousOn.continuousAt hW)
  obtain ⟨ε, hε, hgood⟩ := Metric.eventually_nhds_iff.1 (hΦ.ode.and ((hΦc.eventually_mem hT).and
    ((hΦc.fst_nhds.eventually ((hWo.eventually_mem hp₀W).and
      (hM.and (hvc.eventually_mem hT)))).and
      (continuousAt_fst (p := (s₀, (0 : ℝ))) |>.eventually (hΦ.init.and hvd)))))
  refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun ⟨s, t⟩ hq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq (x := t), sub_zero] at hq
  have hgood' {t : ℝ} (ht : |t| < ε) := hgood (y := (s, t)) (by
    rw [Prod.dist_eq, Real.dist_eq (x := t), sub_zero]
    exact max_lt hq.1 ht)
  -- Grönwall along the characteristic, for `f = z - v ∘ (x, y)`
  have hderiv {t : ℝ} (ht : |t| < ε) : HasDerivAt (fun t ↦ (Φ (s, t)).2 - v (Φ (s, t)).1)
      ((E.charField (Φ (s, t))).2 - fderiv ℝ v (Φ (s, t)).1 (E.charField (Φ (s, t))).1) t := by
    obtain ⟨hode, -, ⟨hWt, -⟩, -⟩ := hgood' ht
    have hz : HasDerivAt (fun t ↦ (Φ (s, t)).2) _ t := hode.snd
    exact hz.fun_sub (((hvC1.differentiableOn one_ne_zero).differentiableAt
      (hWo.mem_nhds hWt)).hasFDerivAt.comp_hasDerivAt t hode.fst)
  have hbound {t : ℝ} (ht : |t| < ε) :
      ‖(E.charField (Φ (s, t))).2 - fderiv ℝ v (Φ (s, t)).1 (E.charField (Φ (s, t))).1‖ ≤
        (L * (1 + M)) * ‖(Φ (s, t)).2 - v (Φ (s, t)).1‖ := by
    obtain ⟨-, hT1, ⟨hWt, hMv, hT2⟩, -⟩ := hgood' ht
    have hpde := isSolutionAt_iff.1 (hvPDE _ hWt)
    set P := (Φ (s, t)).1
    set X := E.charField (Φ (s, t)) - E.charField (P, v P)
    have hX : ‖X‖ ≤ L * ‖(Φ (s, t)).2 - v P‖ := by
      refine (hLip.norm_sub_le hT1 hT2).trans_eq ?_
      simp [Prod.norm_def, P]
    calc _ = ‖X.2 - fderiv ℝ v P X.1‖ := by
          simp only [X, Prod.fst_sub, Prod.snd_sub, map_sub, hpde]
          congr 1
          ring
      _ ≤ ‖X‖ + M * ‖X‖ := (norm_sub_le _ _).trans (add_le_add (norm_snd_le X)
          ((fderiv ℝ v P).le_of_opNorm_le_of_le hMv (norm_fst_le X)))
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ 1 + M)]
  obtain ⟨-, -, -, hi, hvγ⟩ := hgood' (t := 0) (by simpa)
  exact (sub_eq_zero.1 (eq_zero_of_norm_deriv_le_mul_norm_of_mem_Ioo (fun t ht ↦ hderiv
    (abs_lt.2 ht)) (fun t ht ↦ hbound (abs_lt.2 ht)) ⟨neg_lt_zero.2 hε, hε⟩ (by simp [hi, hvγ])
    t (abs_lt.1 hq.2))).symm

/-- **Local Cauchy theorem given a `C¹` characteristic flow.** -/
theorem localCauchy_of_flow {γ : ℝ → ℝ × ℝ} {h : ℝ → ℝ} {s₀ : ℝ}
    (hF : ContDiffAt ℝ 1 E.charField (γ s₀, h s₀)) (htr : E.transversality γ h s₀ ≠ 0)
    {Φ : ℝ × ℝ → (ℝ × ℝ) × ℝ} (hΦ : E.IsCharacteristicFlow γ h s₀ Φ) :
    ∃ u : ℝ × ℝ → ℝ, E.IsLocalC1Solution u (γ s₀) ∧ CauchyDataOnCurve u γ h s₀ ∧
      ∀ v : ℝ × ℝ → ℝ, E.IsLocalC1Solution v (γ s₀) → CauchyDataOnCurve v γ h s₀ →
        v =ᶠ[𝓝 (γ s₀)] u := by
  obtain ⟨u, hu, hud, χ, hχc, hχ₀, hχinv, hu_eq⟩ := exists_localSolution_of_flow htr hΦ
  refine ⟨u, hu, hud, fun v hv hvd ↦ ?_⟩
  have h1 : ∀ᶠ p in 𝓝 (γ s₀), v (Φ (χ p)).1 = (Φ (χ p)).2 := by
    have := eq_along_flow_of_flow hF hΦ hv hvd
    rw [← hχ₀] at this
    exact hχc.eventually this
  filter_upwards [h1, hχinv] with p h1 h2
  rw [hu_eq, ← h1, h2]

/-- **Local Cauchy theorem for first-order quasilinear equations**, modulo the existence of `C¹`
characteristic flows. -/
theorem localCauchy_of_hasC1CharacteristicFlows (hflow : E.HasC1CharacteristicFlows) :
    E.LocalCauchyFirstOrder2D := by
  intro γ h s₀ ha hb hc hγ hh htr
  obtain ⟨Φ, hΦ⟩ := hflow γ h s₀ hγ hh
  exact localCauchy_of_flow (E.contDiff_charField ha hb hc).contDiffAt htr hΦ

end Characteristics.QuasilinearFirstOrder2D

/-! ### Reduction to `C¹` local flows of vector fields

The characteristic flow of the strip `s ↦ (γ s, h s)` is `Φ (s, t) = α ((γ s, h s), t)` where `α`
is the local flow of the characteristic field. Hence `HasC1CharacteristicFlows` follows from the
general statement that a vector field admits a local flow which is `C¹` jointly in the initial
point and in time — the classical **`C¹` dependence of ODE solutions on initial data**, which is
the single ingredient not available in Mathlib. -/

namespace Characteristics

/-- The vector field `F` admits, near `x₀`, a local flow `α (x, t)` that is `C¹` at `(x₀, 0)`,
starts at `α (x, 0) = x` and solves `∂ₜ α = F (α)`. -/
def HasC1LocalFlow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (F : X → X) (x₀ : X) :
    Prop :=
  ∃ α : X × ℝ → X, ContDiffAt ℝ 1 α (x₀, 0) ∧ (∀ᶠ x in 𝓝 x₀, α (x, 0) = x) ∧
    ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), HasDerivAt (fun t ↦ α (p.1, t)) (F (α p)) p.2

namespace QuasilinearFirstOrder2D

variable {E : QuasilinearFirstOrder2D}

/-- `C¹` local flows of the characteristic field give `C¹` characteristic flows for every `C¹`
initial strip. -/
theorem hasC1CharacteristicFlows_of_hasC1LocalFlow
    (hflow : ∀ x₀, HasC1LocalFlow E.charField x₀) : E.HasC1CharacteristicFlows := by
  intro γ h s₀ hγ hh
  obtain ⟨α, hα, hinit, hode⟩ := hflow (γ s₀, h s₀)
  have hm : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ ((γ q.1, h q.1), q.2)) (s₀, 0) :=
    (((hγ.comp contDiff_fst).prodMk (hh.comp contDiff_fst)).prodMk contDiff_snd).contDiffAt
  refine ⟨fun q ↦ α ((γ q.1, h q.1), q.2), ?_, ?_, ?_⟩
  · exact hα.comp (s₀, 0) hm
  · have hc : ContinuousAt (fun s ↦ (γ s, h s)) s₀ :=
      (hγ.continuous.prodMk hh.continuous).continuousAt
    exact hc.eventually hinit
  · exact hm.continuousAt.eventually hode

/-- **Local Cauchy theorem for first-order quasilinear equations**, modulo `C¹` dependence of the
characteristic ODE on initial data (`HasC1LocalFlow E.charField x₀` for every `x₀`). -/
theorem localCauchy_of_hasC1LocalFlow (hflow : ∀ x₀, HasC1LocalFlow E.charField x₀) :
    E.LocalCauchyFirstOrder2D :=
  localCauchy_of_hasC1CharacteristicFlows (hasC1CharacteristicFlows_of_hasC1LocalFlow hflow)

end QuasilinearFirstOrder2D

end Characteristics
