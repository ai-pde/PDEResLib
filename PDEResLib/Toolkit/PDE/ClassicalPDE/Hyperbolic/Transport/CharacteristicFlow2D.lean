import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.ODE.Gronwall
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

/-- The derivative of the plane projection `(s, t) ↦ (x, y)(s, t)` at `(s₀, 0)` sends `(1, 0)` to
`γ'(s₀)` and `(0, 1)` to `(a, b)(γ s₀, h s₀)`. -/
theorem IsCharacteristicFlow.fderiv_fst_apply {γ : ℝ → ℝ × ℝ} {h : ℝ → ℝ} {s₀ : ℝ}
    {Φ : ℝ × ℝ → (ℝ × ℝ) × ℝ} (hΦ : E.IsCharacteristicFlow γ h s₀ Φ) :
    fderiv ℝ (fun q ↦ (Φ q).1) (s₀, 0) (1, 0) = deriv γ s₀ ∧
      fderiv ℝ (fun q ↦ (Φ q).1) (s₀, 0) (0, 1) = (E.a (γ s₀) (h s₀), E.b (γ s₀) (h s₀)) := by
  set ψ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (Φ q).1 with hψdef
  have hψ : ContDiffAt ℝ 1 ψ (s₀, 0) := hΦ.contDiffAt.fst
  have hA : HasFDerivAt ψ (fderiv ℝ ψ (s₀, 0)) (s₀, 0) :=
    (hψ.differentiableAt one_ne_zero).hasFDerivAt
  have hΦ₀ : Φ (s₀, 0) = (γ s₀, h s₀) := hΦ.init.self_of_nhds
  constructor
  · have hc : HasDerivAt (fun s : ℝ ↦ (s, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s₀ :=
      (hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ (0 : ℝ))
    have h1 : HasDerivAt (fun s ↦ ψ (s, 0)) (fderiv ℝ ψ (s₀, 0) (1, 0)) s₀ := by
      have := hA.comp_hasDerivAt s₀ hc
      exact this
    have h2 : HasDerivAt γ (fderiv ℝ ψ (s₀, 0) (1, 0)) s₀ := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hΦ.init] with s hs
      simp only [hψdef, hs]
    exact h2.deriv.symm
  · have hc : HasDerivAt (fun t : ℝ ↦ (s₀, t)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) s₀).prodMk (hasDerivAt_id 0)
    have h1 : HasDerivAt (fun t ↦ ψ (s₀, t)) (fderiv ℝ ψ (s₀, 0) (0, 1)) 0 := by
      have := hA.comp_hasDerivAt 0 hc
      exact this
    have h2 : HasDerivAt (fun t ↦ (Φ (s₀, t)).1) (E.charField (Φ (s₀, 0))).1 0 :=
      hΦ.ode.self_of_nhds.fst
    have h3 := h1.unique h2
    rw [h3, hΦ₀]
    rfl

/-- Transversality makes the derivative of the plane projection injective. -/
theorem IsCharacteristicFlow.injective_fderiv_fst {γ : ℝ → ℝ × ℝ} {h : ℝ → ℝ} {s₀ : ℝ}
    (htr : E.transversality γ h s₀ ≠ 0) {Φ : ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (hΦ : E.IsCharacteristicFlow γ h s₀ Φ) :
    Function.Injective (fderiv ℝ (fun q ↦ (Φ q).1) (s₀, 0)) := by
  obtain ⟨h1, h2⟩ := hΦ.fderiv_fst_apply
  set A := fderiv ℝ (fun q ↦ (Φ q).1) (s₀, 0)
  have hlin : ∀ v : ℝ × ℝ, A v =
      v.1 • deriv γ s₀ + v.2 • (E.a (γ s₀) (h s₀), E.b (γ s₀) (h s₀)) := by
    intro v
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, h1, h2]
  refine (injective_iff_map_eq_zero A).mpr fun v hv ↦ ?_
  rw [hlin] at hv
  have e1 : v.1 * (deriv γ s₀).1 + v.2 * E.a (γ s₀) (h s₀) = 0 := by
    have := congrArg Prod.fst hv
    simpa using this
  have e2 : v.1 * (deriv γ s₀).2 + v.2 * E.b (γ s₀) (h s₀) = 0 := by
    have := congrArg Prod.snd hv
    simpa using this
  unfold transversality at htr
  have hv1 : v.1 = 0 := by
    have : v.1 * (E.a (γ s₀) (h s₀) * (deriv γ s₀).2 - E.b (γ s₀) (h s₀) * (deriv γ s₀).1) = 0 := by
      linear_combination E.a (γ s₀) (h s₀) * e2 - E.b (γ s₀) (h s₀) * e1
    exact (mul_eq_zero.mp this).resolve_right htr
  have hv2 : v.2 = 0 := by
    have : v.2 * (E.a (γ s₀) (h s₀) * (deriv γ s₀).2 - E.b (γ s₀) (h s₀) * (deriv γ s₀).1) = 0 := by
      linear_combination (deriv γ s₀).2 * e1 - (deriv γ s₀).1 * e2
    exact (mul_eq_zero.mp this).resolve_right htr
  exact Prod.ext hv1 hv2

/-- Existence half: `u = z ∘ (x,y)⁻¹` is a local `C¹` solution with the data, and moreover the
flow parametrises a neighbourhood of `γ s₀`, on which `u ∘ (x,y) = z`. -/
theorem exists_localSolution_of_flow {γ : ℝ → ℝ × ℝ} {h : ℝ → ℝ} {s₀ : ℝ}
    (htr : E.transversality γ h s₀ ≠ 0) {Φ : ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (hΦ : E.IsCharacteristicFlow γ h s₀ Φ) :
    ∃ u : ℝ × ℝ → ℝ, E.IsLocalC1Solution u (γ s₀) ∧ CauchyDataOnCurve u γ h s₀ ∧
      ∃ χ : ℝ × ℝ → ℝ × ℝ, ContinuousAt χ (γ s₀) ∧ χ (γ s₀) = (s₀, 0) ∧
        (∀ᶠ p in 𝓝 (γ s₀), (Φ (χ p)).1 = p) ∧ ∀ p, u p = (Φ (χ p)).2 := by
  set ψ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (Φ q).1 with hψdef
  have hψ : ContDiffAt ℝ 1 ψ (s₀, 0) := hΦ.contDiffAt.fst
  set A := fderiv ℝ ψ (s₀, 0) with hAdef
  have hA : HasFDerivAt ψ A (s₀, 0) := (hψ.differentiableAt one_ne_zero).hasFDerivAt
  have hinj : Function.Injective A := hΦ.injective_fderiv_fst htr
  let Aeq : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (LinearEquiv.ofInjectiveEndo (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) hinj).toContinuousLinearEquiv
  have hAeq : (Aeq : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = A := ContinuousLinearMap.ext fun v ↦ rfl
  have hA' : HasFDerivAt ψ (Aeq : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (s₀, 0) := by
    rw [hAeq]
    exact hA
  set Ψ := hψ.toOpenPartialHomeomorph ψ hA' one_ne_zero with hΨdef
  have hq₀ : (s₀, (0 : ℝ)) ∈ Ψ.source := hψ.mem_toOpenPartialHomeomorph_source hA' one_ne_zero
  have hΦ₀ : Φ (s₀, 0) = (γ s₀, h s₀) := hΦ.init.self_of_nhds
  have hψ₀ : ψ (s₀, 0) = γ s₀ := by simp only [hψdef, hΦ₀]
  have hp₀ : γ s₀ ∈ Ψ.target := by
    have := hψ.image_mem_toOpenPartialHomeomorph_target hA' one_ne_zero
    rwa [hψ₀] at this
  set χ : ℝ × ℝ → ℝ × ℝ := ⇑Ψ.symm with hχdef
  have hχ : ContDiffAt ℝ 1 χ (γ s₀) := by
    have := hψ.to_localInverse hA' one_ne_zero
    rw [hψ₀] at this
    exact this
  have hχ₀ : χ (γ s₀) = (s₀, 0) := by
    rw [← hψ₀]
    exact Ψ.left_inv hq₀
  set u : ℝ × ℝ → ℝ := fun p ↦ (Φ (χ p)).2 with hudef
  have hu : ContDiffAt ℝ 1 u (γ s₀) := by
    have h1 : ContDiffAt ℝ 1 (fun q ↦ (Φ q).2) (χ (γ s₀)) := by
      rw [hχ₀]
      exact hΦ.contDiffAt.snd
    exact h1.comp (γ s₀) hχ
  -- a good open neighbourhood of `γ s₀`
  have hS : ∀ᶠ p in 𝓝 (γ s₀), p ∈ Ψ.target ∧ ContDiffAt ℝ 1 u p ∧
      HasDerivAt (fun t ↦ Φ ((χ p).1, t)) (E.charField (Φ (χ p))) (χ p).2 := by
    have h1 : ∀ᶠ p in 𝓝 (γ s₀), p ∈ Ψ.target := Ψ.open_target.mem_nhds hp₀
    refine h1.and ((hu.eventually (by simp)).and ?_)
    have := hΦ.ode
    rw [← hχ₀] at this
    exact hχ.continuousAt.eventually this
  obtain ⟨V, hVS, hVo, hp₀V⟩ := mem_nhds_iff.mp hS
  refine ⟨u, ⟨V, hVo, hp₀V, fun p hp ↦ (hVS hp).2.1.contDiffWithinAt, fun p hp ↦ ?_⟩, ?_,
    χ, hχ.continuousAt, hχ₀, ?_, fun p ↦ rfl⟩
  · -- the equation at `p = ψ q`, `q = χ p`
    obtain ⟨hpt, hpu, hode⟩ := hVS hp
    set q := χ p with hqdef
    have hqs : q ∈ Ψ.source := Ψ.map_target hpt
    have hψq : ψ q = p := Ψ.right_inv hpt
    have hΦq : Φ q = (p, u p) := Prod.ext hψq rfl
    have hcf : E.charField (Φ q) = ((E.a p (u p), E.b p (u p)), E.c p (u p)) := by
      rw [hΦq]
      rfl
    have hz : HasDerivAt (fun t ↦ (Φ (q.1, t)).2) (E.c p (u p)) q.2 := by
      have := hode.snd
      rw [hcf] at this
      exact this
    have hxy : HasDerivAt (fun t ↦ ψ (q.1, t)) (E.a p (u p), E.b p (u p)) q.2 := by
      have := hode.fst
      rw [hcf] at this
      exact this
    have hev : ∀ᶠ t in 𝓝 q.2, (Φ (q.1, t)).2 = u (ψ (q.1, t)) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ (q.1, t)) q.2 :=
        (continuous_const.prodMk continuous_id).continuousAt
      have hmem : ∀ᶠ t in 𝓝 q.2, (q.1, t) ∈ Ψ.source :=
        hcont.eventually_mem (Ψ.open_source.mem_nhds hqs)
      filter_upwards [hmem] with t ht
      have : χ (ψ (q.1, t)) = (q.1, t) := Ψ.left_inv ht
      simp only [hudef, this]
    have hdu : DifferentiableAt ℝ u p := hpu.differentiableAt one_ne_zero
    have hdu' : HasFDerivAt u (fderiv ℝ u p) (ψ (q.1, q.2)) := by
      change HasFDerivAt u (fderiv ℝ u p) (ψ q)
      rw [hψq]
      exact hdu.hasFDerivAt
    have hcomp : HasDerivAt (fun t ↦ u (ψ (q.1, t)))
        (fderiv ℝ u p (E.a p (u p), E.b p (u p))) q.2 := by
      have := hdu'.comp_hasDerivAt q.2 hxy
      exact this
    have hkey : E.c p (u p) = fderiv ℝ u p (E.a p (u p), E.b p (u p)) :=
      hz.unique (hcomp.congr_of_eventuallyEq hev)
    unfold IsSolutionAt
    rw [hkey]
    have hab : (E.a p (u p), E.b p (u p)) =
        E.a p (u p) • ((1 : ℝ), (0 : ℝ)) + E.b p (u p) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  · -- Cauchy data
    have hcont : ContinuousAt (fun s : ℝ ↦ (s, (0 : ℝ))) s₀ :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hmem : ∀ᶠ s in 𝓝 s₀, (s, (0 : ℝ)) ∈ Ψ.source :=
      hcont.eventually_mem (Ψ.open_source.mem_nhds hq₀)
    filter_upwards [hmem, hΦ.init] with s hs hi
    have hγs : ψ (s, 0) = γ s := by simp only [hψdef, hi]
    have hχs : χ (ψ (s, 0)) = (s, 0) := Ψ.left_inv hs
    simp only [hudef]
    rw [← hγs, hχs, hi]
  · filter_upwards [Ψ.open_target.mem_nhds hp₀] with p hp
    exact Ψ.right_inv hp

/-! ### Uniqueness along characteristics -/

/-- Uniqueness half: any local `C¹` solution `v` with the data satisfies `v ∘ (x,y) = z` near
`(s₀, 0)`. -/
theorem eq_along_flow_of_flow {γ : ℝ → ℝ × ℝ} {h : ℝ → ℝ} {s₀ : ℝ}
    (hF : ContDiffAt ℝ 1 E.charField (γ s₀, h s₀)) {Φ : ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (hΦ : E.IsCharacteristicFlow γ h s₀ Φ) {v : ℝ × ℝ → ℝ}
    (hv : E.IsLocalC1Solution v (γ s₀)) (hvd : CauchyDataOnCurve v γ h s₀) :
    ∀ᶠ q in 𝓝 (s₀, (0 : ℝ)), v (Φ q).1 = (Φ q).2 := by
  obtain ⟨W, hWo, hp₀W, hvC1, hvPDE⟩ := hv
  set ψ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (Φ q).1 with hψdef
  have hΦ₀ : Φ (s₀, 0) = (γ s₀, h s₀) := hΦ.init.self_of_nhds
  have hψ₀ : ψ (s₀, 0) = γ s₀ := by simp only [hψdef, hΦ₀]
  have hv₀ : v (γ s₀) = h s₀ := hvd.self_of_nhds
  -- a Lipschitz constant for the characteristic field near `(γ s₀, h s₀)`
  obtain ⟨L, T, hT, hLip⟩ := hF.exists_lipschitzOnWith
  -- a bound for the derivative of `v` near `γ s₀`
  have hvW : ContDiffAt ℝ 1 v (γ s₀) := hvC1.contDiffAt (hWo.mem_nhds hp₀W)
  have hfd : ContinuousAt (fderiv ℝ v) (γ s₀) :=
    (hvC1.continuousOn_fderiv_of_isOpen hWo le_rfl).continuousAt (hWo.mem_nhds hp₀W)
  set M : ℝ := ‖fderiv ℝ v (γ s₀)‖ + 1 with hMdef
  have hM : ∀ᶠ p in 𝓝 (γ s₀), ‖fderiv ℝ v p‖ ≤ M :=
    (hfd.norm.eventually_lt_const (lt_add_one _)).mono fun p hp ↦ hp.le
  have hM0 : 0 ≤ M := by positivity
  -- continuity at `(s₀, 0)`
  have hΦc : ContinuousAt Φ (s₀, 0) := hΦ.contDiffAt.continuousAt
  have hψc : ContinuousAt ψ (s₀, 0) := hΦc.fst
  have hvc : ContinuousAt v (ψ (s₀, 0)) := by
    rw [hψ₀]
    exact hvW.continuousAt
  have hvψc : ContinuousAt (fun q ↦ (ψ q, v (ψ q))) (s₀, 0) := hψc.prodMk (hvc.comp hψc)
  -- the good neighbourhood of `(s₀, 0)`
  have hgood : ∀ᶠ q in 𝓝 (s₀, (0 : ℝ)),
      HasDerivAt (fun t ↦ Φ (q.1, t)) (E.charField (Φ q)) q.2 ∧ ψ q ∈ W ∧ Φ q ∈ T ∧
      (ψ q, v (ψ q)) ∈ T ∧ ‖fderiv ℝ v (ψ q)‖ ≤ M ∧
      (Φ (q.1, 0) = (γ q.1, h q.1) ∧ v (γ q.1) = h q.1) := by
    refine hΦ.ode.and (Filter.Eventually.and ?_ (Filter.Eventually.and ?_
      (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))))
    · refine hψc.eventually_mem ?_
      rw [hψ₀]
      exact hWo.mem_nhds hp₀W
    · refine hΦc.eventually_mem ?_
      rw [hΦ₀]
      exact hT
    · refine hvψc.eventually_mem ?_
      simp only [hψ₀, hv₀]
      exact hT
    · have := hM
      rw [← hψ₀] at this
      exact hψc.eventually this
    · exact (continuousAt_fst (p := (s₀, (0 : ℝ)))).eventually (hΦ.init.and hvd)
  obtain ⟨ε, hε, hgood'⟩ := Metric.eventually_nhds_iff.mp hgood
  set K : ℝ := (L : ℝ) * (1 + M) with hKdef
  -- Grönwall along each characteristic
  have key : ∀ s t : ℝ, dist s s₀ < ε → |t| < ε → (Φ (s, t)).2 = v (ψ (s, t)) := by
    intro s t hs ht
    have hq : ∀ t' : ℝ, |t'| < ε → dist (s, t') (s₀, (0 : ℝ)) < ε := by
      intro t' ht'
      rw [Prod.dist_eq]
      refine max_lt hs ?_
      rwa [Real.dist_eq, sub_zero]
    set f : ℝ → ℝ := fun t ↦ (Φ (s, t)).2 - v (ψ (s, t)) with hfdef
    set f' : ℝ → ℝ := fun t ↦ E.c (ψ (s, t)) (Φ (s, t)).2 -
      fderiv ℝ v (ψ (s, t)) (E.a (ψ (s, t)) (Φ (s, t)).2, E.b (ψ (s, t)) (Φ (s, t)).2) with hf'def
    have hderiv : ∀ t' : ℝ, |t'| < ε → HasDerivAt f (f' t') t' := by
      intro t' ht'
      obtain ⟨hode, hW, -, -, -, -⟩ := hgood' (hq t' ht')
      have hz : HasDerivAt (fun t ↦ (Φ (s, t)).2) (E.charField (Φ (s, t'))).2 t' := hode.snd
      have hxy : HasDerivAt (fun t ↦ ψ (s, t)) (E.charField (Φ (s, t'))).1 t' := hode.fst
      have hdv : DifferentiableAt ℝ v (ψ (s, t')) :=
        (hvC1.differentiableOn one_ne_zero).differentiableAt (hWo.mem_nhds hW)
      have hcomp : HasDerivAt (fun t ↦ v (ψ (s, t)))
          (fderiv ℝ v (ψ (s, t')) (E.charField (Φ (s, t'))).1) t' := by
        have := hdv.hasFDerivAt.comp_hasDerivAt t' hxy
        exact this
      have := hz.sub hcomp
      exact this
    have hbound : ∀ t' : ℝ, |t'| < ε → ‖f' t'‖ ≤ K * ‖f t'‖ := by
      intro t' ht'
      obtain ⟨-, hW, hT1, hT2, hMv, -⟩ := hgood' (hq t' ht')
      set P := ψ (s, t') with hPdef
      set z := (Φ (s, t')).2 with hzdef
      set w := v P with hwdef
      have hΦq : Φ (s, t') = (P, z) := rfl
      -- the equation for `v` at `P`
      have hpde : fderiv ℝ v P (E.a P w, E.b P w) = E.c P w := by
        have h1 := hvPDE P hW
        unfold IsSolutionAt at h1
        have hab : (E.a P w, E.b P w) =
            E.a P w • ((1 : ℝ), (0 : ℝ)) + E.b P w • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        rw [hab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        exact h1
      -- Lipschitz estimate for the field between `(P, z)` and `(P, w)`
      have hdist : dist (Φ (s, t')) (P, w) = |z - w| := by
        rw [hΦq, Prod.dist_eq, dist_self, Real.dist_eq]
        exact max_eq_right (abs_nonneg _)
      have hL : dist (E.charField (P, z)) (E.charField (P, w)) ≤ L * |z - w| := by
        have := hLip.dist_le_mul _ hT1 _ hT2
        rwa [hdist, hΦq] at this
      have hc : |E.c P z - E.c P w| ≤ L * |z - w| := by
        refine le_trans ?_ hL
        rw [Prod.dist_eq]
        refine le_trans (le_of_eq ?_) (le_max_right _ _)
        rw [Real.dist_eq]
        rfl
      have hab : ‖(E.a P z, E.b P z) - (E.a P w, E.b P w)‖ ≤ L * |z - w| := by
        refine le_trans ?_ hL
        rw [Prod.dist_eq, ← dist_eq_norm]
        exact le_max_left _ _
      have hf'eq : f' t' = (E.c P z - E.c P w) -
          fderiv ℝ v P ((E.a P z, E.b P z) - (E.a P w, E.b P w)) := by
        simp only [hf'def, map_sub, hpde]
        ring
      have hfeq : f t' = z - w := rfl
      rw [hf'eq, hfeq, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |E.c P z - E.c P w - fderiv ℝ v P ((E.a P z, E.b P z) - (E.a P w, E.b P w))|
          ≤ |E.c P z - E.c P w| + ‖fderiv ℝ v P ((E.a P z, E.b P z) - (E.a P w, E.b P w))‖ := by
            rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
            exact norm_sub_le _ _
        _ ≤ L * |z - w| + ‖fderiv ℝ v P‖ * ‖(E.a P z, E.b P z) - (E.a P w, E.b P w)‖ :=
            add_le_add hc ((fderiv ℝ v P).le_opNorm _)
        _ ≤ L * |z - w| + M * (L * |z - w|) := by
            gcongr
        _ = K * |z - w| := by
            rw [hKdef]
            ring
    have hf0 : f 0 = 0 := by
      obtain ⟨-, -, -, -, -, hi, hvγ⟩ := hgood' (hq 0 (by simpa using hε))
      simp only [hfdef, hψdef, hi, hvγ, sub_self]
    have hzero : ∀ t' : ℝ, |t'| < ε → f t' = 0 := by
      intro t' ht'
      rcases le_or_gt 0 t' with h0 | h0
      · -- forward time
        have hsub : ∀ x ∈ Icc 0 t', |x| < ε := fun x hx ↦ by
          rw [abs_of_nonneg hx.1]
          exact lt_of_le_of_lt hx.2 (by rwa [abs_of_nonneg h0] at ht')
        refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := f) (f' := f')
          (K := K) (a := 0) (b := t') ?_ ?_ hf0 ?_ t' ⟨h0, le_rfl⟩
        · exact fun x hx ↦ (hderiv x (hsub x hx)).continuousAt.continuousWithinAt
        · exact fun x hx ↦ (hderiv x (hsub x (Ico_subset_Icc_self hx))).hasDerivWithinAt
        · exact fun x hx ↦ hbound x (hsub x (Ico_subset_Icc_self hx))
      · -- backward time: apply Grönwall to `x ↦ f (-x)`
        have hsub : ∀ x ∈ Icc 0 (-t'), |(-x)| < ε := fun x hx ↦ by
          rw [abs_neg, abs_of_nonneg hx.1]
          exact lt_of_le_of_lt hx.2 (by rwa [abs_of_neg h0] at ht')
        have hderiv' : ∀ x ∈ Icc 0 (-t'), HasDerivAt (fun x ↦ f (-x)) (f' (-x) * (-1)) x :=
          fun x hx ↦ (hderiv (-x) (hsub x hx)).comp x (hasDerivAt_neg x)
        have := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
          (f := fun x ↦ f (-x)) (f' := fun x ↦ f' (-x) * (-1)) (K := K) (a := 0) (b := -t')
          (fun x hx ↦ (hderiv' x hx).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hderiv' x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
          (by simpa using hf0)
          (fun x hx ↦ by
            rw [norm_mul, norm_neg, norm_one, mul_one]
            exact hbound (-x) (hsub x (Ico_subset_Icc_self hx)))
          (-t') ⟨by linarith, le_rfl⟩
        simpa using this
    exact sub_eq_zero.mp (hzero t ht)
  refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun q hq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq (x := q.2), sub_zero] at hq
  exact (key q.1 q.2 hq.1 hq.2).symm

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
