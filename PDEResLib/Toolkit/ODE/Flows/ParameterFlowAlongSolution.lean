import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PDEResLib.Toolkit.ODE.Flows.GlobalFlowRegularity
import PDEResLib.Toolkit.ODE.Flows.ParameterVariationalEquation

/-!
# Parameter-dependent ODEs along a reference solution: existence, `C¹` dependence and the
# derivative with respect to the parameter

Consider the non-autonomous parameter-dependent initial value problem
`y' = g(y, ε, t)`, `y(0) = y₀`, with `g : E × ℝ × ℝ → E` of class `C¹` on a finite-dimensional
space `E`, and suppose the unperturbed solution `ȳ` (`ε = 0`) exists on a compact interval
`[a, b] ∋ 0`.  We prove (`exists_flow_along_solution`) that for `(y, ε)` in a neighbourhood of
`(y₀, 0)` the solution `Φ_t(y; ε)` exists on all of `[a, b]`, is `C¹` in `(y, ε)` for every `t`,
and that with `M(t) = D_y Φ_t(y₀; 0)`:

* `M(0) = I`, `M' = D₁g(ȳ(t), 0, t) M` (the variational equation), `M(t)` is invertible;
* `∂_ε Φ_t(y₀; ε)|_{ε = 0} = ∫₀ᵗ M(t) M(s)⁻¹ D₂g(ȳ(s), 0, s) ds` (variation of constants).

Uniqueness of the solution is `eq_of_hasDerivAt_Icc`.  The classical **scalar-input form**
`y' = f(y, ε u(t))` is `exists_flow_along_solution_input` (with `D₂g = D₂f(ȳ, 0) u(t)`).

## Method

The problem is made autonomous on the augmented phase space `E × ℝ × ℝ` with the field
`augField g (y, ε, τ) = (g (y, ε, τ), 0, 1)`.  The field is cut off by a smooth bump `χ` equal to
`1` on a large ball containing the reference orbit `{(ȳ t, 0, t) : t ∈ [a, b]}` (only the first
component is multiplied by `χ`, so that `ε` and `τ` still evolve as `ε' = 0`, `τ' = 1`).  The
cut-off field is globally Lipschitz, so it has a global flow `φ`
(`ODEFlow.exists_isGlobalFlow_of_lipschitzWith`), which is `C¹` in space for every time and
satisfies the variational equation (`ODEFlow.IsGlobalFlow`).  Grönwall keeps the orbits of nearby
initial points inside the ball on `[a, b]`, where the cut-off field agrees with `augField g`; there
`Φ_t(y; ε) = (φ_t (y, ε, 0)).1` solves the original equation.  The derivatives `M` and
`z = ∂_ε Φ` are the `E`-components of `Dφ_t(y₀, 0, 0)` applied to `(v, 0, 0)` and `(0, 1, 0)`;
the variational equation of `φ` gives `M' = A M`, `z' = A z + b`, and
`ODE.Variational.eq_fundamental_integral` gives the formula.
-/

open Set Filter Topology Metric intervalIntegral
open scoped NNReal

namespace ODE.ParameterFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The augmented autonomous field and its cut-off -/

/-- The augmented autonomous field `(y, ε, τ) ↦ (g (y, ε, τ), 0, 1)` for `y' = g(y, ε, t)`. -/
def augField (g : E × ℝ × ℝ → E) (p : E × ℝ × ℝ) : E × ℝ × ℝ := (g p, 0, 1)

/-- If `g` is continuously differentiable, then `augField g` is continuously differentiable. -/
theorem contDiff_augField {g : E × ℝ × ℝ → E} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (augField g) :=
  hg.prodMk contDiff_const

/-- The derivative of the augmented field: `D (augField g) p = (Dg p, 0)`. -/
theorem hasFDerivAt_augField {g : E × ℝ × ℝ → E} (hg : Differentiable ℝ g) (p : E × ℝ × ℝ) :
    HasFDerivAt (augField g) ((fderiv ℝ g p).prod 0) p :=
  (hg p).hasFDerivAt.prodMk (hasFDerivAt_const _ _)

/-- The cut-off field `(y, ε, τ) ↦ (χ(y, ε, τ) • g (y, ε, τ), 0, 1)`. -/
def cutoffField (g : E × ℝ × ℝ → E) (χ : E × ℝ × ℝ → ℝ) (p : E × ℝ × ℝ) : E × ℝ × ℝ :=
  (χ p • g p, 0, 1)

/-- The cut-off vector field is `C¹`. -/
theorem contDiff_cutoffField {g : E × ℝ × ℝ → E} {χ : E × ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hχ : ContDiff ℝ 1 χ) : ContDiff ℝ 1 (cutoffField g χ) :=
  (hχ.smul hg).prodMk contDiff_const

/-- Where the cutoff equals `1`, the cut-off field is the augmented field. -/
theorem cutoffField_eq_augField {g : E × ℝ × ℝ → E} {χ : E × ℝ × ℝ → ℝ} {p : E × ℝ × ℝ}
    (h : χ p = 1) : cutoffField g χ p = augField g p := by
  simp [cutoffField, augField, h]

/-- A `C¹` function with compact support is globally Lipschitz. -/
theorem exists_lipschitzWith_of_hasCompactSupport {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {h : E → G} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) :
    ∃ K : ℝ≥0, LipschitzWith K h :=
  hh.lipschitzWith_of_hasCompactSupport hc one_ne_zero

/-- The cut-off field is globally Lipschitz when `χ` is `C¹` with compact support. -/
theorem exists_lipschitzWith_cutoffField {g : E × ℝ × ℝ → E}
    {χ : E × ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) :
    ∃ K : ℝ≥0, LipschitzWith K (cutoffField g χ) := by
  have hc : HasCompactSupport fun p ↦ χ p • g p := hχc.smul_right
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc (hχ.smul hg) one_ne_zero
  exact ⟨max K 0, hK.prodMk (LipschitzWith.const ((0 : ℝ), (1 : ℝ)))⟩

/-! ### Flows of the cut-off field -/

section Flow

variable {g : E × ℝ × ℝ → E} {χ : E × ℝ × ℝ → ℝ} {φ : ℝ → E × ℝ × ℝ → E × ℝ × ℝ}

/-- Along the flow of the cut-off field, `ε` is constant and `τ` advances at unit speed:
`(φ_t x).2 = (x.2.1, x.2.2 + t)`. -/
theorem IsGlobalFlow.snd_apply (hφ : ODEFlow.IsGlobalFlow (cutoffField g χ) φ) (t : ℝ)
    (x : E × ℝ × ℝ) : (φ t x).2 = (x.2.1, x.2.2 + t) := by
  have hd : ∀ s, HasDerivAt (fun s ↦ (φ s x).2 - ((x.2.1 : ℝ), x.2.2 + s)) 0 s := by
    intro s
    have h1 : HasDerivAt (fun s ↦ (φ s x).2) ((cutoffField g χ (φ s x)).2) s :=
      (ContinuousLinearMap.snd ℝ E (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s (hφ.hasDerivAt s x)
    have h2 : HasDerivAt (fun s : ℝ ↦ ((x.2.1 : ℝ), x.2.2 + s)) ((0 : ℝ), (1 : ℝ)) s :=
      (hasDerivAt_const s x.2.1).prodMk ((hasDerivAt_id s).const_add x.2.2)
    exact (h1.sub h2).congr_deriv (by simp [cutoffField])
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  rw [hφ.init, add_zero, Prod.mk.eta, sub_self] at hconst
  exact sub_eq_zero.mp hconst

/-- The first component of the flow solves `y' = χ • g`. -/
theorem IsGlobalFlow.hasDerivAt_fst (hφ : ODEFlow.IsGlobalFlow (cutoffField g χ) φ) (t : ℝ)
    (x : E × ℝ × ℝ) : HasDerivAt (fun s ↦ (φ s x).1) (χ (φ t x) • g (φ t x)) t :=
  (ContinuousLinearMap.fst ℝ E (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hφ.hasDerivAt t x)

end Flow

/-! ### Uniqueness for `y' = g(y, ε, t)` -/

/-- **Uniqueness on `[a, b]`** for `y' = g(y, ε, t)` with `g` of class `C¹`: two solutions with the
same value at `0 ∈ (a, b)` agree on `[a, b]`. -/
theorem eq_of_hasDerivAt_Icc [FiniteDimensional ℝ E] {g : E × ℝ × ℝ → E} (hg : ContDiff ℝ 1 g)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) {ε : ℝ} {ψ₁ ψ₂ : ℝ → E}
    (h₁ : ∀ t ∈ Icc a b, HasDerivAt ψ₁ (g (ψ₁ t, ε, t)) t)
    (h₂ : ∀ t ∈ Icc a b, HasDerivAt ψ₂ (g (ψ₂ t, ε, t)) t) (h0 : ψ₁ 0 = ψ₂ 0) :
    ∀ t ∈ Icc a b, ψ₁ t = ψ₂ t := by
  intro t ht
  set c₁ : ℝ → E × ℝ × ℝ := fun t ↦ (ψ₁ t, ε, t) with hc₁
  set c₂ : ℝ → E × ℝ × ℝ := fun t ↦ (ψ₂ t, ε, t) with hc₂
  have hd : ∀ (ψ : ℝ → E), (∀ t ∈ Icc a b, HasDerivAt ψ (g (ψ t, ε, t)) t) →
      ∀ t ∈ Ioo a b, HasDerivAt (fun t ↦ ((ψ t, ε, t) : E × ℝ × ℝ))
        (augField g (ψ t, ε, t)) t := fun ψ hψ t ht ↦
    (hψ t (Ioo_subset_Icc_self ht)).prodMk ((hasDerivAt_const t ε).prodMk (hasDerivAt_id t))
  have hc : ∀ (ψ : ℝ → E), (∀ t ∈ Icc a b, HasDerivAt ψ (g (ψ t, ε, t)) t) →
      ContinuousOn (fun t ↦ ((ψ t, ε, t) : E × ℝ × ℝ)) (Icc a b) := fun ψ hψ t ht ↦
    ((hψ t ht).continuousAt.prodMk (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have h := LocallyLipschitzODE.eqOn_Icc_of_contDiff_two_sided (contDiff_augField hg)
    (show (0 : ℝ) ∈ Ioo a b from ⟨ha, hb⟩) (hc ψ₁ h₁) (hd ψ₁ h₁) (hc ψ₂ h₂) (hd ψ₂ h₂)
    (by simp [h0]) ht
  exact congrArg Prod.fst h

/-! ### Variation of constants in evolution-operator form -/

section Variational

variable [FiniteDimensional ℝ E]

/-- The inverse of the fundamental solution is continuous. -/
theorem continuous_inverse_fundamental {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {M : ℝ → E →L[ℝ] E} (hM : ∀ t, HasDerivAt M ((A t).comp (M t)) t) (hM0 : M 0 = 1) :
    Continuous fun s ↦ Ring.inverse (M s) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hMc : Continuous M := continuous_iff_continuousAt.mpr fun s ↦ (hM s).continuousAt
  refine continuous_iff_continuousAt.mpr fun s ↦ ?_
  have h1 := NormedRing.inverse_continuousAt
    (ODE.Variational.isUnit_fundamental hA hM hM0 s).unit
  fun_prop

/-- **Variation of constants, evolution-operator form**: if `z' = A(t) z + b(t)`, `z(0) = 0`, and
`M' = A(t) M`, `M(0) = 1`, then `z(t) = ∫₀ᵗ M(t) M(s)⁻¹ b(s) ds`. -/
theorem eq_integral_evolution {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {b : ℝ → E}
    (hb : Continuous b) {M : ℝ → E →L[ℝ] E} (hM : ∀ t, HasDerivAt M ((A t).comp (M t)) t)
    (hM0 : M 0 = 1) {z : ℝ → E} (hz : ∀ t, HasDerivAt z (A t (z t) + b t) t) (hz0 : z 0 = 0)
    (t : ℝ) : z t = ∫ s in (0:ℝ)..t, (M t * Ring.inverse (M s)) (b s) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [ODE.Variational.eq_fundamental_integral hA hb hM hM0 hz hz0 t]
  have hint : Continuous fun s ↦ Ring.inverse (M s) (b s) :=
    (continuous_inverse_fundamental hA hM hM0).clm_apply hb
  rw [← (M t).intervalIntegral_comp_comm (hint.intervalIntegrable 0 t)]
  rfl

end Variational

/-! ### The flow near a reference solution -/

section Main

variable [FiniteDimensional ℝ E]

/-- **A global flow which follows the augmented field near a reference solution**: if `ȳ` solves
`ȳ' = g(ȳ, 0, t)` on `[a, b]`, then a cut-off of `augField g` has a global flow whose orbits from
points near `(y₀, 0, 0)` solve the equation of `augField g` on `[a, b]`. -/
private theorem exists_isGlobalFlow_along_solution {g : E × ℝ × ℝ → E} (hg : ContDiff ℝ 1 g)
    {ybar : ℝ → E} {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hybar : ∀ t ∈ Icc a b, HasDerivAt ybar (g (ybar t, 0, t)) t) :
    ∃ r > 0, ∃ χ : E × ℝ × ℝ → ℝ, ContDiff ℝ 1 χ ∧ ∃ φ : ℝ → E × ℝ × ℝ → E × ℝ × ℝ,
      ODEFlow.IsGlobalFlow (cutoffField g χ) φ ∧
      (∀ t ∈ Icc a b, φ t (ybar 0, 0, 0) = (ybar t, 0, t)) ∧
      (∀ t ∈ Icc a b, cutoffField g χ =ᶠ[𝓝 (ybar t, 0, t)] augField g) ∧
      ∀ x ∈ ball ((ybar 0, 0, 0) : E × ℝ × ℝ) r, ∀ t ∈ Icc a b, χ (φ t x) = 1 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set c : ℝ → E × ℝ × ℝ := fun t ↦ (ybar t, 0, t)
  have hcc : ContinuousOn c (Icc a b) := fun t ht ↦ ((hybar t ht).continuousAt.prodMk
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hcc
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 ⟨ha.le, hb.le⟩)
  let χ : ContDiffBump (0 : E × ℝ × ℝ) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hχ1 (p : E × ℝ × ℝ) (hp : ‖p‖ ≤ R + 1) : χ p = 1 :=
    χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hp)
  obtain ⟨K, hK⟩ := exists_lipschitzWith_cutoffField hg χ.contDiff χ.hasCompactSupport
  obtain ⟨φ, hφ⟩ := ODEFlow.exists_isGlobalFlow_of_lipschitzWith hK
  have hφc : ∀ t ∈ Icc a b, φ t (ybar 0, 0, 0) = c t :=
    LocallyLipschitzODE.eqOn_Icc_of_contDiff_two_sided (contDiff_cutoffField hg χ.contDiff)
      ⟨ha, hb⟩ (hφ.continuous_orbit _).continuousOn (fun t _ ↦ hφ.hasDerivAt t _) hcc
      (fun t ht ↦ by
        have ht' := Ioo_subset_Icc_self ht
        rw [cutoffField_eq_augField (hχ1 _ ((hR t ht').trans (by linarith)))]
        exact (hybar t ht').prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)))
      (hφ.init _)
  refine ⟨Real.exp (-(K * max (-a) b)), Real.exp_pos _, χ, χ.contDiff, φ, hφ, hφc,
    fun t ht ↦ ?_, fun x hx t ht ↦ hχ1 _ ?_⟩
  · filter_upwards [continuous_norm.continuousAt.eventually_lt_const
      ((hR t ht).trans_lt (lt_add_one R))] with q hq using cutoffField_eq_augField (hχ1 q hq.le)
  · -- Grönwall: nearby orbits stay within distance `1` of the reference orbit
    have h2 : |t| ≤ max (-a) b := abs_le.2
      ⟨by linarith [ht.1, le_max_left (-a) b], ht.2.trans (le_max_right _ _)⟩
    have h3 : dist (φ t x) (c t) ≤ 1 := by
      rw [← hφc t ht]
      calc _ ≤ dist x (ybar 0, 0, 0) * Real.exp (K * |t|) := hφ.dist_le_of_lipschitzWith hK _ _ t
        _ ≤ Real.exp (-(K * max (-a) b)) * Real.exp (K * max (-a) b) := by
            gcongr
            exact (mem_ball.1 hx).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [dist_eq_norm] at h3
    linarith [norm_le_norm_add_norm_sub' (φ t x) (c t), hR t ht]

/-- **The variational equations of an augmented flow**: let `φ` be the flow of a `C¹` field `F` on
`E × ℝ × ℝ` which fixes the parameter and moves the time at unit speed. Along the orbit of
`(y₀, 0, 0)` the derivative `M` in the first variable solves `M' = D₁F₁ M`, `M(0) = 1`, and the
derivative in the parameter is given by the variation of constants formula. -/
private theorem IsGlobalFlow.exists_variational {F : E × ℝ × ℝ → E × ℝ × ℝ} (hF : ContDiff ℝ 1 F)
    {φ : ℝ → E × ℝ × ℝ → E × ℝ × ℝ} (hφ : ODEFlow.IsGlobalFlow F φ)
    (hsnd : ∀ t x, (φ t x).2 = (x.2.1, x.2.2 + t)) (y₀ : E) :
    ∃ M : ℝ → E →L[ℝ] E, M 0 = 1 ∧ (∀ t, HasFDerivAt (fun y ↦ (φ t (y, 0, 0)).1) (M t) y₀) ∧
      (∀ t, HasDerivAt M (((ContinuousLinearMap.fst ℝ E (ℝ × ℝ)).comp
        ((fderiv ℝ F (φ t (y₀, 0, 0))).comp (.inl ℝ E (ℝ × ℝ)))).comp (M t)) t) ∧
      (∀ t, IsUnit (M t)) ∧
      ∀ t, HasDerivAt (fun ε ↦ (φ t (y₀, ε, 0)).1) (∫ s in (0 : ℝ)..t,
        (M t * Ring.inverse (M s)) (fderiv ℝ F (φ s (y₀, 0, 0)) (0, 1, 0)).1) 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set L : ℝ → (E × ℝ × ℝ) →L[ℝ] (E × ℝ × ℝ) := fun t ↦ fderiv ℝ (φ t) (y₀, 0, 0)
  have hL (t) : HasDerivAt L ((fderiv ℝ F (φ t (y₀, 0, 0))).comp (L t)) t :=
    hφ.hasDerivAt_fderiv hF t _
  have hL0 : L 0 = .id ℝ _ := hφ.fderiv_zero _
  have hφd (t) : HasFDerivAt (φ t) (L t) (y₀, 0, 0) :=
    ((hφ.contDiff hF t).differentiable one_ne_zero _).hasFDerivAt
  have hL2 (t) (v : E × ℝ × ℝ) : (L t v).2 = v.2 := by
    have h : HasFDerivAt (fun x ↦ (φ t x).2) (.snd ℝ E (ℝ × ℝ)) (y₀, 0, 0) := by
      have h' : (fun x ↦ (φ t x).2) = fun x : E × ℝ × ℝ ↦ x.2 + ((0 : ℝ), t) := by
        funext x
        rw [hsnd]
        ext <;> simp
      rw [h']
      exact hasFDerivAt_snd.add_const _
    exact congrArg (fun L ↦ L v) ((hφd t).snd.unique h)
  have hDF : Continuous fun t ↦ fderiv ℝ F (φ t (y₀, 0, 0)) :=
    (hF.continuous_fderiv one_ne_zero).comp (hφ.continuous_orbit _)
  set M : ℝ → E →L[ℝ] E := fun t ↦ (ContinuousLinearMap.fst ℝ E (ℝ × ℝ)).comp
    ((L t).comp (.inl ℝ E (ℝ × ℝ)))
  set A : ℝ → E →L[ℝ] E := fun t ↦ (ContinuousLinearMap.fst ℝ E (ℝ × ℝ)).comp
    ((fderiv ℝ F (φ t (y₀, 0, 0))).comp (.inl ℝ E (ℝ × ℝ)))
  have hA : Continuous A := continuous_const.clm_comp (hDF.clm_comp continuous_const)
  have hM0 : M 0 = 1 := by
    ext v
    change (L 0 (v, 0, 0)).1 = v
    rw [hL0]
    rfl
  have hM (t) : HasDerivAt M ((A t).comp (M t)) t := by
    refine ((ContinuousLinearMap.compL ℝ E _ E (.fst ℝ E (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t
      ((hL t).clm_comp (hasDerivAt_const t (.inl ℝ E (ℝ × ℝ))))).congr_deriv ?_
    ext v
    have h : L t (v, 0, 0) = (M t v, 0, 0) := Prod.ext rfl (hL2 t _)
    rw [ContinuousLinearMap.comp_zero, add_zero]
    exact congrArg (fun q ↦ (fderiv ℝ F (φ t (y₀, 0, 0)) q).1) h
  have hz (t) : HasDerivAt (fun t ↦ (L t (0, 1, 0)).1)
      (A t (L t (0, 1, 0)).1 + (fderiv ℝ F (φ t (y₀, 0, 0)) (0, 1, 0)).1) t := by
    refine ((ContinuousLinearMap.fst ℝ E (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
      ((hL t).clm_apply (hasDerivAt_const t ((0 : E), (1 : ℝ), (0 : ℝ))))).congr_deriv ?_
    have h : L t (0, 1, 0) = ((L t (0, 1, 0)).1, 0, 0) + (0, 1, 0) :=
      Prod.ext (by simp) (by simp [hL2])
    conv_lhs => simp only [map_zero, add_zero, ContinuousLinearMap.comp_apply]
    refine (congrArg (fun q ↦ (fderiv ℝ F (φ t (y₀, 0, 0)) q).1) h).trans ?_
    rw [map_add]
    rfl
  refine ⟨M, hM0, fun t ↦ ((hφd t).comp y₀ (hasFDerivAt_prodMk_left y₀ ((0 : ℝ), (0 : ℝ)))).fst,
    hM, ODE.Variational.isUnit_fundamental hA hM hM0, fun t ↦ ?_⟩
  rw [← eq_integral_evolution hA (hDF.clm_apply continuous_const).fst hM hM0 hz
    (by rw [hL0]; rfl) t]
  exact (hφd t).fst.comp_hasDerivAt (f := fun ε : ℝ ↦ (y₀, ε, (0 : ℝ))) 0
    ((hasDerivAt_const 0 y₀).prodMk ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)))

/-- **Existence, `C¹` dependence and the parameter derivative of the flow along a reference
solution.**  Let `g : E × ℝ × ℝ → E` be `C¹` and let `ȳ` solve `ȳ' = g(ȳ, 0, t)`, `ȳ 0 = y₀` on
`[a, b] ∋ 0`.  Then there are `r > 0` and a family `Φ_t(y; ε)` such that for `y ∈ B(y₀, r)`,
`|ε| < r`: `Φ_0(y; ε) = y` and `∂_t Φ_t(y; ε) = g(Φ_t(y; ε), ε, t)` on `[a, b]`; every `Φ_t` is
`C¹` in `(y, ε)`; `Φ_t(y₀; 0) = ȳ t`; and for `M(t) = D_y Φ_t(y₀; 0)`:
`M(0) = I`, `M' = D₁g(ȳ(t), 0, t) M` on `(a, b)`, `M(t)` is invertible, and
`∂_ε Φ_t(y₀; ε)|_{ε=0} = ∫₀ᵗ M(t) M(s)⁻¹ D₂g(ȳ(s), 0, s) ds` on `[a, b]`. -/
theorem exists_flow_along_solution {g : E × ℝ × ℝ → E} (hg : ContDiff ℝ 1 g)
    {y₀ : E} {ybar : ℝ → E} {a b : ℝ} (ha : a < 0) (hb : 0 < b) (hybar0 : ybar 0 = y₀)
    (hybar : ∀ t ∈ Icc a b, HasDerivAt ybar (g (ybar t, 0, t)) t) :
    ∃ r > 0, ∃ Φ : ℝ → E → ℝ → E,
      (∀ y ∈ ball y₀ r, ∀ ε ∈ Ioo (-r) r, Φ 0 y ε = y ∧
        ∀ t ∈ Icc a b, HasDerivAt (fun t ↦ Φ t y ε) (g (Φ t y ε, ε, t)) t) ∧
      (∀ t, ContDiff ℝ 1 fun p : E × ℝ ↦ Φ t p.1 p.2) ∧
      (∀ t ∈ Icc a b, Φ t y₀ 0 = ybar t) ∧
      ∀ M : ℝ → E →L[ℝ] E, (∀ t ∈ Icc a b, HasFDerivAt (fun y ↦ Φ t y 0) (M t) y₀) →
        M 0 = 1 ∧
        (∀ t ∈ Ioo a b, HasDerivAt M
          (((fderiv ℝ g (ybar t, 0, t)).comp (ContinuousLinearMap.inl ℝ E (ℝ × ℝ))).comp (M t)) t) ∧
        (∀ t ∈ Icc a b, IsUnit (M t)) ∧
        ∀ t ∈ Icc a b, HasDerivAt (fun ε ↦ Φ t y₀ ε)
          (∫ s in (0:ℝ)..t, (M t * Ring.inverse (M s)) (fderiv ℝ g (ybar s, 0, s) (0, 1, 0)))
          0 := by
  have h0ab : (0 : ℝ) ∈ Icc a b := ⟨ha.le, hb.le⟩
  subst hybar0
  obtain ⟨r, hr, χ, hχ, φ, hφ, href, hnear, hχ1⟩ :=
    exists_isGlobalFlow_along_solution hg ha hb hybar
  have hF := contDiff_cutoffField hg hχ
  have hsnd := fun t x ↦ IsGlobalFlow.snd_apply hφ t x
  refine ⟨r, hr, fun t y ε ↦ (φ t (y, ε, 0)).1, fun y hy ε hε ↦
      ⟨congrArg Prod.fst (hφ.init _), fun t ht ↦ ?_⟩, fun t ↦ ((hφ.contDiff hF t).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).fst,
    fun t ht ↦ congrArg Prod.fst (href t ht), fun M hM ↦ ?_⟩
  · have h := IsGlobalFlow.hasDerivAt_fst hφ t (y, ε, 0)
    rw [hχ1 (y, ε, 0) (by
      rw [mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, sub_zero, dist_self]
      exact max_lt hy (max_lt (abs_lt.2 hε) hr)) t ht, one_smul] at h
    exact h.congr_deriv (congrArg g (Prod.ext rfl (by rw [hsnd, zero_add])))
  obtain ⟨N, hN0, hN, hN', hNu, hNε⟩ := IsGlobalFlow.exists_variational hF hφ hsnd (ybar 0)
  have hMN : ∀ t ∈ Icc a b, M t = N t := fun t ht ↦ (hM t ht).unique (hN t)
  -- on `[a, b]` the coefficients are those of `g` along `ybar`
  have hDF : ∀ t ∈ Icc a b, fderiv ℝ (cutoffField g χ) (φ t (ybar 0, 0, 0)) =
      (fderiv ℝ g (ybar t, 0, t)).prod 0 := fun t ht ↦ by
    rw [href t ht, (hnear t ht).fderiv_eq,
      (hasFDerivAt_augField (hg.differentiable one_ne_zero) _).fderiv]
  refine ⟨(hMN 0 h0ab).trans hN0, fun t ht ↦ ?_, fun t ht ↦ hMN t ht ▸ hNu t, fun t ht ↦ ?_⟩
  · have h := (hN' t).congr_of_eventuallyEq
      (eventually_of_mem (Icc_mem_nhds ht.1 ht.2) hMN)
    rw [hDF t (Ioo_subset_Icc_self ht), ← hMN t (Ioo_subset_Icc_self ht)] at h
    exact h
  · refine (hNε t).congr_deriv (intervalIntegral.integral_congr fun s hs ↦ ?_)
    have hs' := uIcc_subset_Icc h0ab ht hs
    rw [hDF s hs', hMN t ht, hMN s hs']
    rfl

end Main

/-! ### The scalar-input form `y' = f(y, ε u(t))` -/

section Input

variable {f : E × ℝ → E} {u : ℝ → ℝ}

/-- The field of `y' = f(y, ε u(t))` in the form `g(y, ε, t)`. -/
def inputField (f : E × ℝ → E) (u : ℝ → ℝ) (p : E × ℝ × ℝ) : E := f (p.1, p.2.1 * u p.2.2)

/-- The vector field with input is `C¹`. -/
theorem contDiff_inputField (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (inputField f u) :=
  hf.comp (contDiff_fst.prodMk
    ((contDiff_fst.comp contDiff_snd).mul (hu.comp (contDiff_snd.comp contDiff_snd))))

/-- `D₁ (inputField f u) (y, 0, t) = D₁ f (y, 0)`. -/
theorem fderiv_inputField_comp_inl (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 1 u) (y : E) (t : ℝ) :
    (fderiv ℝ (inputField f u) (y, 0, t)).comp (ContinuousLinearMap.inl ℝ E (ℝ × ℝ)) =
      (fderiv ℝ f (y, 0)).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
  have hg := contDiff_inputField hf hu
  have h1 : HasFDerivAt (fun v : E ↦ inputField f u (v, 0, t))
      ((fderiv ℝ (inputField f u) (y, 0, t)).comp (ContinuousLinearMap.inl ℝ E (ℝ × ℝ))) y :=
    (hg.differentiable one_ne_zero _).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y ((0:ℝ), t))
  have h2 : HasFDerivAt (fun v : E ↦ inputField f u (v, 0, t))
      ((fderiv ℝ f (y, 0)).comp (ContinuousLinearMap.inl ℝ E ℝ)) y := by
    have : (fun v : E ↦ inputField f u (v, 0, t)) = fun v ↦ f (v, 0) := by
      funext v; simp [inputField]
    rw [this]
    exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y (0:ℝ))
  exact h1.unique h2

/-- `D₂ (inputField f u) (y, 0, t) · 1 = D₂ f (y, 0) · u(t)`. -/
theorem fderiv_inputField_apply (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 1 u) (y : E) (t : ℝ) :
    fderiv ℝ (inputField f u) (y, 0, t) (0, 1, 0) = fderiv ℝ f (y, 0) (0, u t) := by
  have hg := contDiff_inputField hf hu
  have h1 : HasDerivAt (fun ε : ℝ ↦ inputField f u (y, ε, t))
      (fderiv ℝ (inputField f u) (y, 0, t) (0, 1, 0)) 0 :=
    (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_const 0 y).prodMk ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 t)))
  have h2 : HasDerivAt (fun ε : ℝ ↦ inputField f u (y, ε, t)) (fderiv ℝ f (y, 0) (0, u t)) 0 := by
    have : (fun ε : ℝ ↦ inputField f u (y, ε, t)) = fun ε ↦ f (y, ε * u t) := by
      funext ε; simp [inputField]
    rw [this]
    have h := (hf.differentiable one_ne_zero (y, 0 * u t)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_const (0:ℝ) y).prodMk ((hasDerivAt_id (0:ℝ)).mul_const (u t)))
    simp only [zero_mul, one_mul] at h
    exact h
  exact h1.unique h2

variable [FiniteDimensional ℝ E]

/-- **Uniqueness on `[a, b]`** for `y' = f(y, ε u(t))`. -/
theorem eq_of_hasDerivAt_Icc_input (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 1 u) {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) {ε : ℝ} {ψ₁ ψ₂ : ℝ → E}
    (h₁ : ∀ t ∈ Icc a b, HasDerivAt ψ₁ (f (ψ₁ t, ε * u t)) t)
    (h₂ : ∀ t ∈ Icc a b, HasDerivAt ψ₂ (f (ψ₂ t, ε * u t)) t) (h0 : ψ₁ 0 = ψ₂ 0) :
    ∀ t ∈ Icc a b, ψ₁ t = ψ₂ t :=
  eq_of_hasDerivAt_Icc (contDiff_inputField hf hu) ha hb (ε := ε) h₁ h₂ h0

/-- **The flow of `y' = f(y, ε u(t))` along a reference solution and its parameter derivative**:
the specialisation of `exists_flow_along_solution` to `g(y, ε, t) = f(y, ε u(t))`, with
`A(t) = D₁f(ȳ(t), 0)` and `D₂g(ȳ(s), 0, s) = D₂f(ȳ(s), 0) u(s)`. -/
theorem exists_flow_along_solution_input (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 1 u)
    {y₀ : E} {ybar : ℝ → E} {a b : ℝ} (ha : a < 0) (hb : 0 < b) (hybar0 : ybar 0 = y₀)
    (hybar : ∀ t ∈ Icc a b, HasDerivAt ybar (f (ybar t, 0)) t) :
    ∃ r > 0, ∃ Φ : ℝ → E → ℝ → E,
      (∀ y ∈ ball y₀ r, ∀ ε ∈ Ioo (-r) r, Φ 0 y ε = y ∧
        ∀ t ∈ Icc a b, HasDerivAt (fun t ↦ Φ t y ε) (f (Φ t y ε, ε * u t)) t) ∧
      (∀ t, ContDiff ℝ 1 fun p : E × ℝ ↦ Φ t p.1 p.2) ∧
      (∀ t ∈ Icc a b, Φ t y₀ 0 = ybar t) ∧
      ∀ M : ℝ → E →L[ℝ] E, (∀ t ∈ Icc a b, HasFDerivAt (fun y ↦ Φ t y 0) (M t) y₀) →
        M 0 = 1 ∧
        (∀ t ∈ Ioo a b, HasDerivAt M
          (((fderiv ℝ f (ybar t, 0)).comp (ContinuousLinearMap.inl ℝ E ℝ)).comp (M t)) t) ∧
        (∀ t ∈ Icc a b, IsUnit (M t)) ∧
        ∀ t ∈ Icc a b, HasDerivAt (fun ε ↦ Φ t y₀ ε)
          (∫ s in (0:ℝ)..t, (M t * Ring.inverse (M s)) (fderiv ℝ f (ybar s, 0) (0, u s))) 0 := by
  have hg := contDiff_inputField hf hu
  have hybar' : ∀ t ∈ Icc a b, HasDerivAt ybar (inputField f u (ybar t, 0, t)) t := fun t ht ↦ by
    simpa [inputField] using hybar t ht
  obtain ⟨r, hr, Φ, h1, h2, h3, h4⟩ := exists_flow_along_solution hg ha hb hybar0 hybar'
  refine ⟨r, hr, Φ, fun y hy ε hε ↦ ⟨(h1 y hy ε hε).1, fun t ht ↦ (h1 y hy ε hε).2 t ht⟩,
    h2, h3, fun M hM ↦ ?_⟩
  obtain ⟨hM0, hMvar, hMunit, hform⟩ := h4 M hM
  refine ⟨hM0, fun t ht ↦ ?_, hMunit, fun t ht ↦ ?_⟩
  · have := hMvar t ht
    rwa [fderiv_inputField_comp_inl hf hu] at this
  · have := hform t ht
    simp only [fderiv_inputField_apply hf hu] at this
    exact this

end Input

end ODE.ParameterFlow
