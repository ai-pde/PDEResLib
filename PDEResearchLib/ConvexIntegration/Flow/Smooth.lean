import PDEResearchLib.Toolkit.ODE.Flows.FlowBox

/-!
# `C^∞` regularity of global flows of smooth fields

For a `C^{k+1}` field `F` on a finite-dimensional space with global flow `φ`
(`ODEFlow.IsGlobalFlow F φ`), the map `(x, t) ↦ φ t x` is jointly `C^{k+1}`
(`ODEFlow.IsGlobalFlow.contDiff_uncurry_nat`); for a `C^∞` field it is `C^∞`
(`ODEFlow.IsGlobalFlow.contDiff_uncurry_smooth`).

The base case `k = 0` is the joint `C¹` regularity of the `PDE` library
(`IsGlobalFlow.contDiffAt_uncurry`). The induction step bootstraps through the **variational
system** `G (x, A) = (F x, DF(x) ∘ A)` on `E × (E →L[ℝ] E)`, whose global flow is
`(x, A) ↦ (φ t x, Dφ_t(x) ∘ A)` (`IsGlobalFlow.hasDerivAt_fderiv`): by the induction hypothesis
`(x, t) ↦ Dφ_t(x)` is `C^{k+1}`, hence so is the joint derivative
`(v, τ) ↦ Dφ_t(x) v + τ F(φ t x)` of the flow.
-/

open Set Filter Topology

namespace ODEFlow.IsGlobalFlow

/-- The joint derivative of a global flow of a `C¹` field. -/
theorem fderiv_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} {φ : ℝ → E → E} (hφ : IsGlobalFlow F φ)
    (hF : ContDiff ℝ 1 F) (p : E × ℝ) :
    fderiv ℝ (fun p : E × ℝ => φ p.2 p.1) p
      = (fderiv ℝ (φ p.2) p.1).comp (ContinuousLinearMap.fst ℝ E ℝ)
        + (ContinuousLinearMap.snd ℝ E ℝ).smulRight (F (φ p.2 p.1)) := by
  set Φ : E × ℝ → E := fun p => φ p.2 p.1 with hΦ
  have hd : DifferentiableAt ℝ Φ p :=
    (hφ.contDiffAt_uncurry hF p.1 p.2).differentiableAt one_ne_zero
  -- the partial derivative in `x`
  have hx : (fderiv ℝ Φ p).comp (ContinuousLinearMap.inl ℝ E ℝ) = fderiv ℝ (φ p.2) p.1 := by
    have h := hd.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)
    exact (h.fderiv).symm.trans (by rfl)
  -- the partial derivative in `t`
  have ht : fderiv ℝ Φ p ((0 : E), (1 : ℝ)) = F (φ p.2 p.1) := by
    have h1 : HasDerivAt (fun s : ℝ => ((p.1, s) : E × ℝ)) ((0 : E), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have h := hd.hasFDerivAt.comp_hasDerivAt p.2 h1
    exact h.unique (hφ.hasDerivAt p.2 p.1)
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = ContinuousLinearMap.inl ℝ E ℝ v.1 + v.2 • ((0 : E), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, ← ContinuousLinearMap.comp_apply, hx, ht]
  simp

/-- **Joint `C^{k+1}` regularity of the global flow of a `C^{k+1}` field.** -/
theorem contDiff_uncurry_nat (k : ℕ) :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {F : E → E} {φ : ℝ → E → E}, IsGlobalFlow F φ → ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) F →
        ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) fun p : E × ℝ => φ p.2 p.1 := by
  induction k with
  | zero =>
    intro E _ _ _ F φ hφ hF
    have hF1 : ContDiff ℝ 1 F := by simpa using hF
    have : ContDiff ℝ 1 fun p : E × ℝ => φ p.2 p.1 :=
      contDiff_iff_contDiffAt.2 fun p => hφ.contDiffAt_uncurry hF1 p.1 p.2
    simpa using this
  | succ k ih =>
    intro E _ _ _ F φ hφ hF
    have hk1 : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ((k + 1 + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.le_succ _
    have hF' : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) F := hF.of_le hk1
    have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))
    have hΦ := ih hφ hF'
    -- the variational system
    set G : E × (E →L[ℝ] E) → E × (E →L[ℝ] E) :=
      fun q => (F q.1, (fderiv ℝ F q.1).comp q.2) with hG
    have hDF : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fderiv ℝ F) :=
      hF.fderiv_right (by push_cast; exact le_rfl)
    have hGc : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) G :=
      (hF'.comp contDiff_fst).prodMk ((hDF.comp contDiff_fst).clm_comp contDiff_snd)
    set ψ : ℝ → E × (E →L[ℝ] E) → E × (E →L[ℝ] E) :=
      fun t q => (φ t q.1, (fderiv ℝ (φ t) q.1).comp q.2) with hψ
    have hψf : IsGlobalFlow G ψ := by
      refine ⟨fun q => ?_, fun t q => ?_⟩
      · simp [hψ, hφ.init, hφ.fderiv_zero]
      · have h1 := hφ.hasDerivAt t q.1
        have h2 := (hφ.hasDerivAt_fderiv hF1 t q.1).clm_comp (hasDerivAt_const t q.2)
        have h3 := h1.prodMk h2
        refine h3.congr_deriv ?_
        refine Prod.ext rfl ?_
        simp only [ContinuousLinearMap.comp_zero, add_zero, hG, hψ]
        rfl
    have hΨ := ih hψf hGc
    -- `(x, t) ↦ Dφ_t(x)` is `C^{k+1}`
    have hD : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
        fun p : E × ℝ => fderiv ℝ (φ p.2) p.1 := by
      have h := contDiff_snd.comp (hΨ.comp ((contDiff_fst.prodMk contDiff_const).prodMk
        contDiff_snd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
          fun p : E × ℝ => (((p.1, ContinuousLinearMap.id ℝ E) : E × (E →L[ℝ] E)), p.2)))
      convert h using 1
      funext p
      simp [hψ]
    -- conclude
    have e : ((k + 1 + 1 : ℕ) : WithTop ℕ∞) = ((k + 1 : ℕ) : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [e, contDiff_succ_iff_fderiv]
    refine ⟨hΦ.differentiable (by simp), fun h => absurd h (by simp), ?_⟩
    have hL : (fderiv ℝ fun p : E × ℝ => φ p.2 p.1) = fun p =>
        (fderiv ℝ (φ p.2) p.1).comp (ContinuousLinearMap.fst ℝ E ℝ)
          + (ContinuousLinearMap.snd ℝ E ℝ).smulRight (F (φ p.2 p.1)) :=
      funext fun p => hφ.fderiv_uncurry hF1 p
    rw [hL]
    exact (hD.clm_comp contDiff_const).add (contDiff_const.smulRight (hF'.comp hΦ))

/-- **The global flow of a `C^∞` field is jointly `C^∞`.** -/
theorem contDiff_uncurry_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} {φ : ℝ → E → E} (hφ : IsGlobalFlow F φ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) : ContDiff ℝ (⊤ : ℕ∞) fun p : E × ℝ => φ p.2 p.1 := by
  refine contDiff_infty.2 fun k => ?_
  have h := contDiff_uncurry_nat k hφ (hF.of_le (by exact_mod_cast le_top))
  exact h.of_le (by exact_mod_cast Nat.le_succ k)

end ODEFlow.IsGlobalFlow
