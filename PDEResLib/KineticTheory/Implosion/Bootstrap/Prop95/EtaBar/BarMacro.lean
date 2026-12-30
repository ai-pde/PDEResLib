import PDEResLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaBar.BarAux

/-!
# Proposition 9.5, (9.66): the macroscopic energy identity in `X^{2k+2}_{η̄}`

Part of `KineticTheory/Implosion/Bootstrap/All.lean`, used for `boot_bar_deriv_bs`
(`Prop95Bar.lean`). BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981, §9.5.3.

For `W = W₁ + W₂` (`W₂ = A₂(Ŵ₁)`), `W` solves
`∂_sW = L_{E,s}W + K_k(Ŵ₁ − W₁) − (I₁, I₂, −I₂)(F̃_m) − (C̄_s³E_U, C̄_s³E_P, 0)` (the sum of the
`W₁` equation of (9.39) and (9.43a), with `L_{E,s}(W₁ + W₂) = L_{E,s}W₁ + L_{E,s}W₂`,
`LEs_add_bs`), so `d/ds‖W‖²_{X^{2k+2}_{η̄}} = 2⟨∂_sW, W⟩` splits into the four pairings
(`MacroStability.bar_macro_core_bs`).
-/

open MeasureTheory Real Set Finset Metric Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos one_le_bracket)

namespace MacroStability

variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}

/-- **The energy identity of (9.66) for `W = W₁ + W₂`** (BCGJVY §9.5.3): along a solution of
(9.39) on `[0, T)`, at `s ∈ (0, T)`, `d/ds‖W‖²_{X^{2k+2}_{η̄}} = 2⟨∂_sW, W⟩` and
`⟨∂_sW, W⟩ = ⟨L_{E,s}W, W⟩ + ⟨K_k(Ŵ₁ − W₁), W⟩ + ⟨W, (−I₁, −I₂, I₂)(F̃_m)⟩ −
⟨(C̄_s³E_U, C̄_s³E_P, 0), W⟩` (all in `X^{2k+2}_{η̄}`). -/
theorem bar_macro_core_bs (hQ : TransportAdmissible Q B.r) (H : MacroStability B Q Wt P)
    {B' : Background} (hB : B.Sibling B') {ε₀ : ℝ}
    {W1hat W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} {T s : ℝ}
    (hW : IsMacroFamily (etaBar B.r) W1hat) (hsys : H.IsSystemOn B' ε₀ W1hat W1 Fm T)
    (hs : s ∈ Ioo 0 T) :
    HasDerivAt (fun τ ↦ H.X (2 * P.k + 2) (etaBar B.r) (W1 τ + H.A2 W1hat τ) ^ 2)
      (2 * XnInner Wt (2 * P.k + 2) (etaBar B.r) (H.ϖ (2 * P.k + 2) (etaBar B.r))
        (dtW (fun τ ↦ W1 τ + H.A2 W1hat τ) s) (W1 s + H.A2 W1hat s)) s ∧
    XnInner Wt (2 * P.k + 2) (etaBar B.r) (H.ϖ (2 * P.k + 2) (etaBar B.r))
        (dtW (fun τ ↦ W1 τ + H.A2 W1hat τ) s) (W1 s + H.A2 W1hat s) =
      XnInner Wt (2 * P.k + 2) (etaBar B.r) (H.ϖ (2 * P.k + 2) (etaBar B.r))
          (H.LEs B' s (W1 s + H.A2 W1hat s)) (W1 s + H.A2 W1hat s) +
        XnInner Wt (2 * P.k + 2) (etaBar B.r) (H.ϖ (2 * P.k + 2) (etaBar B.r))
          (H.K (W1hat s - W1 s)) (W1 s + H.A2 W1hat s) +
        XnInner Wt (2 * P.k + 2) (etaBar B.r) (H.ϖ (2 * P.k + 2) (etaBar B.r))
          (W1 s + H.A2 W1hat s) (B'.microForcing s (Fm s)) -
        XnInner Wt (2 * P.k + 2) (etaBar B.r) (H.ϖ (2 * P.k + 2) (etaBar B.r))
          (B'.errorMacro s) (W1 s + H.A2 W1hat s) := by
  set η := etaBar B.r with hηdef
  set ϖ := H.ϖ (2 * P.k + 2) η with hϖdef
  have hϖ : 0 ≤ ϖ := (H.ϖ_pos _ _).le
  have e2 : 2 * (P.k + 1) = 2 * P.k + 2 := by ring
  have hrr : B'.r = B.r := by change B'.P.r = B.P.r; rw [hB.1]
  have hs0 : 0 ≤ s := hs.1.le
  have hfam : IsMacroFamily η W1 := by rw [hηdef, ← hrr]; exact hsys.1
  have hloc : IsMacroFamilyLoc η W1 := by rw [hηdef, ← hrr]; exact hsys.2.2.2.2
  have hFm : IsRegularFamily η Fm := by rw [hηdef, ← hrr]; exact hsys.2.1
  have hA2 := H.A2_solves W1hat hW
  have hsum : IsMacroFamilyLoc η (fun τ ↦ W1 τ + H.A2 W1hat τ) := hloc.add_bs hA2.2.1
  set W2 := H.A2 W1hat s with hW2def
  have hW1 : IsMacroRegular η (W1 s) := (hfam.2.1 s).1
  have hW2 : IsMacroRegular η W2 := (hA2.1.2.1 s).1
  have hWs : IsMacroRegular η (W1 s + W2) := Background.isMacroRegular_add_bs hW1 hW2
  -- the derivative
  have hder : HasDerivAt (fun τ ↦ H.X (2 * P.k + 2) η (W1 τ + H.A2 W1hat τ) ^ 2)
      (2 * XnInner Wt (2 * P.k + 2) η ϖ (dtW (fun τ ↦ W1 τ + H.A2 W1hat τ) s)
        (W1 s + W2)) s := by
    have e : (fun τ ↦ H.X (2 * P.k + 2) η (W1 τ + H.A2 W1hat τ) ^ 2) =
        fun τ ↦ XnInner Wt (2 * (P.k + 1)) η ϖ (W1 τ + H.A2 W1hat τ)
          (W1 τ + H.A2 W1hat τ) := by
      funext τ; rw [H.X_sq_bs, e2]
    rw [e]
    have h := hasDerivAt_XnInner_even Wt (P.k + 1) ϖ hsum s
    rw [e2] at h
    exact h
  refine ⟨hder, ?_⟩
  -- the equation
  obtain ⟨hWeq, -⟩ := hsys.2.2.2.1 s hs
  set A : MacroField := H.LEs B' s (W1 s + W2) with hAdef
  set Kf : MacroField := H.K (W1hat s - W1 s) with hKdef
  set Cf : MacroField := B'.microForcing s (Fm s) with hCfdef
  set Df : MacroField := B'.errorMacro s with hDfdef
  have hLEs := H.LEs_add_bs hB hs.1 hW1 hW2
  have hdt : dtW (fun τ ↦ W1 τ + H.A2 W1hat τ) s + Df = (A + Kf) + Cf := by
    funext X
    have h1 := hWeq X
    have h2 := hA2.2.2 s hs.1 X
    have h : deriv (fun τ ↦ W1 τ X + H.A2 W1hat τ X) s = _ := (h1.add h2).deriv
    have hdX : dtW (fun τ ↦ W1 τ + H.A2 W1hat τ) s X =
        deriv (fun τ ↦ W1 τ X + H.A2 W1hat τ X) s := rfl
    have hAX : A X = H.LEs B' s (W1 s) X + H.LEs B' s W2 X := by
      rw [hAdef, hLEs]; rfl
    have hKX : Kf X = H.K (W1hat s) X - H.K (W1 s) X := by
      rw [hKdef, map_sub]; rfl
    simp only [Pi.add_apply, hdX, h, hAX, hKX]
    rw [hW2def]
    abel
  -- regularity of the pieces
  have hAr : IsMacroRegular η A := H.LEs_isMacroRegular_bs hB hs.1 hWs
  have hKr : IsMacroRegular η Kf := (H.K_regular _).1
  have hDr : IsMacroRegular η Df := B.isMacroRegular_errorMacro_bs hB hs0 le_rfl
  have hdtr : IsMacroRegular η (dtW (fun τ ↦ W1 τ + H.A2 W1hat τ) s) :=
    (hsum.isMacroRegular_bs s).2
  have hFms : IsPhaseRegular η (Fm s) := hFm.isPhaseRegular s
  have hCc : ContDiff ℝ ∞ Cf := Background.CrossAux.contDiff_microForcing B Wt hB hs0 hFms
  obtain ⟨Cx, -, hCx⟩ := Background.CrossAux.XnSq_microForcing_le B Q Wt hQ
    (even_two_mul (P.k + 1)) η P.ν ϖ P.ν_pos P.ν_le_one hϖ
  have hCi := (hCx B' hB s hs0 (Fm s) hFms).1
  -- the splitting
  have hAKr : IsMacroRegular η (A + Kf) := Background.isMacroRegular_add_bs hAr hKr
  have s1 := XnInner_add_left_bs Wt (P.k + 1) η hϖ hdtr hDr hWs
  have s2 := XnInner_add_left_gen_bs Wt (P.k + 1) η hϖ hAKr.1 hCc hWs.1
    (integrable_xI_bs Wt (P.k + 1) η hϖ hAKr) hCi (integrable_xI_bs Wt (P.k + 1) η hϖ hWs)
  have s3 := XnInner_add_left_bs Wt (P.k + 1) η hϖ hAr hKr hWs
  rw [hdt, s2, s3] at s1
  rw [e2] at s1
  rw [XnInner_comm_bs Wt (2 * P.k + 2) η ϖ (W1 s + W2) Cf]
  linarith

end MacroStability

/-- **The scale facts at `R₀ = δ^{−ℓ_r}`** (as in the proof of `boot_mix_deriv_bs`): for
`0 < δ ≤ 1` and `s ≥ 0`, `0 < ε_s ≤ δ ≤ 1`, `ω < 1/7` and `R_s^{−r} = ε_s^{1/ω} ≤ ε_s²`. -/
theorem scale_facts_bs {B : Background} {Q : CollisionOperator} (P : Parameters B Q) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)) {s : ℝ} (hs : 0 ≤ s) :
    0 < (B.atScale Q δ hR).eps Q δ s ∧ (B.atScale Q δ hR).eps Q δ s ≤ δ ∧
      omega Q.γ B.r < 1 / 7 ∧
      (B.atScale Q δ hR).Rs s ^ (-B.r) ≤ ((B.atScale Q δ hR).eps Q δ s) ^ 2 := by
  set B' := B.atScale Q δ hR
  set w := omega Q.γ B.r with hwdef
  have hw0 : 0 < w := P.omega_pos
  have hr0 : 0 < B.r := by linarith [B.P.one_lt_r]
  have hw7 : w < 1 / 7 := by
    have h1 := P.etaLow_gt; have h2 := P.etaLow_lt
    have : 4 * w * B.r < (1 + w) * B.r / 2 := h1.trans h2
    nlinarith
  set ε := B'.eps Q δ s with hεdef
  have heps : ε = δ * exp (-(w * s)) := rfl
  have hε0 : 0 < ε := by rw [heps]; positivity
  have hεδ : ε ≤ δ := by
    rw [heps]; exact mul_le_of_le_one_right hδ.le (exp_le_one_iff.2 (by nlinarith))
  have hε1 : ε ≤ 1 := hεδ.trans hδ1
  have hRs : B'.Rs s = ε ^ (-ellR Q.γ B.r) := by
    change δ ^ (-ellR Q.γ B.r) * Real.exp (s / B.r) = _
    rw [heps]; exact Rs_eq_eps_rpow hδ.le hw0.ne' s
  have hRr : B'.Rs s ^ (-B.r) = ε ^ (1 / w) := by
    rw [hRs, ← Real.rpow_mul hε0.le]
    congr 1
    unfold ellR; rw [← hwdef]; field_simp
  refine ⟨hε0, hεδ, hw7, ?_⟩
  have hw2 : (2 : ℝ) ≤ 1 / w := by rw [le_div_iff₀ hw0]; linarith
  rw [hRr, show ε ^ 2 = ε ^ (2 : ℝ) by norm_cast]
  exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hw2

namespace MacroStability

variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}

/-- `‖Ŵ − W‖_{X^{2m}_η} ≤ ‖Ŵ‖_{X^{2m}_η} + ‖W‖_{X^{2m}_η}` on macro-regular fields. -/
theorem XnNorm_sub_le_bs (Wt : SpatialWeight) (m : ℕ) (η : ℝ) {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    {a b : MacroField} (ha : IsMacroRegular η a) (hb : IsMacroRegular η b) :
    XnNorm Wt (2 * m) η ϖ (a - b) ≤ XnNorm Wt (2 * m) η ϖ a + XnNorm Wt (2 * m) η ϖ b := by
  have hnb : IsMacroRegular η (-b) := Background.CrossAux.isMacroRegular_neg hb
  have h := XnNorm_add_le_bs Wt m η hϖ ha hnb
  have hn : XnNorm Wt (2 * m) η ϖ (-b) = XnNorm Wt (2 * m) η ϖ b := by
    rw [← neg_one_smul ℝ b, XnNorm_smul_bs Wt m η ϖ (-1) hb.1, abs_neg, abs_one, one_mul]
  rw [sub_eq_add_neg]
  linarith

/-- Sums of radial fields are radial. -/
theorem isRadialMacro_add_bs {a b : MacroField} (ha : IsRadialMacro a) (hb : IsRadialMacro b) :
    IsRadialMacro (a + b) := by
  intro R X
  simp only [Pi.add_apply, ha R X, hb R X, Prod.fst_add, Prod.snd_add, map_add]
  rfl

/-- The square of `xb` is at most `δ ^ (2 * ell)` (step in the proof of `bar_macro_bound_bs`). -/
private theorem bar_macro_bound_bs_hxb2 {B : Background} {Q : CollisionOperator}
    {Wt : SpatialWeight} {P : Parameters B Q} {H : MacroStability B Q Wt P} {ηb : ℝ}
    (hηb_def : ηb = etaBar B.r) {δ : ℝ} (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)) {B' : Background}
    (hB'_def : B' = B.atScale Q δ hR) {W1hat W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} {s : ℝ}
    {W2 : MacroField} (hW2_def : W2 = H.A2 W1hat s) {W : MacroField} (hW_def : W = W1 s + W2)
    {xb : ℝ} (hxb_def : xb = H.X (2 * P.k + 2) ηb W)
    (hb3 : H.energyBar B' s (W1 s + H.A2 W1hat s) (Fm s) ≤ δ ^ (2 * ell))
    (hNb0 : 0 ≤ B'.YkNorm Wt s P.ν (2 * P.k + 2) ηb (Fm s) ^ 2) : xb ^ 2 ≤ δ ^ (2 * ell) := by
  subst hxb_def hW_def hW2_def hB'_def hηb_def
  set ηb : ℝ := etaBar B.r with hηb_def
  set B' : Background := B.atScale Q δ hR with hB'_def
  set W2 : MacroField := H.A2 W1hat s with hW2_def
  set W : MacroField := W1 s + W2 with hW_def
  set xb : ℝ := H.X (2 * P.k + 2) ηb W with hxb_def
  have : kappa * xb ^ 2 ≤ δ ^ (2 * ell) := by
    have h := hb3
    simp only [energyBar] at h
    linarith
  have hk : (1 : ℝ) ≤ kappa := by unfold kappa; norm_num
  have hx0 := sq_nonneg xb
  calc xb ^ 2 = 1 * xb ^ 2 := (one_mul _).symm
    _ ≤ kappa * xb ^ 2 := mul_le_mul_of_nonneg_right hk hx0
    _ ≤ _ := this

/-- Bound of `W` in the norm `H.X (2 * P.k) ηl` by a power of `ε` (step in the proof of
`bar_macro_bound_bs`). -/
private theorem bar_macro_bound_bs_hXW {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight}
    {P : Parameters B Q} {H : MacroStability B Q Wt P} {ηl : ℝ} (hηl_def : ηl = P.etaLow) {ϖl : ℝ}
    (hϖl_def : ϖl = H.ϖ (2 * P.k) ηl) (hϖl0 : 0 < ϖl) (e6 : 2 * (P.k + 3) = 2 * P.k + 6) {CA Cn : ℝ}
    (hCn0 : 0 ≤ Cn)
    (hCn : ∀ (W : MacroField), IsMacroRegular ηl W → XnNorm Wt (2 * P.k) ηl ϖl W ≤ Cn * XnNorm Wt (2
    * (P.k + 3)) ηl (H.ϖ (2 * P.k + 6) ηl) W) {δ : ℝ} (hR : 1 ≤ δ ^ (-ellR Q.γ B.r))
    {B' : Background} (hB'_def : B' = B.atScale Q δ hR) (W1hat : ℝ → MacroField)
    {W1 : ℝ → MacroField} {s ε : ℝ} (hε_def : ε = B'.eps Q δ s) {W2 : MacroField}
    (hW2_def : W2 = H.A2 W1hat s) (hW1l : IsMacroRegular ηl (W1 s)) (hW2l : IsMacroRegular ηl W2)
    {W : MacroField} (hW_def : W = W1 s + W2) (hx1 : H.X (2 * P.k) ηl (W1 s) ≤ ε ^ (2 / 3 : ℝ))
    (hA6 : H.X (2 * P.k + 6) ηl W2 ≤ CA * ε ^ (2 / 3 - ell))
    (hε23 : ε ^ (2 / 3 : ℝ) ≤ ε ^ (2 / 3 - ell)) (hε0p : 0 ≤ ε ^ (2 / 3 - ell)) :
    H.X (2 * P.k) ηl W ≤ (1 + Cn * |CA|) * ε ^ (2 / 3 - ell) := by
  subst hW_def hW2_def hε_def hB'_def hϖl_def hηl_def
  set ηl : ℝ := P.etaLow with hηl_def
  set ϖl : ℝ := H.ϖ (2 * P.k) ηl with hϖl_def
  set B' : Background := B.atScale Q δ hR with hB'_def
  set ε : ℝ := B'.eps Q δ s with hε_def
  set W2 : MacroField := H.A2 W1hat s with hW2_def
  set W : MacroField := W1 s + W2 with hW_def
  have h1 := XnNorm_add_le_bs Wt P.k ηl hϖl0.le hW1l hW2l
  have h2 := hCn W2 hW2l
  rw [e6] at h2
  have h3 : H.X (2 * P.k) ηl W2 ≤ Cn * (|CA| * ε ^ (2 / 3 - ell)) :=
    h2.trans (mul_le_mul_of_nonneg_left (hA6.trans (mul_le_mul_of_nonneg_right
      (le_abs_self _) hε0p)) hCn0)
  calc H.X (2 * P.k) ηl W ≤ H.X (2 * P.k) ηl (W1 s) + H.X (2 * P.k) ηl W2 := h1
    _ ≤ ε ^ (2 / 3 - ell) + Cn * (|CA| * ε ^ (2 / 3 - ell)) := add_le_add (hx1.trans hε23) h3
    _ = _ := by ring

/-- Splitting of the weighted integral of `S` into the weights `ηl` and `ηb` (step in the proof of
`bar_macro_bound_bs`). -/
private theorem bar_macro_bound_bs_hint_le {B : Background} {ηb ηl : ℝ}
    {B' : Background} {s : ℝ}
    {S : Vel 3 → ℝ} (hS0 : ∀ X, 0 ≤ S X)
    (iL : Integrable (fun X ↦ bracket X ^ ηl * S X))
    (iB : Integrable (fun X ↦ bracket X ^ ηb * S X)) (hRp : 0 ≤ B'.Rs s ^ (-B.r + 1))
    (hηr : ηb - B.r ≤ ηl) : ∫ X, (bracket X ^ (ηb - B.r) + B'.Rs s ^ (-B.r + 1) * bracket X ^ (ηb -
    1)) * S X ≤ (∫ X, bracket X ^ ηl * S X) + B'.Rs s ^ (-B.r + 1) * ∫ X, bracket X ^ ηb * S X := by
  have iR : Integrable (fun X ↦ bracket X ^ ηl * S X +
      B'.Rs s ^ (-B.r + 1) * (bracket X ^ ηb * S X)) := iL.add (iB.const_mul _)
  have hsp : ∫ X, (bracket X ^ ηl * S X + B'.Rs s ^ (-B.r + 1) * (bracket X ^ ηb * S X)) =
      (∫ X, bracket X ^ ηl * S X) + B'.Rs s ^ (-B.r + 1) * ∫ X, bracket X ^ ηb * S X := by
    rw [integral_add iL (iB.const_mul _), integral_const_mul]
  rw [← hsp]
  refine integral_mono_of_nonneg (Eventually.of_forall fun X ↦ ?_) iR
    (Eventually.of_forall fun X ↦ ?_)
  · have := hS0 X
    have h1 := Real.rpow_nonneg (bracket_pos X).le (ηb - B.r)
    have h2 := Real.rpow_nonneg (bracket_pos X).le (ηb - 1)
    positivity
  · have hj := one_le_bracket X
    have h1 : bracket X ^ (ηb - B.r) ≤ bracket X ^ ηl := Real.rpow_le_rpow_of_exponent_le hj hηr
    have h2 : bracket X ^ (ηb - 1) ≤ bracket X ^ ηb :=
        Real.rpow_le_rpow_of_exponent_le hj (by linarith)
    change (bracket X ^ (ηb - B.r) + B'.Rs s ^ (-B.r + 1) * bracket X ^ (ηb - 1)) * S X ≤
      bracket X ^ ηl * S X + B'.Rs s ^ (-B.r + 1) * (bracket X ^ ηb * S X)
    have k1 := mul_le_mul_of_nonneg_right h1 (hS0 X)
    have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (hS0 X)) hRp
    have e : (bracket X ^ (ηb - B.r) + B'.Rs s ^ (-B.r + 1) * bracket X ^ (ηb - 1)) * S X =
        bracket X ^ (ηb - B.r) * S X + B'.Rs s ^ (-B.r + 1) * (bracket X ^ (ηb - 1) * S X) :=
            by ring
    rw [e]
    exact add_le_add k1 k2

/-- Bound of the integral of `S` with weight `ηl` by `ε ^ (1 / 2)` (step in the proof of
`bar_macro_bound_bs`). -/
private theorem bar_macro_bound_bs_hJL' {B : Background} {Q : CollisionOperator}
    {Wt : SpatialWeight} {P : Parameters B Q} {H : MacroStability B Q Wt P} {ηl : ℝ}
    (hηl_def : ηl = P.etaLow) {ϖl : ℝ} (hϖl_def : ϖl = H.ϖ (2 * P.k) ηl) (hϖl0 : 0 < ϖl)
    {CA Cn δ : ℝ} (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)) {B' : Background} (hB'_def : B' = B.atScale Q δ hR)
    (W1hat W1 : ℝ → MacroField) (s : ℝ) {ε : ℝ} (hε_def : ε = B'.eps Q δ s) (hε0 : 0 < ε)
    (hpow : ∀ {a b : ℝ}, a ≤ b → ε ^ b ≤ ε ^ a) {W2 : MacroField} (hW2_def : W2 = H.A2 W1hat s)
    {W : MacroField} (hW_def : W = W1 s + W2)
    (hXW : H.X (2 * P.k) ηl W ≤ (1 + Cn * |CA|) * ε ^ (2 / 3 - ell)) {S : Vel 3 → ℝ}
    (hS_def : S = fun X ↦ ‖(W X).1‖ ^ 2 + (W X).2.1 ^ 2 + (W X).2.2 ^ 2)
    (hJL : ∫ X, bracket X ^ ηl * S X ≤ ϖl⁻¹ * XnInner Wt (2 * P.k) ηl ϖl W W) :
    ∫ X, bracket X ^ ηl * S X ≤ ϖl⁻¹ * ((1 + Cn * |CA|) ^ 2 * ε ^ (1 / 2 : ℝ)) := by
  subst hS_def hW_def hW2_def hε_def hB'_def hϖl_def hηl_def
  set ηl : ℝ := P.etaLow with hηl_def
  set ϖl : ℝ := H.ϖ (2 * P.k) ηl with hϖl_def
  set B' : Background := B.atScale Q δ hR with hB'_def
  set ε : ℝ := B'.eps Q δ s with hε_def
  set W2 : MacroField := H.A2 W1hat s with hW2_def
  set W : MacroField := W1 s + W2 with hW_def
  set S : Vel 3 → ℝ := fun X ↦ ‖(W X).1‖ ^ 2 + (W X).2.1 ^ 2 + (W X).2.2 ^ 2 with hS_def
  refine hJL.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hϖl0.le))
  rw [← H.X_sq_bs]
  have hX0 : 0 ≤ H.X (2 * P.k) ηl W := Real.sqrt_nonneg _
  calc H.X (2 * P.k) ηl W ^ 2 ≤ ((1 + Cn * |CA|) * ε ^ (2 / 3 - ell)) ^ 2 :=
        pow_le_pow_left₀ hX0 hXW 2
    _ = (1 + Cn * |CA|) ^ 2 * ε ^ (4 / 3 - 2 * ell) := by
        have e : (ε ^ (2 / 3 - ell)) ^ 2 = ε ^ (4 / 3 - 2 * ell) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; congr 1; push_cast; ring
        rw [mul_pow, e]
    _ ≤ (1 + Cn * |CA|) ^ 2 * ε ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (hpow (by norm_num [ell])) (sq_nonneg _)

/-- Bound of the pairing of `LEs W` with `W` (step in the proof of `bar_macro_bound_bs`). -/
private theorem bar_macro_bound_bs_ha {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight}
    {P : Parameters B Q} {H : MacroStability B Q Wt P} {ηb : ℝ} (hηb_def : ηb = etaBar B.r) {ηl : ℝ}
    (hηl_def : ηl = P.etaLow) {ϖb : ℝ} (hϖb_def : ϖb = H.ϖ (2 * P.k + 2) ηb) {ϖl : ℝ}
    (hϖl_def : ϖl = H.ϖ (2 * P.k) ηl) {CA Ccr Cn Kb : ℝ} (hKb : Kb = |Ccr| * ϖb⁻¹) {δ : ℝ}
    (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)) {B' : Background} (hB'_def : B' = B.atScale Q δ hR)
    (W1hat W1 : ℝ → MacroField) {s ε : ℝ} (hε_def : ε = B'.eps Q δ s) {W2 : MacroField}
    (hW2_def : W2 = H.A2 W1hat s) {W : MacroField} (hW_def : W = W1 s + W2)
    (hcrit : XnInner Wt (2 * P.k + 2) (etaBar B.r) (H.ϖ (2 * P.k + 2) (etaBar B.r)) (H.LEs B' s W) W
    ≤ Ccr * ∫ X : Vel 3, (bracket X ^ (etaBar B.r - B.r) + B'.Rs s ^ (-B.r + 1) * bracket X ^
    (etaBar B.r - 1)) * (‖(W X).1‖ ^ 2 + (W X).2.1 ^ 2 + (W X).2.2 ^ 2)) {S : Vel 3 → ℝ}
    (hS_def : S = fun X ↦ ‖(W X).1‖ ^ 2 + (W X).2.1 ^ 2 + (W X).2.2 ^ 2)
    (hRp : 0 ≤ B'.Rs s ^ (-B.r + 1))
    (hint_le : ∫ X, (bracket X ^ (ηb - B.r) + B'.Rs s ^ (-B.r + 1) * bracket X ^ (ηb - 1)) * S X ≤
    (∫ X, bracket X ^ ηl * S X) + B'.Rs s ^ (-B.r + 1) * ∫ X, bracket X ^ ηb * S X)
    (hJL' : ∫ X, bracket X ^ ηl * S X ≤ ϖl⁻¹ * ((1 + Cn * |CA|) ^ 2 * ε ^ (1 / 2 : ℝ)))
    (hJB' : ∫ X, bracket X ^ ηb * S X ≤ ϖb⁻¹ * δ ^ (2 * ell))
    (hI0 : 0 ≤ ∫ X, (bracket X ^ (ηb - B.r) + B'.Rs s ^ (-B.r + 1) * bracket X ^ (ηb - 1)) * S X) :
    XnInner Wt (2 * P.k + 2) ηb ϖb (H.LEs B' s W) W ≤ |Ccr| * (ϖl⁻¹ * (1 + Cn * |CA|) ^ 2) * ε ^ (1
    / 2 : ℝ) + Kb * B'.Rs s ^ (-B.r + 1) * δ ^ (2 * ell) := by
  subst hS_def hW_def hW2_def hε_def hB'_def hKb hϖl_def hϖb_def hηl_def hηb_def
  set ηb : ℝ := etaBar B.r with hηb_def
  set ηl : ℝ := P.etaLow with hηl_def
  set ϖb : ℝ := H.ϖ (2 * P.k + 2) ηb with hϖb_def
  set ϖl : ℝ := H.ϖ (2 * P.k) ηl with hϖl_def
  set Kb : ℝ := |Ccr| * ϖb⁻¹ with hKb
  set B' : Background := B.atScale Q δ hR with hB'_def
  set ε : ℝ := B'.eps Q δ s with hε_def
  set W2 : MacroField := H.A2 W1hat s with hW2_def
  set W : MacroField := W1 s + W2 with hW_def
  set S : Vel 3 → ℝ := fun X ↦ ‖(W X).1‖ ^ 2 + (W X).2.1 ^ 2 + (W X).2.2 ^ 2 with hS_def
  refine hcrit.trans ?_
  refine (mul_le_mul_of_nonneg_right (le_abs_self Ccr) hI0).trans ?_
  have := mul_le_mul_of_nonneg_left (hint_le.trans (add_le_add hJL'
    (mul_le_mul_of_nonneg_left hJB' hRp))) (abs_nonneg Ccr)
  refine this.trans (le_of_eq ?_)
  simp only [hKb]
  ring

/-- Bound of the pairing of `K (W1hat - W1)` with `W` (step in the proof of `bar_macro_bound_bs`).
-/
private theorem bar_macro_bound_bs_hb {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight}
    {P : Parameters B Q} {H : MacroStability B Q Wt P} {ηb : ℝ} (hηb_def : ηb = etaBar B.r) {ηl : ℝ}
    (hηl_def : ηl = P.etaLow) (hηle : ηl ≤ ηb) {ϖb : ℝ} (hϖb_def : ϖb = H.ϖ (2 * P.k + 2) ηb)
    {ϖl : ℝ} (hϖl_def : ϖl = H.ϖ (2 * P.k) ηl) {ϖ0 : ℝ} (hϖ0_def : ϖ0 = H.ϖ 0 ηl) (hϖb0 : 0 < ϖb)
    (hϖl0 : 0 < ϖl) (hϖ00 : 0 < ϖ0) (e2 : 2 * (P.k + 1) = 2 * P.k + 2) {CK : ℝ} (hCK0 : 0 ≤ CK)
    (hCK : ∀ (f : MacroField), IsMacroRegular (etaBar B.r) f → H.X (2 * P.k + 2) (etaBar B.r) ((H.K
    : MacroField → MacroField) f) ≤ CK * H.X 0 P.etaLow f) {c₀ : ℝ}
    (hc₀_def : c₀ = √((1 + ϖ0) * ϖl⁻¹)) (hc₀0 : 0 ≤ c₀) {δ : ℝ} (hR : 1 ≤ δ ^ (-ellR Q.γ B.r))
    {B' : Background} (hB'_def : B' = B.atScale Q δ hR) {W1hat : ℝ → MacroField}
    (hW : IsMacroFamily ηb W1hat) {W1 : ℝ → MacroField} {s ε : ℝ} (hε_def : ε = B'.eps Q δ s)
    (hpow : ∀ {a b : ℝ}, a ≤ b → ε ^ b ≤ ε ^ a) {W2 : MacroField} (hW2_def : W2 = H.A2 W1hat s)
    (hW1l : IsMacroRegular ηl (W1 s)) {W : MacroField} (hW_def : W = W1 s + W2)
    (hWs : IsMacroRegular ηb (W1 s + W2)) {xb : ℝ} (hxb_def : xb = H.X (2 * P.k + 2) ηb W)
    (hxb1 : xb ≤ 1) (hx1 : H.X (2 * P.k) ηl (W1 s) ≤ ε ^ (2 / 3 : ℝ))
    (hx1h : H.X (2 * P.k) ηl (W1hat s) ≤ ε ^ (2 / 3 : ℝ)) (hd : IsMacroRegular ηb (W1hat s - W1 s))
    (hKr : IsMacroRegular ηb (H.K (W1hat s - W1 s))) :
    XnInner Wt (2 * P.k + 2) ηb ϖb (H.K (W1hat s - W1 s)) W ≤ 2 * CK * c₀ * ε ^ (1 / 2 : ℝ) := by
  subst hxb_def hW_def hW2_def hε_def hB'_def hc₀_def hϖ0_def hϖl_def hϖb_def hηl_def hηb_def
  set ηb : ℝ := etaBar B.r with hηb_def
  set ηl : ℝ := P.etaLow with hηl_def
  set ϖb : ℝ := H.ϖ (2 * P.k + 2) ηb with hϖb_def
  set ϖl : ℝ := H.ϖ (2 * P.k) ηl with hϖl_def
  set ϖ0 : ℝ := H.ϖ 0 ηl with hϖ0_def
  set c₀ : ℝ := √((1 + ϖ0) * ϖl⁻¹) with hc₀_def
  set B' : Background := B.atScale Q δ hR with hB'_def
  set ε : ℝ := B'.eps Q δ s with hε_def
  set W2 : MacroField := H.A2 W1hat s with hW2_def
  set W : MacroField := W1 s + W2 with hW_def
  set xb : ℝ := H.X (2 * P.k + 2) ηb W with hxb_def
  have h1 := abs_XnInner_le_bs Wt (P.k + 1) ηb hϖb0.le hKr hWs
  rw [e2] at h1
  have h2 := hCK _ hd
  have h3 : H.X 0 ηl (W1hat s - W1 s) ≤ c₀ * H.X (2 * P.k) ηl (W1hat s - W1 s) :=
    XnNorm_zero_le_bs Wt P.k ηl hϖ00.le hϖl0 (isMacroRegular_mono_bs hηle hd)
  have h4 : H.X (2 * P.k) ηl (W1hat s - W1 s) ≤
      H.X (2 * P.k) ηl (W1hat s) + H.X (2 * P.k) ηl (W1 s) :=
    XnNorm_sub_le_bs Wt P.k ηl hϖl0.le (isMacroRegular_mono_bs hηle (hW.2.1 s).1) hW1l
  have hX0 : 0 ≤ H.X 0 ηl (W1hat s - W1 s) := Real.sqrt_nonneg _
  have hXK : 0 ≤ H.X (2 * P.k + 2) ηb (H.K (W1hat s - W1 s)) := Real.sqrt_nonneg _
  have h5 : H.X 0 ηl (W1hat s - W1 s) ≤ c₀ * (2 * ε ^ (2 / 3 : ℝ)) :=
    h3.trans (mul_le_mul_of_nonneg_left (h4.trans (by linarith)) hc₀0)
  have h6 : ε ^ (2 / 3 : ℝ) ≤ ε ^ (1 / 2 : ℝ) := hpow (by norm_num)
  calc XnInner Wt (2 * P.k + 2) ηb ϖb (H.K (W1hat s - W1 s)) W
      ≤ H.X (2 * P.k + 2) ηb (H.K (W1hat s - W1 s)) * xb := (le_abs_self _).trans h1
    _ ≤ H.X (2 * P.k + 2) ηb (H.K (W1hat s - W1 s)) * 1 :=
        mul_le_mul_of_nonneg_left hxb1 hXK
    _ ≤ CK * (c₀ * (2 * ε ^ (2 / 3 : ℝ))) := by
        rw [mul_one]; exact h2.trans (mul_le_mul_of_nonneg_left h5 hCK0)
    _ ≤ CK * (c₀ * (2 * ε ^ (1 / 2 : ℝ))) := by gcongr
    _ = 2 * CK * c₀ * ε ^ (1 / 2 : ℝ) := by ring

/-- Bound of the pairing of the macroscopic error with `W` (step in the proof of
`bar_macro_bound_bs`). -/
private theorem bar_macro_bound_bs_hc {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight}
    {P : Parameters B Q} (H : MacroStability B Q Wt P) {ηb : ℝ} (hηb_def : ηb = etaBar B.r) {ϖb : ℝ}
    (hϖb_def : ϖb = H.ϖ (2 * P.k + 2) ηb) (hϖb0 : 0 < ϖb) (e2 : 2 * (P.k + 1) = 2 * P.k + 2)
    {Cr : ℝ}
    (hCr : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → (XnNorm Wt (2 * (P.k + 1)) ηb ϖb
    fun X ↦ (B'.Cs s X ^ 3 • B'.errorU s X, B'.Cs s X ^ 3 * B'.errorP s X, 0)) ≤ Cr * B'.Rs s ^
    (-B.r)) {δ : ℝ} (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)) {B' : Background}
    (hB'_def : B' = B.atScale Q δ hR) (W1hat W1 : ℝ → MacroField) {s : ℝ} (hB : B.Sibling B')
    (hs0 : 0 ≤ s) {ε : ℝ} (hε_def : ε = B'.eps Q δ s)
    (hRs2 : (B.atScale Q δ hR).Rs s ^ (-B.r) ≤ ε ^ 2) (hpow : ∀ {a b : ℝ}, a ≤ b → ε ^ b ≤ ε ^ a)
    {W2 : MacroField} (hW2_def : W2 = H.A2 W1hat s) {W : MacroField} (hW_def : W = W1 s + W2)
    (hWs : IsMacroRegular ηb (W1 s + W2)) {xb : ℝ} (hxb_def : xb = H.X (2 * P.k + 2) ηb W)
    (hxb1 : xb ≤ 1) (hDr : IsMacroRegular ηb (B'.errorMacro s)) :
    -XnInner Wt (2 * P.k + 2) ηb ϖb (B'.errorMacro s) W ≤ |Cr| * ε ^ (1 / 2 : ℝ) := by
  subst hxb_def hW_def hW2_def hε_def hB'_def hϖb_def hηb_def
  set ηb : ℝ := etaBar B.r with hηb_def
  set ϖb : ℝ := H.ϖ (2 * P.k + 2) ηb with hϖb_def
  set B' : Background := B.atScale Q δ hR with hB'_def
  set ε : ℝ := B'.eps Q δ s with hε_def
  set W2 : MacroField := H.A2 W1hat s with hW2_def
  set W : MacroField := W1 s + W2 with hW_def
  set xb : ℝ := H.X (2 * P.k + 2) ηb W with hxb_def
  have h1 := abs_XnInner_le_bs Wt (P.k + 1) ηb hϖb0.le hDr hWs
  rw [e2] at h1
  have h2 : XnNorm Wt (2 * P.k + 2) ηb ϖb (B'.errorMacro s) ≤ Cr * B'.Rs s ^ (-B.r) := by
    have := hCr B' hB s hs0
    rw [e2] at this
    exact this
  have hRr0 : 0 ≤ B'.Rs s ^ (-B.r) := Real.rpow_nonneg (B'.Rs_pos s).le _
  have hD0 : 0 ≤ XnNorm Wt (2 * P.k + 2) ηb ϖb (B'.errorMacro s) := Real.sqrt_nonneg _
  have h6 : ε ^ 2 ≤ ε ^ (1 / 2 : ℝ) := by
    rw [show ε ^ 2 = ε ^ (2 : ℝ) by norm_cast]; exact hpow (by norm_num)
  calc -XnInner Wt (2 * P.k + 2) ηb ϖb (B'.errorMacro s) W
      ≤ XnNorm Wt (2 * P.k + 2) ηb ϖb (B'.errorMacro s) * xb := (neg_le_abs _).trans h1
    _ ≤ XnNorm Wt (2 * P.k + 2) ηb ϖb (B'.errorMacro s) * 1 :=
        mul_le_mul_of_nonneg_left hxb1 hD0
    _ ≤ |Cr| * B'.Rs s ^ (-B.r) := by
        rw [mul_one]; exact h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hRr0)
    _ ≤ |Cr| * ε ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (hRs2.trans h6) (abs_nonneg _)

/-- Sum of the bounds for the linear, `K` and error terms (step in the proof of
`bar_macro_bound_bs`). -/
private theorem bar_macro_bound_bs_hsum {B : Background} {Q : CollisionOperator}
    {Wt : SpatialWeight} {P : Parameters B Q} {H : MacroStability B Q Wt P} {ηb : ℝ}
    {ϖb ϖl : ℝ} {CA Ccr CK Cr Cn c₀ Ka : ℝ}
    (hKa : Ka = |Ccr| * (ϖl⁻¹ * (1 + Cn * |CA|) ^ 2) + 2 * CK * c₀ + |Cr|) {Kb δ : ℝ}
    {B' : Background} {W1hat W1 : ℝ → MacroField} {s ε : ℝ}
    {W : MacroField}
    (ha : XnInner Wt (2 * P.k + 2) ηb ϖb (H.LEs B' s W) W ≤ |Ccr| * (ϖl⁻¹ * (1 + Cn * |CA|) ^ 2) * ε
    ^ (1 / 2 : ℝ) + Kb * B'.Rs s ^ (-B.r + 1) * δ ^ (2 * ell))
    (hb : XnInner Wt (2 * P.k + 2) ηb ϖb (H.K (W1hat s - W1 s)) W ≤ 2 * CK * c₀ * ε ^ (1 / 2 : ℝ))
    (hc : -XnInner Wt (2 * P.k + 2) ηb ϖb (B'.errorMacro s) W ≤ |Cr| * ε ^ (1 / 2 : ℝ)) : XnInner Wt
    (2 * P.k + 2) ηb ϖb (H.LEs B' s W) W + XnInner Wt (2 * P.k + 2) ηb ϖb (H.K (W1hat s - W1 s)) W -
    XnInner Wt (2 * P.k + 2) ηb ϖb (B'.errorMacro s) W ≤ Ka * ε ^ (1 / 2 : ℝ) + Kb * (B'.Rs s ^
    (-B.r + 1) * δ ^ (2 * ell)) := by
  have e : Ka * ε ^ (1 / 2 : ℝ) + Kb * (B'.Rs s ^ (-B.r + 1) * δ ^ (2 * ell)) =
      (|Ccr| * (ϖl⁻¹ * (1 + Cn * |CA|) ^ 2) * ε ^ (1 / 2 : ℝ) +
        Kb * B'.Rs s ^ (-B.r + 1) * δ ^ (2 * ell)) + 2 * CK * c₀ * ε ^ (1 / 2 : ℝ) +
        |Cr| * ε ^ (1 / 2 : ℝ) := by simp only [hKa]; ring
  rw [e]
  linarith [ha, hb, hc]

/-- **The macroscopic part of (9.66)–(9.67)** (BCGJVY §9.5.3, the bounds of `I_{L,M,1}`,
`I_{L,M,4}`, `I_{E,M,η̄}`): under the hypotheses of `boot_bar_deriv_bs`, for `W = W₁ + W₂`,
`d/ds κ‖W‖²_{X^{2k+2}_{η̄}} ≤ 2κ⟨W, (−I₁, −I₂, I₂)(F̃_m)⟩_{X^{2k+2}_{η̄}} + Cε_s^{1/2} +
CR_s^{−r+1}δ^{2ℓ}`. The critical estimate (4.5c) (`critical`) with
`∫⟨X⟩^{η̄−r}|W|² ≤ ∫⟨X⟩^{η_}|W|² ≲ ‖W‖²_{X^{2k}_{η_}} ≲ ε_s^{4/3−2ℓ}` (`η̄ − r < η_` by (2.42),
(9.45b), (9.47a)) and `∫⟨X⟩^{η̄−1}|W|² ≲ ‖W‖²_{X^{2k+2}_{η̄}} ≲ δ^{2ℓ}` (9.45c); `K_k` by
`K_bar_bound_bs` and (9.36), (9.45b); the profile error by (A.6) and `R_s^{−r} ≤ ε_s²`. -/
theorem bar_macro_bound_bs (hQ : TransportAdmissible Q B.r) (H : MacroStability B Q Wt P) :
    ∃ δ₁ C : ℝ, 0 < δ₁ ∧ 0 ≤ C ∧ ∀ δ, 0 < δ → δ < δ₁ →
      ∀ (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)),
      let B' := B.atScale Q δ hR
      ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1hat s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      ∀ (T : ℝ) W1 Fm, H.IsSystemOn B' δ W1hat W1 Fm T → ∀ s ∈ Ioo 0 T,
      H.BootAt B' δ W1hat W1 Fm s →
      ∃ D, HasDerivAt (fun τ ↦ kappa * H.X (2 * P.k + 2) (etaBar B.r)
          (W1 τ + H.A2 W1hat τ) ^ 2) D s ∧
        D ≤ 2 * kappa * XnInner Wt (2 * P.k + 2) (etaBar B.r) (H.ϖ (2 * P.k + 2) (etaBar B.r))
            (W1 s + H.A2 W1hat s) (B'.microForcing s (Fm s)) +
          C * (B'.eps Q δ s) ^ (1 / 2 : ℝ) + C * B'.Rs s ^ (-B.r + 1) * δ ^ (2 * ell) := by
  set ηb := etaBar B.r with hηb
  set ηl := P.etaLow with hηl
  have hηle : ηl ≤ ηb := etaLow_le_etaBar_bs P
  set ϖb := H.ϖ (2 * P.k + 2) ηb with hϖb
  set ϖl := H.ϖ (2 * P.k) ηl with hϖl
  set ϖ0 := H.ϖ 0 ηl with hϖ0
  have hϖb0 : 0 < ϖb := H.ϖ_pos _ _
  have hϖl0 : 0 < ϖl := H.ϖ_pos _ _
  have hϖ00 : 0 < ϖ0 := H.ϖ_pos _ _
  have e2 : 2 * (P.k + 1) = 2 * P.k + 2 := by ring
  have e6 : 2 * (P.k + 3) = 2 * P.k + 6 := by ring
  obtain ⟨δ0, hδ0, hR01⟩ := H.exists_delta_R01
  obtain ⟨CA, hA⟩ := fixedPoint_A2_bound_bs H
  obtain ⟨Ccr, hcr⟩ := H.critical
  obtain ⟨CK, hCK0, hCK⟩ := H.K_bar_bound_bs
  obtain ⟨Cr, hCr⟩ := B.XnNorm_error_le Wt (P.k + 1) (le_refl ηb) ϖb B.r_lt_three_halves
  obtain ⟨Cn, hCn0, hCn⟩ := XnNorm_even_le_bs Wt P.k 3 ηl hϖl0.le
    (H.ϖ_pos (2 * P.k + 6) ηl)
  set c₀ := √((1 + ϖ0) * ϖl⁻¹) with hc₀
  have hc₀0 : 0 ≤ c₀ := Real.sqrt_nonneg _
  set Ka := |Ccr| * (ϖl⁻¹ * (1 + Cn * |CA|) ^ 2) + 2 * CK * c₀ + |Cr| with hKa
  set Kb := |Ccr| * ϖb⁻¹ with hKb
  have hKa0 : 0 ≤ Ka := by positivity
  have hKb0 : 0 ≤ Kb := by positivity
  refine ⟨min δ0 1, 2 * kappa * (Ka + Kb), lt_min hδ0 one_pos, by unfold kappa; positivity, ?_⟩
  intro δ hδ hδ1 hR B' W1hat hW hball T W1 Fm hsys s hs hboot
  have hδ0' : δ < δ0 := lt_of_lt_of_le hδ1 (min_le_left _ _)
  have hδle : δ ≤ 1 := (lt_of_lt_of_le hδ1 (min_le_right _ _)).le
  have hB : B.Sibling B' := ⟨rfl, rfl⟩
  have hR01' : H.R01 ≤ B'.R0 := hR01 δ hδ hδ0'
  have hs0 : 0 ≤ s := hs.1.le
  obtain ⟨hε0, hεδ, hw7, hRs2⟩ := scale_facts_bs P hδ hδle hR hs0
  set ε := B'.eps Q δ s with hεdef
  have hε1 : ε ≤ 1 := hεδ.trans hδle
  have hpow : ∀ {a b : ℝ}, a ≤ b → ε ^ b ≤ ε ^ a := fun hab ↦
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hab
  have hrr : B'.r = B.r := rfl
  -- the pieces
  have hA2 := H.A2_solves W1hat hW
  set W2 := H.A2 W1hat s with hW2def
  have hfam : IsMacroFamily ηb W1 := hsys.1
  have hW1 : IsMacroRegular ηb (W1 s) := (hfam.2.1 s).1
  have hW2 : IsMacroRegular ηb W2 := (hA2.1.2.1 s).1
  have hWs : IsMacroRegular ηb (W1 s + W2) := Background.isMacroRegular_add_bs hW1 hW2
  have hWl : IsMacroRegular ηl (W1 s + W2) := isMacroRegular_mono_bs hηle hWs
  have hW1l : IsMacroRegular ηl (W1 s) := isMacroRegular_mono_bs hηle hW1
  have hW2l : IsMacroRegular ηl W2 := isMacroRegular_mono_bs hηle hW2
  have hWrad : IsRadialMacro (W1 s + W2) := isRadialMacro_add_bs (hfam.2.1 s).2 (hA2.1.2.1 s).2
  obtain ⟨hder, heq⟩ := H.bar_macro_core_bs hQ hB hW hsys hs
  set W := W1 s + W2 with hWdef
  set xb := H.X (2 * P.k + 2) ηb W with hxb
  have hxb0 : 0 ≤ xb := Real.sqrt_nonneg _
  -- the bootstrap bounds
  obtain ⟨-, hb2, hb3⟩ := hboot
  have hNb0 := sq_nonneg (B'.YkNorm Wt s P.ν (2 * P.k + 2) ηb (Fm s))
  have hd2 : δ ^ (2 * ell) ≤ 1 := Real.rpow_le_one hδ.le hδle (by norm_num [ell])
  have hxb2 : xb ^ 2 ≤ δ ^ (2 * ell) := bar_macro_bound_bs_hxb2 rfl hR rfl rfl rfl rfl hb3 hNb0
  have hxb1 : xb ≤ 1 := (pow_le_one_iff_of_nonneg hxb0 two_ne_zero).1 (hxb2.trans hd2)
  have hx1 : H.X (2 * P.k) ηl (W1 s) ≤ ε ^ (2 / 3 : ℝ) := by
    have h0 : 0 ≤ H.X (2 * P.k) ηl (W1 s) := Real.sqrt_nonneg _
    have e : ε ^ (4 / 3 : ℝ) = (ε ^ (2 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; norm_num
    rw [e] at hb2
    exact (pow_le_pow_iff_left₀ h0 (Real.rpow_nonneg hε0.le _) two_ne_zero).1 hb2
  have hx1h : H.X (2 * P.k) ηl (W1hat s) ≤ ε ^ (2 / 3 : ℝ) := (hball s hs0).le
  have hA6 : H.X (2 * P.k + 6) ηl W2 ≤ CA * ε ^ (2 / 3 - ell) :=
    hA δ hδ hδle hR W1hat hW hball s hs0
  have hε23 : ε ^ (2 / 3 : ℝ) ≤ ε ^ (2 / 3 - ell) := hpow (by norm_num [ell])
  have hε0p := Real.rpow_nonneg hε0.le (2 / 3 - ell)
  -- `‖W‖_{X^{2k}_{η_}} ≲ ε^{2/3−ℓ}`
  have hXW : H.X (2 * P.k) ηl W ≤ (1 + Cn * |CA|) * ε ^ (2 / 3 - ell) := bar_macro_bound_bs_hXW rfl
      rfl hϖl0 e6 hCn0 hCn hR rfl W1hat rfl rfl hW1l hW2l rfl hx1 hA6 hε23 hε0p
  -- (a) the critical term
  have hcrit := hcr B' hB hR01' s hs0 W hWs hWrad
  set S : Vel 3 → ℝ := fun X ↦ ‖(W X).1‖ ^ 2 + (W X).2.1 ^ 2 + (W X).2.2 ^ 2 with hS
  have hS0 : ∀ X, 0 ≤ S X := fun X ↦ by positivity
  have iL : Integrable (fun X ↦ bracket X ^ ηl * S X) := (integral_sqW_le_bs Wt P.k ηl hϖl0 hWl).1
  have hJL : ∫ X, bracket X ^ ηl * S X ≤ ϖl⁻¹ * XnInner Wt (2 * P.k) ηl ϖl W W :=
    (integral_sqW_le_bs Wt P.k ηl hϖl0 hWl).2
  have iB : Integrable (fun X ↦ bracket X ^ ηb * S X) :=
    (integral_sqW_le_bs Wt (P.k + 1) ηb hϖb0 hWs).1
  have hJB : ∫ X, bracket X ^ ηb * S X ≤ ϖb⁻¹ * XnInner Wt (2 * P.k + 2) ηb ϖb W W := by
    have h := (integral_sqW_le_bs Wt (P.k + 1) ηb hϖb0 hWs).2
    rw [e2] at h
    exact h
  have hRp : 0 ≤ B'.Rs s ^ (-B.r + 1) := Real.rpow_nonneg (B'.Rs_pos s).le _
  have hr1 := B.P.one_lt_r
  have hηr : ηb - B.r ≤ ηl := by
    have := P.etaLow_lt
    have hw0 := P.omega_pos
    have h2 : 1 + omega Q.γ B.r ≤ 2 := by linarith
    have : (1 + omega Q.γ B.r) * B.r / 2 ≤ B.r :=
      calc (1 + omega Q.γ B.r) * B.r / 2 ≤ 2 * B.r / 2 := by gcongr
        _ = B.r := by ring
    linarith
  have hint_le : ∫ X, (bracket X ^ (ηb - B.r) + B'.Rs s ^ (-B.r + 1) * bracket X ^ (ηb - 1)) * S X ≤
      (∫ X, bracket X ^ ηl * S X) + B'.Rs s ^ (-B.r + 1) * ∫ X, bracket X ^ ηb * S X :=
      bar_macro_bound_bs_hint_le hS0 iL iB hRp hηr
  have hJL' : ∫ X, bracket X ^ ηl * S X ≤ ϖl⁻¹ * ((1 + Cn * |CA|) ^ 2 * ε ^ (1 / 2 : ℝ)) :=
      bar_macro_bound_bs_hJL' rfl rfl hϖl0 hR rfl W1hat W1 s rfl hε0 hpow rfl rfl hXW rfl hJL
  have hJB' : ∫ X, bracket X ^ ηb * S X ≤ ϖb⁻¹ * δ ^ (2 * ell) := by
    refine hJB.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hϖb0.le))
    rw [← H.X_sq_bs]; exact hxb2
  have hI0 : 0 ≤ ∫ X, (bracket X ^ (ηb - B.r) + B'.Rs s ^ (-B.r + 1) * bracket X ^ (ηb - 1)) *
      S X :=
    integral_nonneg fun X ↦ by
      have := hS0 X
      have h1 := Real.rpow_nonneg (bracket_pos X).le (ηb - B.r)
      have h2 := Real.rpow_nonneg (bracket_pos X).le (ηb - 1)
      positivity
  have ha : XnInner Wt (2 * P.k + 2) ηb ϖb (H.LEs B' s W) W ≤ |Ccr| * (ϖl⁻¹ * (1 + Cn * |CA|) ^ 2) *
      ε ^ (1 / 2 : ℝ) + Kb * B'.Rs s ^ (-B.r + 1) * δ ^ (2 * ell) := bar_macro_bound_bs_ha rfl rfl
      rfl rfl hKb hR rfl W1hat W1 rfl rfl rfl hcrit rfl hRp hint_le hJL' hJB' hI0
  -- (b) the `K_k` term
  have hd : IsMacroRegular ηb (W1hat s - W1 s) := isMacroRegular_sub_bs (hW.2.1 s).1 hW1
  have hKr : IsMacroRegular ηb (H.K (W1hat s - W1 s)) := (H.K_regular _).1
  have hb : XnInner Wt (2 * P.k + 2) ηb ϖb (H.K (W1hat s - W1 s)) W ≤ 2 * CK * c₀ * ε ^ (1 / 2 : ℝ)
      := bar_macro_bound_bs_hb rfl rfl hηle rfl rfl rfl hϖb0 hϖl0 hϖ00 e2 hCK0 hCK rfl hc₀0 hR rfl
      hW rfl hpow rfl hW1l rfl hWs rfl hxb1 hx1 hx1h hd hKr
  -- (c) the profile error
  have hDr : IsMacroRegular ηb (B'.errorMacro s) := B.isMacroRegular_errorMacro_bs hB hs0 le_rfl
  have hc : -XnInner Wt (2 * P.k + 2) ηb ϖb (B'.errorMacro s) W ≤ |Cr| * ε ^ (1 / 2 : ℝ) :=
      bar_macro_bound_bs_hc H rfl rfl hϖb0 e2 hCr hR rfl W1hat W1 hB hs0 rfl hRs2 hpow rfl rfl hWs
      rfl hxb1 hDr
  -- combine
  refine ⟨kappa * (2 * XnInner Wt (2 * P.k + 2) ηb ϖb (dtW (fun τ ↦ W1 τ + H.A2 W1hat τ) s) W),
    hder.const_mul kappa, ?_⟩
  rw [heq]
  have hκ : (0 : ℝ) ≤ kappa := by unfold kappa; norm_num
  have hε12 := Real.rpow_nonneg hε0.le (1 / 2 : ℝ)
  have hRd : 0 ≤ B'.Rs s ^ (-B.r + 1) * δ ^ (2 * ell) :=
    mul_nonneg hRp (Real.rpow_nonneg hδ.le _)
  have hsum : XnInner Wt (2 * P.k + 2) ηb ϖb (H.LEs B' s W) W + XnInner Wt (2 * P.k + 2) ηb ϖb (H.K
      (W1hat s - W1 s)) W - XnInner Wt (2 * P.k + 2) ηb ϖb (B'.errorMacro s) W ≤ Ka * ε ^ (1 / 2 :
      ℝ) + Kb * (B'.Rs s ^ (-B.r + 1) * δ ^ (2 * ell)) := bar_macro_bound_bs_hsum hKa ha
      hb hc
  have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * kappa)
  have hKK : 2 * kappa * (Ka * ε ^ (1 / 2 : ℝ) + Kb * (B'.Rs s ^ (-B.r + 1) * δ ^ (2 * ell))) ≤
      2 * kappa * (Ka + Kb) * ε ^ (1 / 2 : ℝ) +
        2 * kappa * (Ka + Kb) * B'.Rs s ^ (-B.r + 1) * δ ^ (2 * ell) := by
    have h1 : Ka * ε ^ (1 / 2 : ℝ) ≤ (Ka + Kb) * ε ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hε12
    have h2 : Kb * (B'.Rs s ^ (-B.r + 1) * δ ^ (2 * ell)) ≤
        (Ka + Kb) * (B'.Rs s ^ (-B.r + 1) * δ ^ (2 * ell)) :=
      mul_le_mul_of_nonneg_right (by linarith) hRd
    have e : 2 * kappa * (Ka * ε ^ (1 / 2 : ℝ) + Kb * (B'.Rs s ^ (-B.r + 1) * δ ^ (2 * ell))) =
        2 * kappa * (Ka * ε ^ (1 / 2 : ℝ)) +
          2 * kappa * (Kb * (B'.Rs s ^ (-B.r + 1) * δ ^ (2 * ell))) := by ring
    have e' : 2 * kappa * (Ka + Kb) * ε ^ (1 / 2 : ℝ) +
        2 * kappa * (Ka + Kb) * B'.Rs s ^ (-B.r + 1) * δ ^ (2 * ell) =
        2 * kappa * ((Ka + Kb) * ε ^ (1 / 2 : ℝ)) +
          2 * kappa * ((Ka + Kb) * (B'.Rs s ^ (-B.r + 1) * δ ^ (2 * ell))) := by ring
    rw [e, e']
    have h2k : (0 : ℝ) ≤ 2 * kappa := by positivity
    exact add_le_add (mul_le_mul_of_nonneg_left h1 h2k) (mul_le_mul_of_nonneg_left h2 h2k)
  have e3 : kappa * (2 * (XnInner Wt (2 * P.k + 2) ηb ϖb (H.LEs B' s W) W +
      XnInner Wt (2 * P.k + 2) ηb ϖb (H.K (W1hat s - W1 s)) W +
      XnInner Wt (2 * P.k + 2) ηb ϖb W (B'.microForcing s (Fm s)) -
      XnInner Wt (2 * P.k + 2) ηb ϖb (B'.errorMacro s) W)) =
      2 * kappa * XnInner Wt (2 * P.k + 2) ηb ϖb W (B'.microForcing s (Fm s)) +
        2 * kappa * (XnInner Wt (2 * P.k + 2) ηb ϖb (H.LEs B' s W) W +
          XnInner Wt (2 * P.k + 2) ηb ϖb (H.K (W1hat s - W1 s)) W -
          XnInner Wt (2 * P.k + 2) ηb ϖb (B'.errorMacro s) W) := by ring
  rw [e3]
  have e4 : 2 * kappa * XnInner Wt (2 * P.k + 2) ηb ϖb W (B'.microForcing s (Fm s)) +
      2 * kappa * (Ka + Kb) * ε ^ (1 / 2 : ℝ) +
      2 * kappa * (Ka + Kb) * B'.Rs s ^ (-B.r + 1) * δ ^ (2 * ell) =
      2 * kappa * XnInner Wt (2 * P.k + 2) ηb ϖb W (B'.microForcing s (Fm s)) +
      (2 * kappa * (Ka + Kb) * ε ^ (1 / 2 : ℝ) +
        2 * kappa * (Ka + Kb) * B'.Rs s ^ (-B.r + 1) * δ ^ (2 * ell)) := by ring
  rw [e4]
  exact add_le_add le_rfl (this.trans hKK)

end MacroStability

end KineticTheory.Implosion
