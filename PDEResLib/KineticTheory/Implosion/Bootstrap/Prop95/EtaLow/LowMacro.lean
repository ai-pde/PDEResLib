import PDEResLib.KineticTheory.Implosion.Bootstrap.Prop95.Main.Prop95Aux

/-!
# Proposition 9.5, (9.58a): the macroscopic `Z^{2k+2}` energy identity

Auxiliary file for `boot_low_deriv_bs` (`Prop95Low.lean`). BCGJVY = Bedrossian–Chen–Gualdani–
Ji–Vicol–Yang, arXiv 2602.05981, §9.5.1, (9.49)–(9.50), the macroscopic part.

Along the `W₁` equation of (9.39),
`∂_sW₁ = (L_{E,s} − K_k)W₁ + (L_{E,s} − L_E)W₂ + (−I₁, −I₂, I₂)(F̃_m) − (C̄_s³E_U, C̄_s³E_P, 0)`,
the pairings `⟨∂_sW₁, W₁⟩_{X^{2m}_{η_}}` (`m = k, k + 1`) split into the four pieces
(`XnInner_dt_split_lw`), and with (9.8) (`coercive_Z`) and Cauchy–Schwarz
(`MacroStability.low_macro_core_lw`):
`½ d/ds‖W₁‖²_Z ≤ −λ₁‖W₁‖²_Z + Σ_m c_m (‖(L_{E,s} − L_E)W₂‖ + ‖(C̄_s³E_U, C̄_s³E_P, 0)‖)‖W₁‖ +
Σ_m c_m ⟨W₁, (−I₁, −I₂, I₂)(F̃_m)⟩` (`c_{k+1} = 1`, `c_k = ϖ'`, norms in `X^{2m}_{η_}`).
-/

open MeasureTheory Real Set Finset Metric Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion


/-- **Splitting `⟨∂_sW₁, W₁⟩_{X^{2m}_η}`** along `∂_sW₁ + D = (A + B) + C` (`C` the micro forcing,
smooth with integrable square integrand; the others macro-regular):
`⟨∂_sW₁, W⟩ = ⟨A, W⟩ + ⟨B, W⟩ + ⟨W, C⟩ − ⟨D, W⟩`. -/
theorem XnInner_dt_split_lw (Wt : SpatialWeight) (m : ℕ) (η : ℝ) {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    {d A Bf Cf Df W : MacroField} (hdt : d + Df = (A + Bf) + Cf) (hd : IsMacroRegular η d)
    (hA : IsMacroRegular η A) (hB : IsMacroRegular η Bf) (hD : IsMacroRegular η Df)
    (hW : IsMacroRegular η W) (hCc : ContDiff ℝ ∞ Cf)
    (hCi : Integrable (Background.CrossAux.xI Wt (2 * m) η ϖ Cf Cf)) :
    XnInner Wt (2 * m) η ϖ d W = XnInner Wt (2 * m) η ϖ A W + XnInner Wt (2 * m) η ϖ Bf W +
      XnInner Wt (2 * m) η ϖ W Cf - XnInner Wt (2 * m) η ϖ Df W := by
  have hAB : IsMacroRegular η (A + Bf) := Background.isMacroRegular_add_bs hA hB
  have s1 := XnInner_add_left_bs Wt m η hϖ hd hD hW
  have s2 := XnInner_add_left_gen_bs Wt m η hϖ hAB.1 hCc hW.1
    (integrable_xI_bs Wt m η hϖ hAB) hCi (integrable_xI_bs Wt m η hϖ hW)
  have s3 := XnInner_add_left_bs Wt m η hϖ hA hB hW
  rw [hdt, s2, s3] at s1
  rw [XnInner_comm_bs Wt (2 * m) η ϖ W Cf]
  linarith

/-- The bound form of `XnInner_dt_split_lw`:
`⟨∂_sW₁, W⟩ ≤ ⟨A, W⟩ + (‖B‖ + ‖D‖)‖W‖ + ⟨W, C⟩` (in `X^{2m}_η`). -/
theorem XnInner_dt_le_lw (Wt : SpatialWeight) (m : ℕ) (η : ℝ) {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    {d A Bf Cf Df W : MacroField} (hdt : d + Df = (A + Bf) + Cf) (hd : IsMacroRegular η d)
    (hA : IsMacroRegular η A) (hB : IsMacroRegular η Bf) (hD : IsMacroRegular η Df)
    (hW : IsMacroRegular η W) (hCc : ContDiff ℝ ∞ Cf)
    (hCi : Integrable (Background.CrossAux.xI Wt (2 * m) η ϖ Cf Cf)) :
    XnInner Wt (2 * m) η ϖ d W ≤ XnInner Wt (2 * m) η ϖ A W +
      (XnNorm Wt (2 * m) η ϖ Bf + XnNorm Wt (2 * m) η ϖ Df) * XnNorm Wt (2 * m) η ϖ W +
      XnInner Wt (2 * m) η ϖ W Cf := by
  rw [XnInner_dt_split_lw Wt m η hϖ hdt hd hA hB hD hW hCc hCi]
  have h1 := (abs_le.1 (abs_XnInner_le_bs Wt m η hϖ hB hW)).2
  have h2 := (abs_le.1 (abs_XnInner_le_bs Wt m η hϖ hD hW)).1
  linarith

namespace MacroStability

variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}

/-- **The macroscopic energy identity of (9.49)–(9.50), generic form**: for a macro family `W₁`
with locally uniform bounds solving, at `s > 0`,
`∂_sW₁ = (L_{E,s} − K_k)W₁ + (L_{E,s} − L_E)W₂ + (−I₁, −I₂, I₂)(g) − D` for macro-regular `W₂`,
`L_E W₂`, `D` and a phase-regular `g`, and for `R₀ ≥ R₀₁`, the conclusion of
`low_macro_core_lw` with `W₂`, `D`, `g` in place of `A₂(Ŵ₁)(s)`, the profile forcing and
`F̃_m(s)`. Used for (9.39) (`low_macro_core_lw`) and for the difference system (9.73) of §9.6
(`D = 0`). -/
theorem low_macro_core_gen_lw (hQ : TransportAdmissible Q B.r) (H : MacroStability B Q Wt P)
    {B' : Background} (hB : B.Sibling B') (hR01 : H.R01 ≤ B'.R0) {W1 : ℝ → MacroField}
    {W2 Df : MacroField} {g : PhaseFn} {s : ℝ} (hs : 0 < s)
    (hW1 : IsMacroRegular (etaBar B.r) (W1 s)) (hrad : IsRadialMacro (W1 s))
    (hloc : IsMacroFamilyLoc (etaBar B.r) W1) (hW2 : IsMacroRegular (etaBar B.r) W2)
    (hLEr : IsMacroRegular (etaBar B.r) (H.LE W2)) (hDr : IsMacroRegular P.etaLow Df)
    (hg : IsPhaseRegular P.etaLow g)
    (hWeq : ∀ X, HasDerivAt (fun τ ↦ W1 τ X) (H.LEs B' s (W1 s) X - H.K (W1 s) X +
      (H.LEs B' s W2 X - H.LE W2 X) + B'.microForcing s g X - Df X) s) :
    HasDerivAt (fun τ ↦ H.ZNormSq (W1 τ))
      (2 * (XnInner Wt (2 * P.k + 2) P.etaLow (H.ϖ (2 * P.k + 2) P.etaLow) (dtW W1 s) (W1 s) +
        H.ϖZ * XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (dtW W1 s) (W1 s))) s ∧
    XnInner Wt (2 * P.k + 2) P.etaLow (H.ϖ (2 * P.k + 2) P.etaLow) (dtW W1 s) (W1 s) +
        H.ϖZ * XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (dtW W1 s) (W1 s) ≤
      -P.lam1 * H.ZNormSq (W1 s) +
        (H.X (2 * P.k + 2) P.etaLow (H.LEs B' s W2 - H.LE W2) +
          H.X (2 * P.k + 2) P.etaLow Df) * H.X (2 * P.k + 2) P.etaLow (W1 s) +
        H.ϖZ * ((H.X (2 * P.k) P.etaLow (H.LEs B' s W2 - H.LE W2) +
          H.X (2 * P.k) P.etaLow Df) * H.X (2 * P.k) P.etaLow (W1 s)) +
        XnInner Wt (2 * P.k + 2) P.etaLow (H.ϖ (2 * P.k + 2) P.etaLow) (W1 s)
          (B'.microForcing s g) +
        H.ϖZ * XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (W1 s)
          (B'.microForcing s g) := by
  set η := P.etaLow with hηdef
  set ϖ0 := H.ϖ (2 * P.k) P.etaLow with hϖ0def
  set ϖ2 := H.ϖ (2 * P.k + 2) P.etaLow with hϖ2def
  have hϖ0 : 0 ≤ ϖ0 := (H.ϖ_pos _ _).le
  have hϖ2 : 0 ≤ ϖ2 := (H.ϖ_pos _ _).le
  have hηl : η ≤ etaBar B.r := etaLow_le_etaBar_bs P
  have hs0 : 0 ≤ s := hs.le
  have hW1l : IsMacroRegular η (W1 s) := isMacroRegular_mono_bs hηl hW1
  refine ⟨H.hasDerivAt_ZNormSq_bs (hloc.mono_eta hηl) s, ?_⟩
  -- the equation
  set A : MacroField := H.LEs B' s (W1 s) - H.K (W1 s) with hAdef
  set Bf : MacroField := H.LEs B' s W2 - H.LE W2 with hBfdef
  set Cf : MacroField := B'.microForcing s g with hCfdef
  have hdt : dtW W1 s + Df = (A + Bf) + Cf := by
    funext X
    have h := (hWeq X).deriv
    simp only [Pi.add_apply, Pi.sub_apply, hAdef, hBfdef, hCfdef, dtW, h]
    abel
  -- regularity of the pieces
  have hAr : IsMacroRegular η A := isMacroRegular_mono_bs hηl
    (isMacroRegular_sub_bs (H.LEs_isMacroRegular_bs hB hs hW1) (H.K_regular _).1)
  have hBr : IsMacroRegular η Bf := isMacroRegular_mono_bs hηl
    (isMacroRegular_sub_bs (H.LEs_isMacroRegular_bs hB hs hW2) hLEr)
  have hdtr : IsMacroRegular η (dtW W1 s) :=
    isMacroRegular_mono_bs hηl (hloc.isMacroRegular_bs s).2
  have hCc : ContDiff ℝ ∞ Cf := Background.CrossAux.contDiff_microForcing B Wt hB hs0 hg
  obtain ⟨Cx0, -, hCx0⟩ := Background.CrossAux.XnSq_microForcing_le B Q Wt hQ
    (even_two_mul P.k) η P.ν ϖ0 P.ν_pos P.ν_le_one hϖ0
  obtain ⟨Cx2, -, hCx2⟩ := Background.CrossAux.XnSq_microForcing_le B Q Wt hQ
    (even_two_mul (P.k + 1)) η P.ν ϖ2 P.ν_pos P.ν_le_one hϖ2
  have h0 := XnInner_dt_le_lw Wt P.k η hϖ0 hdt hdtr hAr hBr hDr hW1l hCc
    (hCx0 B' hB s hs0 g hg).1
  have h2 := XnInner_dt_le_lw Wt (P.k + 1) η hϖ2 hdt hdtr hAr hBr hDr hW1l hCc
    (hCx2 B' hB s hs0 g hg).1
  have e2 : 2 * (P.k + 1) = 2 * P.k + 2 := by ring
  rw [e2] at h2
  have hcoer := H.coercive_Z B' hB hR01 s hs0 (W1 s) hW1 hrad
  have hZ : H.ZNormSq (W1 s) = XnInner Wt (2 * P.k + 2) η ϖ2 (W1 s) (W1 s) +
      H.ϖZ * XnInner Wt (2 * P.k) η ϖ0 (W1 s) (W1 s) := rfl
  rw [hZ]
  have hϖZ := H.ϖZ_pos
  have h0' := mul_le_mul_of_nonneg_left h0 hϖZ.le
  change _ ≤ _ + (XnNorm Wt (2 * P.k + 2) η ϖ2 Bf + XnNorm Wt (2 * P.k + 2) η ϖ2 Df) *
      XnNorm Wt (2 * P.k + 2) η ϖ2 (W1 s) + H.ϖZ * ((XnNorm Wt (2 * P.k) η ϖ0 Bf +
      XnNorm Wt (2 * P.k) η ϖ0 Df) * XnNorm Wt (2 * P.k) η ϖ0 (W1 s)) + _ + _
  nlinarith

/-- **The macroscopic energy identity of (9.49)–(9.50)** (BCGJVY §9.5.1): along a solution of
(9.39) on `[0, T)`, at `s ∈ (0, T)` and for `R₀ ≥ R₀₁`,
`d/ds ‖W₁‖²_{Z^{2k+2}} = 2(⟨∂_sW₁, W₁⟩_{X^{2k+2}_{η_}} + ϖ'⟨∂_sW₁, W₁⟩_{X^{2k}_{η_}})` and, with
(9.8) (`coercive_Z`) for `(L_{E,s} − K_k)W₁` and Cauchy–Schwarz for `(L_{E,s} − L_E)W₂` and the
profile forcing,
`⟨∂_sW₁, W₁⟩_{X^{2k+2}} + ϖ'⟨∂_sW₁, W₁⟩_{X^{2k}} ≤ −λ₁‖W₁‖²_Z +
(‖(L_{E,s} − L_E)W₂‖_{X^{2k+2}} + ‖E‖_{X^{2k+2}})‖W₁‖_{X^{2k+2}} +
ϖ'(‖(L_{E,s} − L_E)W₂‖_{X^{2k}} + ‖E‖_{X^{2k}})‖W₁‖_{X^{2k}} +
⟨W₁, (−I₁, −I₂, I₂)(F̃_m)⟩_{X^{2k+2}} + ϖ'⟨W₁, (−I₁, −I₂, I₂)(F̃_m)⟩_{X^{2k}}`
(`E = (C̄_s³E_U, C̄_s³E_P, 0)`, all at `η_`). -/
theorem low_macro_core_lw (hQ : TransportAdmissible Q B.r) (H : MacroStability B Q Wt P)
    {B' : Background} (hB : B.Sibling B') (hR01 : H.R01 ≤ B'.R0) {ε₀ : ℝ}
    {W1hat W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} {T s : ℝ}
    (hW : IsMacroFamily (etaBar B.r) W1hat) (hsys : H.IsSystemOn B' ε₀ W1hat W1 Fm T)
    (hs : s ∈ Ioo 0 T) :
    HasDerivAt (fun τ ↦ H.ZNormSq (W1 τ))
      (2 * (XnInner Wt (2 * P.k + 2) P.etaLow (H.ϖ (2 * P.k + 2) P.etaLow) (dtW W1 s) (W1 s) +
        H.ϖZ * XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (dtW W1 s) (W1 s))) s ∧
    XnInner Wt (2 * P.k + 2) P.etaLow (H.ϖ (2 * P.k + 2) P.etaLow) (dtW W1 s) (W1 s) +
        H.ϖZ * XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (dtW W1 s) (W1 s) ≤
      -P.lam1 * H.ZNormSq (W1 s) +
        (H.X (2 * P.k + 2) P.etaLow (H.LEs B' s (H.A2 W1hat s) - H.LE (H.A2 W1hat s)) +
          H.X (2 * P.k + 2) P.etaLow (B'.errorMacro s)) * H.X (2 * P.k + 2) P.etaLow (W1 s) +
        H.ϖZ * ((H.X (2 * P.k) P.etaLow (H.LEs B' s (H.A2 W1hat s) - H.LE (H.A2 W1hat s)) +
          H.X (2 * P.k) P.etaLow (B'.errorMacro s)) * H.X (2 * P.k) P.etaLow (W1 s)) +
        XnInner Wt (2 * P.k + 2) P.etaLow (H.ϖ (2 * P.k + 2) P.etaLow) (W1 s)
          (B'.microForcing s (Fm s)) +
        H.ϖZ * XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (W1 s)
          (B'.microForcing s (Fm s)) := by
  have hrr : B'.r = B.r := by change B'.P.r = B.P.r; rw [hB.1]
  have hηl : P.etaLow ≤ etaBar B.r := etaLow_le_etaBar_bs P
  have hfam : IsMacroFamily (etaBar B.r) W1 := by rw [← hrr]; exact hsys.1
  have hloc : IsMacroFamilyLoc (etaBar B.r) W1 := by rw [← hrr]; exact hsys.2.2.2.2
  have hFm : IsRegularFamily (etaBar B.r) Fm := by rw [← hrr]; exact hsys.2.1
  have hA2 := H.A2_solves W1hat hW
  exact H.low_macro_core_gen_lw hQ hB hR01 hs.1 (hfam.2.1 s).1 (hfam.2.1 s).2 hloc
    (hA2.1.2.1 s).1 (H.LE_A2_regular_bs hW hs.1)
    (B.isMacroRegular_errorMacro_bs hB hs.1.le hηl)
    (isPhaseRegular_mono_bs hηl (hFm.isPhaseRegular s)) (hsys.2.2.2.1 s hs).1

end MacroStability

end KineticTheory.Implosion
