import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop96.DiffSystem
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaLow.LowMacro
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaBar.BarMicro
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaBar.BarNonlin

/-!
# Generic energy cores for the difference system (BCGJVY §9.6)

Part of `KineticTheory/Implosion/Bootstrap.lean`. The linear parts of the energy estimates of
§9.5.1–9.5.2, in the form needed for the difference system (9.73) (`MacroStability.DiffSystem`):

* the generic micro core `Background.micro_core_df`: Theorem 6.3 ((6.8b), `Lmic_estimate_loc'_bs`)
  along any regular family `g`, micro at `s`, solving `∂_sg = L_mic g − P_m[…F_M(W)] + R`,
  with the pairing `⟨(∂_s − L_mic)g, g⟩` split into `−⟨P_m[…F_M(W)], g⟩ + ⟨R, g⟩`;
* the corollaries for `DiffSystem` of the generic macro cores `low_macro_core_gen_lw`
  (`LowMacro.lean`, `Z`-energy, (9.50)) and `mix_deriv_core_gen_bs` (`Prop95Aux.lean`,
  `X^{2k}_{η_}`, (9.61a)), with `D = 0` (no profile error, Remark 9.10):
  `MacroStability.diff_low_macro_core_df`, `MacroStability.diff_mix_core_df`;
* the micro corollary `MacroStability.diff_micro_core_df` (`R = ε_s⁻¹N_Δ`) and the splitting of
  `⟨N_Δ, h⟩` into its eight pieces (`Background.YkInner_nonlinDiff_df`).
-/

open MeasureTheory Real Set Finset Filter
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion


variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}

/-- `0` is macro-regular. -/
theorem isMacroRegular_zero_df (η : ℝ) : IsMacroRegular η 0 :=
  ⟨contDiff_const, fun n => by simp⟩

namespace Background

/-- `YLin` is monotone in the weight. -/
theorem YLin.mono_df {B' : Background} {Wt : SpatialWeight} {s η η' : ℝ} (h : η ≤ η')
    {f : PhaseFn} (hf : YLin B' Wt s η' f) : YLin B' Wt s η f :=
  ⟨hf.1, fun a b => lt_of_le_of_lt (YNormSq_mono_lw h _) (hf.2 a b)⟩

/-- **The generic micro core** (BCGJVY Theorem 6.3, (6.8b), along a solution of
`∂_sg = L_mic g − P_m[(V·∇_X + 2d_M + d̃_M)F_M(W)] + R`): for a regular family `g`, micro at
`s > 0`, `ε_s ≤ 1`, a macro-regular `W` and a forcing `R` with finite `Y_η` norms of all
`D_{a,b}R`, `d/ds‖g‖²_{Y^k_η}` exists and
`½ d/ds‖g‖² + (2λ_η − Cε_s)‖g‖²_{Y^k_η} + C̄_γ/(6ε_s)‖g‖²_{Y^k_{Λ,η}} ≤
−⟨P_m[…F_M(W)], g⟩_{Y^k_η} + ⟨R, g⟩_{Y^k_η}`. -/
theorem micro_core_df (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)
    (hQ : TransportAdmissible Q B.r) (hgain : Q.gain ≤ 6) {Cγ ν : ℝ} (hCγ : 0 < Cγ)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (k : ℕ) {η : ℝ} (hη : η ≤ etaBar B.r)
    (hY : B.YCoerciveAt Q Wt Cγ ν k η) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ ε₀, 0 < ε₀ → ∀ g : ℝ → PhaseFn, IsRegularFamily η g →
      ∀ s, 0 < s → B'.projMicro s (g s) = g s → B'.eps Q ε₀ s ≤ 1 →
      ∀ (W : MacroField) (R : PhaseFn), IsMacroRegular η W → YLin B' Wt s η R →
      (∀ X V, HasDerivAt (fun τ => g τ X V)
        (B'.Lmic Q ε₀ s (g s) X V - B'.macroForcing s (B'.FM s W) X V + R X V) s) →
      HasDerivAt (fun τ => B'.YkNorm Wt τ ν k η (g τ) ^ 2)
          (deriv (fun τ => (B'.YkNormSq Wt τ ν k η (g τ)).toReal) s) s ∧
        1 / 2 * deriv (fun τ => (B'.YkNormSq Wt τ ν k η (g τ)).toReal) s +
            (2 * B.lamEta η - C * B'.eps Q ε₀ s) * B'.YkNorm Wt s ν k η (g s) ^ 2 +
            Cγ / (6 * B'.eps Q ε₀ s) * B'.YkLamNorm Q Wt s ν k η (g s) ^ 2 ≤
          -B'.YkInner Wt s ν k η (B'.macroForcing s (B'.FM s W)) (g s) +
            B'.YkInner Wt s ν k η R (g s) := by
  obtain ⟨C, hC⟩ := B.Lmic_estimate_loc'_bs Q Wt hQ hgain hCγ hν hν1 k hη hY
  refine ⟨C, fun B' hB ε₀ hε₀ g hg s hs hmic hε1 W R hW hR hder => ⟨?_, ?_⟩⟩
  · exact hasDerivAt_YkNorm_sq_bs B' Wt hg hs hν k
  · have hL := hC B' hB ε₀ hε₀ g hg s hs hmic hε1
    have hmf : YLin B' Wt s η (B'.macroForcing s (B'.FM s W)) :=
      macroForcing_ylin_lw B' Wt hs.le hW
    have hA : YLin B' Wt s η (fun X V => (-1) * B'.macroForcing s (B'.FM s W) X V) :=
      hmf.const_mul _
    have hfun : (fun X V => deriv (fun τ => g τ X V) s - B'.Lmic Q ε₀ s (g s) X V) =
        fun X V => (-1) * B'.macroForcing s (B'.FM s W) X V + R X V := by
      funext X V; rw [(hder X V).deriv]; ring
    rw [hfun, YkInner_add_bs B' Wt hs.le ν k hA hR (hg.isPhaseRegular s),
      YkInner_const_mul_bs B' Wt s ν k η hmf.1] at hL
    linarith

/-- **The splitting of `⟨N_Δ, h⟩`** into the eight pairings of §9.6, for arguments
phase-regular at `η̄` (`Y_η`-finiteness from `yfin_nonlinColl_bs`, `η ≤ η̄`). -/
theorem YkInner_nonlinDiff_df {B : Background} (Q : CollisionOperator) (Wt : SpatialWeight)
    {B' : Background} (hB : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) (ν : ℝ) (k : ℕ) {η : ℝ}
    (hη : η ≤ etaBar B.r) {a A b BM d D h : PhaseFn} (ha : IsPhaseRegular (etaBar B.r) a)
    (hA : IsPhaseRegular (etaBar B.r) A) (hb : IsPhaseRegular (etaBar B.r) b)
    (hBM : IsPhaseRegular (etaBar B.r) BM) (hd : IsPhaseRegular (etaBar B.r) d)
    (hD : IsPhaseRegular (etaBar B.r) D) (hh : IsPhaseRegular η h) :
    YLin B' Wt s η (B'.nonlinDiff_df Q s a A b BM d D) ∧
    B'.YkInner Wt s ν k η (B'.nonlinDiff_df Q s a A b BM d D) h =
      B'.YkInner Wt s ν k η (B'.nonlinColl Q s d a) h +
        B'.YkInner Wt s ν k η (B'.nonlinColl Q s d A) h +
        B'.YkInner Wt s ν k η (B'.nonlinColl Q s D a) h +
        B'.YkInner Wt s ν k η (B'.nonlinColl Q s D A) h +
        B'.YkInner Wt s ν k η (B'.nonlinColl Q s b d) h +
        B'.YkInner Wt s ν k η (B'.nonlinColl Q s b D) h +
        B'.YkInner Wt s ν k η (B'.nonlinColl Q s BM d) h +
        B'.YkInner Wt s ν k η (B'.nonlinColl Q s BM D) h := by
  have y : ∀ {f g : PhaseFn}, IsPhaseRegular (etaBar B.r) f → IsPhaseRegular (etaBar B.r) g →
      YLin B' Wt s η (B'.nonlinColl Q s f g) := fun hf hg =>
    (nonlinColl_ylin_bs Q Wt hB hs hf hg).mono_df hη
  have y1 := y hd ha; have y2 := y hd hA; have y3 := y hD ha; have y4 := y hD hA
  have y5 := y hb hd; have y6 := y hb hD; have y7 := y hBM hd; have y8 := y hBM hD
  have p2 := y1.add y2; have p3 := p2.add y3; have p4 := p3.add y4
  have p5 := p4.add y5; have p6 := p5.add y6; have p7 := p6.add y7
  refine ⟨p7.add y8, ?_⟩
  unfold nonlinDiff_df
  rw [YkInner_add_bs B' Wt hs ν k p7 y8 hh, YkInner_add_bs B' Wt hs ν k p6 y7 hh,
    YkInner_add_bs B' Wt hs ν k p5 y6 hh, YkInner_add_bs B' Wt hs ν k p4 y5 hh,
    YkInner_add_bs B' Wt hs ν k p3 y4 hh, YkInner_add_bs B' Wt hs ν k p2 y3 hh,
    YkInner_add_bs B' Wt hs ν k y1 y2 hh]

end Background

namespace MacroStability

/-- `‖0‖_{X^{2k+2}_η} = 0`. -/
theorem X_zero_two_df (H : MacroStability B Q Wt P) (η : ℝ) : H.X (2 * P.k + 2) η 0 = 0 := by
  have h := XnNorm_zero_df Wt (P.k + 1) η (H.ϖ (2 * P.k + 2) η)
  rwa [show 2 * (P.k + 1) = 2 * P.k + 2 by ring] at h

/-- The macroscopic equation of `DiffSystem` in the form of the generic cores (`D = 0`). -/
theorem DiffSystem.macro_eq_zero_df {H : MacroStability B Q Wt P} {B' : Background} {ε₀ : ℝ}
    {Wa Wb W1a W1b : ℝ → MacroField} {Fma Fmb : ℝ → PhaseFn}
    (hD : H.DiffSystem B' ε₀ Wa Wb W1a W1b Fma Fmb) {s : ℝ} (hs : 0 < s) (X : Vel 3) :
    HasDerivAt (fun τ => (fun τ => W1a τ - W1b τ) τ X)
      (H.LEs B' s (W1a s - W1b s) X - H.K (W1a s - W1b s) X +
        (H.LEs B' s (H.A2 Wa s - H.A2 Wb s) X - H.LE (H.A2 Wa s - H.A2 Wb s) X) +
        B'.microForcing s (fun Y U => Fma s Y U - Fmb s Y U) X - (0 : MacroField) X) s :=
  (hD.macro_eq s hs X).congr_deriv (by rw [Pi.zero_apply, sub_zero])

/-- **The `Z`-energy identity (9.49)–(9.50) for the difference system** (BCGJVY §9.6, `I_{L,M,·}`;
no profile error): `low_macro_core_gen_lw` with `W₁ = W₁_Δ`, `W₂ = W₂_Δ`, `g = F̃_{Δ,m}(s)`,
`D = 0`. -/
theorem diff_low_macro_core_df (hQ : TransportAdmissible Q B.r) (H : MacroStability B Q Wt P)
    {B' : Background} (hB : B.Sibling B') (hR01 : H.R01 ≤ B'.R0) {ε₀ : ℝ}
    {Wa Wb W1a W1b : ℝ → MacroField} {Fma Fmb : ℝ → PhaseFn}
    (hD : H.DiffSystem B' ε₀ Wa Wb W1a W1b Fma Fmb) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun τ => H.ZNormSq (W1a τ - W1b τ))
      (2 * (XnInner Wt (2 * P.k + 2) P.etaLow (H.ϖ (2 * P.k + 2) P.etaLow)
          (dtW (fun τ => W1a τ - W1b τ) s) (W1a s - W1b s) +
        H.ϖZ * XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow)
          (dtW (fun τ => W1a τ - W1b τ) s) (W1a s - W1b s))) s ∧
    XnInner Wt (2 * P.k + 2) P.etaLow (H.ϖ (2 * P.k + 2) P.etaLow)
          (dtW (fun τ => W1a τ - W1b τ) s) (W1a s - W1b s) +
        H.ϖZ * XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow)
          (dtW (fun τ => W1a τ - W1b τ) s) (W1a s - W1b s) ≤
      -P.lam1 * H.ZNormSq (W1a s - W1b s) +
        H.X (2 * P.k + 2) P.etaLow (H.LEs B' s (H.A2 Wa s - H.A2 Wb s) -
          H.LE (H.A2 Wa s - H.A2 Wb s)) * H.X (2 * P.k + 2) P.etaLow (W1a s - W1b s) +
        H.ϖZ * (H.X (2 * P.k) P.etaLow (H.LEs B' s (H.A2 Wa s - H.A2 Wb s) -
          H.LE (H.A2 Wa s - H.A2 Wb s)) * H.X (2 * P.k) P.etaLow (W1a s - W1b s)) +
        XnInner Wt (2 * P.k + 2) P.etaLow (H.ϖ (2 * P.k + 2) P.etaLow) (W1a s - W1b s)
          (B'.microForcing s (fun Y U => Fma s Y U - Fmb s Y U)) +
        H.ϖZ * XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (W1a s - W1b s)
          (B'.microForcing s (fun Y U => Fma s Y U - Fmb s Y U)) := by
  have hηl := etaLow_le_etaBar_bs P
  have h := H.low_macro_core_gen_lw (W1 := fun τ => W1a τ - W1b τ) hQ hB hR01 hs
    (hD.family.2.1 s).1 (hD.family.2.1 s).2 hD.loc (hD.W2_regular s).1 (hD.LE_regular s hs)
    (isMacroRegular_zero_df _) (isPhaseRegular_mono_bs hηl (hD.regular.isPhaseRegular s))
    (hD.macro_eq_zero_df hs)
  rw [H.X_zero_df, H.X_zero_two_df] at h
  simpa only [add_zero] using h

/-- **The `X^{2k}_{η_}` identity (9.59)–(9.61a) for the difference system** (BCGJVY (9.81);
no profile error): `mix_deriv_core_gen_bs` with `W₁ = W₁_Δ`, `W₂ = W₂_Δ`, `g = F̃_{Δ,m}(s)`,
`D = 0`. -/
theorem diff_mix_core_df (hQ : TransportAdmissible Q B.r) (H : MacroStability B Q Wt P)
    {B' : Background} (hB : B.Sibling B') (hR01 : H.R01 ≤ B'.R0) {ε₀ : ℝ}
    {Wa Wb W1a W1b : ℝ → MacroField} {Fma Fmb : ℝ → PhaseFn}
    (hD : H.DiffSystem B' ε₀ Wa Wb W1a W1b Fma Fmb) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun τ => H.X (2 * P.k) P.etaLow (W1a τ - W1b τ) ^ 2)
      (2 * XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow)
        (dtW (fun τ => W1a τ - W1b τ) s) (W1a s - W1b s)) s ∧
    XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow)
        (dtW (fun τ => W1a τ - W1b τ) s) (W1a s - W1b s) ≤
      -P.lam1 * H.X (2 * P.k) P.etaLow (W1a s - W1b s) ^ 2 +
        H.X (2 * P.k) P.etaLow (H.LEs B' s (H.A2 Wa s - H.A2 Wb s) -
          H.LE (H.A2 Wa s - H.A2 Wb s)) * H.X (2 * P.k) P.etaLow (W1a s - W1b s) +
        XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (W1a s - W1b s)
          (B'.microForcing s (fun Y U => Fma s Y U - Fmb s Y U)) := by
  have hηl := etaLow_le_etaBar_bs P
  have h := H.mix_deriv_core_gen_bs (W1 := fun τ => W1a τ - W1b τ) hQ hB hR01 hs
    (hD.family.2.1 s).1 (hD.family.2.1 s).2 hD.loc (hD.W2_regular s).1 (hD.LE_regular s hs)
    (isMacroRegular_zero_df _) (isPhaseRegular_mono_bs hηl (hD.regular.isPhaseRegular s))
    (hD.macro_eq_zero_df hs)
  rw [H.X_zero_df] at h
  simpa only [add_zero] using h

/-- **The micro identity for the difference system** (BCGJVY (9.75a), `I_{L,m,1}`): Theorem 6.3
along `F̃_{Δ,m}` at `(k, η)`, `η ≤ η̄`, with `⟨(∂_s − L_mic)F̃_{Δ,m}, F̃_{Δ,m}⟩ =
−⟨P_m[…F_M(W₁_Δ + W₂_Δ)], F̃_{Δ,m}⟩ + ε_s⁻¹⟨N_Δ, F̃_{Δ,m}⟩` (`N_Δ = nonlinDiff_df …`, split by
`Background.YkInner_nonlinDiff_df`). The regularity of `F̃ᵃ_m(s)`, `F̃ᵇ_m(s)` and of
`W₁ᵃ(s) + W₂ᵃ(s)`, `W₁ᵇ(s) + W₂ᵇ(s)` (from `IsSystem`, `A2_solves`) is assumed. -/
theorem diff_micro_core_df (hQ : TransportAdmissible Q B.r) (H : MacroStability B Q Wt P)
    (hgain : Q.gain ≤ 6) {Cγ ν : ℝ} (hCγ : 0 < Cγ) (hν : 0 < ν) (hν1 : ν ≤ 1) (k : ℕ) {η : ℝ}
    (hη : η ≤ etaBar B.r) (hY : B.YCoerciveAt Q Wt Cγ ν k η) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ ε₀, 0 < ε₀ →
      ∀ (Wa Wb W1a W1b : ℝ → MacroField) (Fma Fmb : ℝ → PhaseFn),
      H.DiffSystem B' ε₀ Wa Wb W1a W1b Fma Fmb → ∀ s, 0 < s → B'.eps Q ε₀ s ≤ 1 →
      IsPhaseRegular (etaBar B.r) (Fma s) → IsPhaseRegular (etaBar B.r) (Fmb s) →
      IsMacroRegular (etaBar B.r) (W1a s + H.A2 Wa s) →
      IsMacroRegular (etaBar B.r) (W1b s + H.A2 Wb s) →
      HasDerivAt (fun τ => B'.YkNorm Wt τ ν k η (fun Y U => Fma τ Y U - Fmb τ Y U) ^ 2)
          (deriv (fun τ => (B'.YkNormSq Wt τ ν k η
            (fun Y U => Fma τ Y U - Fmb τ Y U)).toReal) s) s ∧
        1 / 2 * deriv (fun τ => (B'.YkNormSq Wt τ ν k η
              (fun Y U => Fma τ Y U - Fmb τ Y U)).toReal) s +
            (2 * B.lamEta η - C * B'.eps Q ε₀ s) *
              B'.YkNorm Wt s ν k η (fun Y U => Fma s Y U - Fmb s Y U) ^ 2 +
            Cγ / (6 * B'.eps Q ε₀ s) *
              B'.YkLamNorm Q Wt s ν k η (fun Y U => Fma s Y U - Fmb s Y U) ^ 2 ≤
          -B'.YkInner Wt s ν k η
              (B'.macroForcing s (B'.FM s ((W1a s - W1b s) + (H.A2 Wa s - H.A2 Wb s))))
              (fun Y U => Fma s Y U - Fmb s Y U) +
            (B'.eps Q ε₀ s)⁻¹ * B'.YkInner Wt s ν k η
              (B'.nonlinDiff_df Q s (Fma s) (B'.FM s (W1a s + H.A2 Wa s)) (Fmb s)
                (B'.FM s (W1b s + H.A2 Wb s)) (fun Y U => Fma s Y U - Fmb s Y U)
                (B'.FM s ((W1a s - W1b s) + (H.A2 Wa s - H.A2 Wb s))))
              (fun Y U => Fma s Y U - Fmb s Y U) := by
  obtain ⟨C, hC⟩ := B.micro_core_df Q Wt hQ hgain hCγ hν hν1 k hη hY
  refine ⟨C, fun B' hB ε₀ hε₀ Wa Wb W1a W1b Fma Fmb hD s hs hε1 hFa hFb hWa hWb => ?_⟩
  set Fd : ℝ → PhaseFn := fun τ Y U => Fma τ Y U - Fmb τ Y U with hFd
  set WΔ := (W1a s - W1b s) + (H.A2 Wa s - H.A2 Wb s) with hWΔ
  have hWΔr : IsMacroRegular (etaBar B.r) WΔ :=
    Background.isMacroRegular_add_bs (hD.family.2.1 s).1 (hD.W2_regular s).1
  have hFM : ∀ {w : MacroField}, IsMacroRegular (etaBar B.r) w →
      IsPhaseRegular (etaBar B.r) (B'.FM s w) := fun hw =>
    (B'.isRegularFamily_FM_rf hw).isPhaseRegular s
  have hreg : IsRegularFamily η Fd := hD.regular.mono_bs hη
  obtain ⟨hNy, hNe⟩ := Background.YkInner_nonlinDiff_df Q Wt hB hs.le ν k hη hFa (hFM hWa) hFb
    (hFM hWb) (hD.regular.isPhaseRegular s) (hFM hWΔr) (hreg.isPhaseRegular s)
  have hR := hNy.const_mul (B'.eps Q ε₀ s)⁻¹
  have h := hC B' hB ε₀ hε₀ Fd hreg s hs (hD.micro s hs.le) hε1 WΔ _
    (isMacroRegular_mono_bs hη hWΔr) hR (hD.micro_eq s hs)
  rw [Background.YkInner_const_mul_bs B' Wt s ν k η hNy.1] at h
  exact h

end MacroStability

end KineticTheory.Implosion

end
