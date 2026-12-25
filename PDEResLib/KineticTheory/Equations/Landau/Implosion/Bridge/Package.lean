import PDEResLib.KineticTheory.Equations.Landau.Implosion.Bridge.MomentIdentity.MacroIdentity
import PDEResLib.KineticTheory.Equations.Landau.Implosion.Bridge.A2.A2Main
import PDEResLib.KineticTheory.Equations.Landau.Implosion.Construction.Theorem11

/-!
# The bridge to part B: the macroscopic package and Theorem 1.1

Part of `KineticTheory/Equations/Landau/Implosion/Bridge.lean`. Section 5: the moment identity and `A₂`
(`bridge_macro_identity`, `exists_bridgeA2`, both proved), the package
`bridgeMacro : MacroStability` and `bridge_initialSupport`; section 6: `BridgeLocalWellPosed`
and `landau_implosion_of_assumptions`.
-/

open PDEResLib (bracket bracket_pos continuous_bracket_rpow one_le_bracket)
open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff ComplexConjugate Laplacian

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open FluidEquations.CompressibleEuler.Implosion (ImplodingProfile R3)
open FluidEquations.CompressibleEuler.Implosion.LinearStability (St5 embL embed opE partUL compL
  topInner embL_u embL_3 embL_4 opE_embed radialTest IsRealField IsRadialField xInner xNormSq
  l2Inner wInner Phi1Weight IsRadialCutoff limBg LEs LE coercivity_strong_LE
  exists_mul_integral_closedBall_norm_sq_le lamEta_pos xInner_self_eq uIdx wNormSq wt
      continuous_wInner
  integrable_wInner hasCompactSupport_pd contDiff_pd ofRad ofRadL XC one_le_Rs inner_eq_sum
  continuous_wNormSq' wNormSq_nonneg norm_wInner_le_amgm wInner_self hasCompactSupport_opE
  contDiff_LEs_sub_LE LEs_sub_LE_le hasCompactSupport_lapIter lap_eq_laplacian
  coercivity_critical_varpi)
open FluidEquations.CompressibleEuler.Implosion.LinearStability renaming etaBar → etaBarB
open FluidEquations.CompressibleEuler.Implosion.LinearStability (jet jet_mono contDiff_opE
 coeffSmooth_modBg coeffSmooth_limBg jet_LEs_le jet_LE_le contDiff_cutoffR inner_ofRad
 norm_ofRad_sq)
open FluidEquations.CompressibleEuler.Implosion (cutoffR)

/-! ### 5. The macroscopic package

The moment identity (3.11) (`bridge_macro_identity`, proved) and the map `A₂` with all its fields
(`exists_bridgeA2`, proved: construction in `Bridge/A2*.lean`, `A2_uniform` in
`Bridge/A2/A2Uniform.lean`). -/

section Gaps

/-- **(3.11)** for `L_{E,s} = eulerOp B'.euler s` (BCGJVY Appendix A.2): the velocity moments
`F_E` of the perturbation equation (2.23b) satisfy the linearized Euler system with the forcing
`(−I₁, −I₂, I₂)(P_m F̃)` and the profile error.

**Proved** (`MacroId.macro_identity_main`, `Bridge/MomentIdentity/MacroIdentity.lean` and its helper files
`Bridge/Macro*.lean`): `M₁^{1/2}·residual = (∂_s + T)(M₁^{1/2}F̃) − ε_s⁻¹(collision terms) + E_M`;
the collision moments vanish by conservation, `E_M` gives `C̄_s³(E_U, E_P, 0)`, and the moments of
`(∂_s + T)(M₁^{1/2}F̃)` are computed by differentiation under the integral (time: regular family
bounds uniform in time; space: `FMAux.LDX`), integration by parts in `V`, the Gaussian moments of
the macroscopic part `M₁^{1/2}F_M(F_E F̃)` (Lemma A.2) and the micro free transport `I₁, I₂`. -/
theorem bridge_macro_identity (B : KineticTheory.Implosion.Background) (Q : CollisionOperator) :
    ∀ B', B.Sibling B' → ∀ (ε₀ : ℝ) (Ft : ℝ → PhaseFn),
      IsRegularFamily (etaBar B.r) Ft →
      ∀ s, 0 < s → ∀ X,
        deriv (fun τ => B'.FE τ (Ft τ) X) s - stdLEs B' s (B'.FE s (Ft s)) X -
            B'.microForcing s (B'.projMicro s (Ft s)) X + B'.errorMacro s X =
          B'.FE s (B'.residual Q ε₀ Ft s) X :=
  fun B' _ ε₀ _ hF _ hs X => MacroId.macro_identity_main B' Q ε₀ hF hs X

variable (P : ImplodingProfile) {γ : ℝ} (hadm : Admissible γ P.r) (hc : LandauCoercive γ)
  (ht : LandauTrilinear γ)

/-- **Proposition 4.6 (c)** for `K = stdKop`: `‖Kf‖_{X^{2k+6}_{η_}} ≲ ‖f‖_{X⁰_{η_}}` (proved:
`K f` is the real part of `Σᵢ cᵢhᵢ`, `XnNorm_st5ToMacro`, the triangle inequality in part B's
`X^{2k+6}_{ℂ,η_}`, and Cauchy–Schwarz `abs_pair0_le` for `cᵢ = M⟨gᵢ, f⟩_{X⁰_{η_}}`). -/
theorem bridge_K_bound : ∃ C : ℝ, ∀ f, IsMacroRegular (etaBar P.r) f →
    XnNorm (stdWt P) (2 * stdK P + 6) (stdEtaLow P γ) (stdData P hadm).ϖ (stdKop P hadm f) ≤
      C * XnNorm (stdWt P) 0 (stdEtaLow P γ) (stdData P hadm).ϖ f := by
  set p := (stdWeight P).par (stdEtaLow P γ) (stdData P hadm).ϖ (stdData P hadm).ϖ_pos
  set G : Fin (stdData P hadm).N → ℝ := fun i => √(∫ X, bracket X ^ (stdEtaLow P γ) *
    wNormSq (((stdData P hadm).g i : R3 → St5) X))
  set Hn : Fin (stdData P hadm).N → ℝ := fun i =>
    ‖(ofRad ((stdData P hadm).h i) :
      XC p (2 * stdK P + 6))‖
  refine ⟨∑ i, (stdData P hadm).M * G i * Hn i, fun f hf => ?_⟩
  have hη : (stdEtaLow P γ) ≤ etaBar P.r := (stdEtaLow_mem P hadm).2.le
  have hfi := integrable_macroPair_of_regular hη hf
  have hfc : Continuous f := hf.1.continuous
  set F := ∫ X, bracket X ^ (stdEtaLow P γ) * macroPair id id f f X
  have hF0 : 0 ≤ F := integral_nonneg fun X => mul_nonneg (Real.rpow_pos_of_pos
    (bracket_pos X) _).le
    (macroPair_self_nonneg f X)
  have hX0 : √F ≤ XnNorm (stdWt P) 0 (stdEtaLow P γ) (stdData P hadm).ϖ f := by
    rw [XnNorm, XnInner_zero_eq, l2Inner_macroToSt5, RCLike.re_to_complex, Complex.ofReal_re]
    exact Real.sqrt_le_sqrt (by nlinarith [(stdData P hadm).ϖ_pos])
  set c := kCoef (stdEtaLow P γ) (stdData P hadm).M (stdData P hadm).g f
  set W : radialTest := ∑ i, ((c i : ℝ) : ℂ) • (stdData P hadm).h i
  have hWreal : IsRealField (W : R3 → St5) := by
    intro X k
    simp only [W, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      ((stdData P hadm).real_supp _).2.1 X k, mul_zero]
    simp
  have hK : stdKop P hadm f = st5ToMacro (W : R3 → St5) := finRankK_eq _ _ _ _ f
  have hn : 1 ≤ 2 * stdK P + 6 := by omega
  rw [hK, stdWt, XnNorm_st5ToMacro (stdWeight P) hn (stdEtaLow P γ) (stdData P hadm).ϖ_pos W hWreal]
  have hofRad : (ofRad W :
      XC p (2 * stdK P + 6)) =
      ∑ i, ((c i : ℝ) : ℂ) • ofRad
        ((stdData P hadm).h i) := by
    change ofRadL p _ W = _
    simp only [W, map_sum, map_smul]
    rfl
  have hc : ∀ i, |c i| ≤ (stdData P hadm).M * G i * √F := by
    intro i
    simp only [c, kCoef]
    rw [pair0Ext_apply (stdEtaLow P γ) _ _ hfc, abs_mul, abs_of_nonneg (stdData P hadm).M_nonneg,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_pair0_le (stdEtaLow P γ)
      ((stdData P hadm).g i).2.1.continuous ((stdData P hadm).g i).2.2.1 hfc hfi)
      (stdData P hadm).M_nonneg
  have hC0 : 0 ≤ ∑ i, (stdData P hadm).M * G i * Hn i := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (stdData P hadm).M_nonneg (Real.sqrt_nonneg _)) (norm_nonneg _)
  rw [hofRad]
  calc ‖∑ i, ((c i : ℝ) : ℂ) • (ofRad
        ((stdData P hadm).h i) : XC p
          (2 * stdK P + 6))‖
      ≤ ∑ i, |c i| * Hn i := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ i, (stdData P hadm).M * G i * √F * Hn i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)
    _ = (∑ i, (stdData P hadm).M * G i * Hn i) * √F := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (∑ i, (stdData P hadm).M * G i * Hn i) *
          XnNorm (stdWt P) 0 (stdEtaLow P γ) (stdData P hadm).ϖ f :=
        mul_le_mul_of_nonneg_left hX0 hC0

/-- **(9.8)**: `⟨(L_{E,s} − K_k) f, f⟩_Z ≤ −λ₁ ‖f‖²_Z`.

Source: `CompactData.dissip` ((4.18) in `X^{2k}_{η_}`, part B `compact_perturbation`) and
`CompactData.top` ((4.5a) in `X^{2k+2}_{η_}`, part B `coercivity_strong`), via
`macroToSt5_eulerOp`; then `Z = X^{2k+2} + ϖ_Z X^{2k}` with `ϖ_Z` large absorbs the localized
term and `⟨K f, f⟩_{X^{2k+2}}` (paper, proof of (9.8)); `λ₁ < λ_{η_}` gives the slack.

Part B's estimates hold for `R₀ ≥ R₀₁` (the threshold of the weight condition (4.2a),
`Phi1Weight.R01`); the statement is restricted accordingly (`stdR01 P ≤ B'.R0`, matching the
field `MacroStability.R01` added 2026-11-16; Theorem 9.2 uses `R₀ = δ^{−ℓ_r} → ∞`, so this only
costs smallness of `δ`).

**Proved**: `coercive_test` on real radial test fields, then the cutoff approximation
`fₙ = χ(X/(n+1)) f` (`tendsto_XnInner_cut`; `K fₙ = K f` for large `n`). -/
theorem bridge_coercive_Z : ∃ ϖZ : ℝ, 0 < ϖZ ∧
    ∀ B', (stdBackground P).Sibling B' → stdR01 P ≤ B'.R0 → ∀ s, 0 ≤ s → ∀ f,
      IsMacroRegular (etaBar P.r) f → IsRadialMacro f →
      XnInner (stdWt P) (2 * stdK P + 2) (stdEtaLow P γ) (stdData P hadm).ϖ
          (stdLEs B' s f - stdKop P hadm f) f +
        ϖZ * XnInner (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ
          (stdLEs B' s f - stdKop P hadm f) f ≤
      -(stdParams P hadm hc ht).lam1 *
        (XnInner (stdWt P) (2 * stdK P + 2) (stdEtaLow P γ) (stdData P hadm).ϖ f f +
          ϖZ * XnInner (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ f f) := by
  obtain ⟨ϖZ, hϖZ, htest⟩ := coercive_test P hadm hc ht
  refine ⟨ϖZ, hϖZ, fun B' hB' hR s hs f hf hr => ?_⟩
  have hχ := isRadialCutoff_stdCutoff P
  have hη : stdEtaLow P γ ≤ etaBar P.r := (stdEtaLow_mem P hadm).2.le
  have hK : IsMacroRegular (etaBar P.r) (stdKop P hadm f) :=
    (finRankK_regular _ _ _ _ (etaBar P.r) f).1
  have hL := admOp_stdLEs P hB' hs
  have t1 := tendsto_XnInner_cut hχ hL admOp_id (stdWt P) (2 * stdK P + 2) hη
    (stdData P hadm).ϖ hf hK (Implosion.isMacroRegular_zero_df _)
  have t2 := tendsto_XnInner_cut hχ hL admOp_id (stdWt P) (2 * stdK P) hη
    (stdData P hadm).ϖ hf hK (Implosion.isMacroRegular_zero_df _)
  have t3 := tendsto_XnInner_cut hχ admOp_id admOp_id (stdWt P) (2 * stdK P + 2) hη
    (stdData P hadm).ϖ hf (Implosion.isMacroRegular_zero_df _) (Implosion.isMacroRegular_zero_df _)
  have t4 := tendsto_XnInner_cut hχ admOp_id admOp_id (stdWt P) (2 * stdK P) hη
    (stdData P hadm).ϖ hf (Implosion.isMacroRegular_zero_df _) (Implosion.isMacroRegular_zero_df _)
  simp only [id, sub_zero] at t1 t2 t3 t4
  refine le_of_tendsto_of_tendsto (t1.add (t2.const_mul ϖZ))
    ((t3.add (t4.const_mul ϖZ)).const_mul _) ?_
  filter_upwards [stdKop_cutApprox_eventually P hadm hf.1] with n hn
  obtain ⟨hmem, hreal⟩ := macroToSt5_cutApprox_mem hχ hf.1 hr n
  have h := (htest B' hB' hR s hs _ hmem hreal).1
  rw [st5ToMacro_macroToSt5, hn] at h
  exact h

/-- **(4.18) in `X^{2k}_{η_}` alone** (BCGJVY (9.61a)): `⟨(L_{E,s} − K_k) f, f⟩_{X^{2k}_{η_}} ≤
−λ₁ ‖f‖²_{X^{2k}_{η_}}` for `R₀ ≥ R₀₁` (part B `CompactData.dissip`, `λ₁ < λ_{η_}`). -/
theorem bridge_coercive_low : ∀ B', (stdBackground P).Sibling B' → stdR01 P ≤ B'.R0 → ∀ s, 0 ≤ s →
    ∀ f, IsMacroRegular (etaBar P.r) f → IsRadialMacro f →
      XnInner (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ
          (stdLEs B' s f - stdKop P hadm f) f ≤
        -(stdParams P hadm hc ht).lam1 *
          XnInner (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ f f := by
  intro B' hB' hR s hs f hf hr
  obtain ⟨ϖZ, -, htest⟩ := coercive_test P hadm hc ht
  have hχ := isRadialCutoff_stdCutoff P
  have hη : stdEtaLow P γ ≤ etaBar P.r := (stdEtaLow_mem P hadm).2.le
  have hK : IsMacroRegular (etaBar P.r) (stdKop P hadm f) :=
    (finRankK_regular _ _ _ _ (etaBar P.r) f).1
  have t2 := tendsto_XnInner_cut hχ (admOp_stdLEs P hB' hs) admOp_id (stdWt P) (2 * stdK P) hη
    (stdData P hadm).ϖ hf hK (Implosion.isMacroRegular_zero_df _)
  have t4 := tendsto_XnInner_cut hχ admOp_id admOp_id (stdWt P) (2 * stdK P) hη
    (stdData P hadm).ϖ hf (Implosion.isMacroRegular_zero_df _) (Implosion.isMacroRegular_zero_df _)
  simp only [id, sub_zero] at t2 t4
  refine le_of_tendsto_of_tendsto t2 (t4.const_mul _) ?_
  filter_upwards [stdKop_cutApprox_eventually P hadm hf.1] with n hn
  obtain ⟨hmem, hreal⟩ := macroToSt5_cutApprox_mem hχ hf.1 hr n
  have h := (htest B' hB' hR s hs _ hmem hreal).2
  rw [st5ToMacro_macroToSt5, hn] at h
  exact h

/-- **(4.5c), corrected**, at the critical exponent `η̄`, for `R₀ ≥ R₀₁`.

BCGJVY's (4.5c) is false as printed (erratum found in part B): for the modified profile
`C̄_s = R_s^{−r+1}` in the far field, so (4.16) has the error `⟨X⟩^{−r} + R_s^{−r+1}⟨X⟩^{−1}`,
and part B's `coercivity_critical` proves (4.5c) with the right side
`C ∫ (⟨X⟩^{η̄−r} + R_s^{−r+1}⟨X⟩^{η̄−1})|W|²` for `R₀ ≥ R₀₁`. This corrected form is now the form
of `MacroStability.critical` (2026-11-16); in the `η̄`-energy estimate of Prop. 9.5 the extra term
is `≲ R_s^{−r+1}‖W‖²_{X⁰_{η̄}}` with `∫₀^∞ R_s^{−r+1} ds < ∞` (`integral_Rs_rpow_le`).

**Proved**: `critical_test` (`CompactData.crit`, from `coercivity_critical_varpi`, part B's
proof for every `ϖ > 0`), then the cutoff approximation (`tendsto_XnInner_cut`,
`tendsto_wL2_cut`). -/
theorem bridge_critical : ∃ C : ℝ, ∀ B', (stdBackground P).Sibling B' → stdR01 P ≤ B'.R0 →
    ∀ s, 0 ≤ s → ∀ f, IsMacroRegular (etaBar P.r) f → IsRadialMacro f →
    XnInner (stdWt P) (2 * stdK P + 2) (etaBar P.r) (stdData P hadm).ϖ (stdLEs B' s f) f ≤
      C * ∫ X, (bracket X ^ (etaBar P.r - P.r) + B'.Rs s ^ (-P.r + 1) * bracket X ^ (etaBar P.r -
          1)) *
        (‖(f X).1‖ ^ 2 + (f X).2.1 ^ 2 + (f X).2.2 ^ 2) := by
  obtain ⟨C, hC⟩ := critical_test P hadm
  refine ⟨C, fun B' hB' hR s hs f hf hr => ?_⟩
  have hχ := isRadialCutoff_stdCutoff P
  have t1 := tendsto_XnInner_cut hχ (admOp_stdLEs P hB' hs) admOp_id (stdWt P)
    (2 * stdK P + 2) le_rfl (stdData P hadm).ϖ hf (Implosion.isMacroRegular_zero_df _)
    (Implosion.isMacroRegular_zero_df _)
  simp only [id, sub_zero] at t1
  set w : Vel 3 → ℝ := fun X =>
    bracket X ^ (etaBar P.r - P.r) + B'.Rs s ^ (-P.r + 1) * bracket X ^ (etaBar P.r - 1)
  have hw : Continuous w := (continuous_bracket_rpow _).add (continuous_const.mul
    (continuous_bracket_rpow _))
  have hRs : 0 ≤ B'.Rs s ^ (-P.r + 1) := Real.rpow_nonneg (by
    have := one_le_Rs P B'.one_le_R0 hs
    rw [B'.Rs_eq, hB'.1]; exact zero_le_one.trans this) _
  have hw0 : ∀ X, 0 ≤ w X := fun X => add_nonneg (Real.rpow_pos_of_pos (bracket_pos X) _).le
    (mul_nonneg hRs (Real.rpow_pos_of_pos (bracket_pos X) _).le)
  have hi : Integrable fun X => w X * qsq (f X) := by
    have h0 : Integrable fun X => bracket X ^ (etaBar P.r) * ‖f X‖ ^ 2 := by
      have := hf.2 0
      simp only [CharP.cast_eq_zero, mul_zero, add_zero, norm_iteratedFDeriv_zero] at this
      exact CutoffDensity.integrable_of_lintegral_ofReal ((continuous_bracket_rpow _).mul
        (hf.1.continuous.norm.pow 2)) (fun X => mul_nonneg
          (Real.rpow_pos_of_pos (bracket_pos X) _).le (sq_nonneg _)) this
    refine (h0.const_mul (3 * (1 + B'.Rs s ^ (-P.r + 1)))).mono'
      (hw.mul (continuous_qsq.comp hf.1.continuous)).aestronglyMeasurable
      (Eventually.of_forall fun X => ?_)
    have hj1 := one_le_bracket X
    have hq0 : 0 ≤ qsq (f X) := by unfold qsq; positivity
    have h1 : bracket X ^ (etaBar P.r - P.r) ≤ bracket X ^ (etaBar P.r) :=
      Real.rpow_le_rpow_of_exponent_le hj1 (by linarith [P.one_lt_r])
    have h2 : bracket X ^ (etaBar P.r - 1) ≤ bracket X ^ (etaBar P.r) :=
      Real.rpow_le_rpow_of_exponent_le hj1 (by linarith)
    have h3 : w X ≤ (1 + B'.Rs s ^ (-P.r + 1)) * bracket X ^ (etaBar P.r) := by
      simp only [w]; nlinarith [mul_le_mul_of_nonneg_left h2 hRs]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 X) hq0)]
    have h4 := qsq_le (f X)
    have hJ : 0 ≤ bracket X ^ (etaBar P.r) := (Real.rpow_pos_of_pos (bracket_pos X) _).le
    calc w X * qsq (f X) ≤ ((1 + B'.Rs s ^ (-P.r + 1)) * bracket X ^ (etaBar P.r)) *
          (3 * ‖f X‖ ^ 2) := mul_le_mul h3 h4 hq0 (by positivity)
      _ = _ := by ring
  have t2 := tendsto_wL2_cut hχ hw hf.1.continuous hw0 hi
  refine le_of_tendsto_of_tendsto' t1 (t2.const_mul C) fun n => ?_
  obtain ⟨hmem, hreal⟩ := macroToSt5_cutApprox_mem hχ hf.1 hr n
  have h := hC B' hB' hR s hs _ hmem hreal
  rw [st5ToMacro_macroToSt5] at h
  exact h

/-- **Proposition 4.10** at even orders `n = 2m`:
`‖(L_{E,s} − L_E) f‖_{X^{2m}_η} ≲ R_s^{−r+(η−η_)/2} ‖f‖_{X^{2m+1}_η}`.

Source: part B `LEs_sub_LE_le` (squared form,
`‖·‖²_{X^{2k}_{η̲}} ≲ R_s^{−2r+η̲−η}‖·‖²_{X^{2k+1}_η}`, uniform in `R₀ ≥ 1`) with `η̲ = η`,
since `R_s^{−r} ≤ R_s^{−r+(η−η_)/2}` for `η ≥ η_`, via `macroToSt5_eulerOp`.

Part B proves the even orders only; the field `MacroStability.error` is restricted to even
orders accordingly (2026-11-16; Props. 9.5–9.6 use `n = 2k, 2k + 2`), so the former gap "odd `n`"
is gone.

**Proved**: `bridge_error_test` (all `n = 2j`, including `n = 0` via `XnInner_zero_eq`), then
the cutoff approximation (`tendsto_XnInner_cut` for the admissible operator
`L_{E,s} − L_E`). -/
theorem bridge_error : ∀ (m : ℕ) (η : ℝ), η ∈ Icc (stdEtaLow P γ) (etaBar P.r) → ∃ C : ℝ,
    ∀ B', (stdBackground P).Sibling B' → ∀ s, 0 ≤ s → ∀ f, IsMacroRegular (etaBar P.r) f →
      IsRadialMacro f →
      XnNorm (stdWt P) (2 * m) η (stdData P hadm).ϖ (stdLEs B' s f - stdLE P f) ≤
        C * B'.Rs s ^ (-P.r + (η - stdEtaLow P γ) / 2) *
          XnNorm (stdWt P) (2 * m + 1) η (stdData P hadm).ϖ f := by
  intro m η hη
  obtain ⟨C, hC⟩ := bridge_error_test P hadm m η hη
  refine ⟨C, fun B' hB' s hs f hf hr => ?_⟩
  have hχ := isRadialCutoff_stdCutoff P
  have hD := (admOp_stdLEs P hB' hs).sub (admOp_stdLE P)
  have t1 := tendsto_XnInner_cut hχ hD hD (stdWt P) (2 * m) hη.2 (stdData P hadm).ϖ hf
    (Implosion.isMacroRegular_zero_df _) (Implosion.isMacroRegular_zero_df _)
  have t2 := tendsto_XnInner_cut hχ admOp_id admOp_id (stdWt P) (2 * m + 1) hη.2
    (stdData P hadm).ϖ hf (Implosion.isMacroRegular_zero_df _) (Implosion.isMacroRegular_zero_df _)
  simp only [id, sub_zero] at t1 t2
  refine le_of_tendsto_of_tendsto' t1.sqrt (t2.sqrt.const_mul _) fun n => ?_
  obtain ⟨hmem, hreal⟩ := macroToSt5_cutApprox_mem hχ hf.1 hr n
  have h := hC B' hB' s hs _ hmem hreal
  rw [st5ToMacro_macroToSt5] at h
  exact h

/-- **The map `A₂`** (9.4)–(9.5) with (9.43a), Lemma 9.8, (9.44a) and the support (9.4d).

Source: part B `macro_linear_stability` (the semigroups `e^{sL_E}`, the finite-rank unstable
projection `Q` with `‖e^{sL_E}(1 − Q)‖ ≲ e^{−λ_s s}`, the compact `K_k`): `W₂(s) =
−∫_s^∞ e^{(s−s')L_E} Q K W₁(s') ds' + ∫_0^s e^{(s−s')L_E}(1 − Q) K W₁(s') ds'` (with the cutoff
of (9.4a) for (9.4d)).

**Proved** (W14-BR4/BR5, W15-BR6; `A2.exists_A2_full`). Part B's semigroups act on the
abstract completions `X^{2k}_{ℂ,η}`; the bridge represents them as functions (`A2Repr`, `A2Eval`),
realizes the orbits `e^{sL_E}hᵢ` of the finitely many test fields of `K` as jointly `C^∞`
functions of `(s, X)` (`A2OrbitFun`, extended to `s < 0` by Borel series,
`Toolkit/Calculus/{Borel, SmoothGluing}`), which vanish off a fixed ball on bounded time
intervals (outward finite speed, `A2Speed`); Lemma 9.8 is `A2Linear.exists_unstable_correction`
(canonical, hence `A2_sub`); `A2_uniform` (all space orders, all time derivatives) follows from a
closed formula for `∂ₛʲA₂` and pointwise bounds on that ball (`A2Uniform`).

**Corrected 2026-11-17 (user decision; W12-BR3 found the earlier statement unprovable): the
hypothesis of `A2_uniform` now carries the decay of the input.** Reason for the change:
`A2_bound` pins down the unstable part of `A₂(W₁)(0)` whenever
`M := sup_{s ≥ 0} e^{(2/3)ωs}‖W₁(s)‖_{X^{2k}_{η_}} < ∞`: two solutions of
`∂_s W = L_E W + K W₁` decaying like `e^{−λ_s s}` differ by an orbit `e^{sL_E}d` decaying at that
rate, so `d` has no component on `ran Q` (all of whose eigenvalues have `Re z > −λ_s`). Hence,
for an eigenvector `ψ` of `L_E^*` with eigenvalue `z̄`, `⟨ψ, A₂(W₁)(0)⟩ = −∫₀^∞ e^{−zs'}⟨ψ, K
W₁(s')⟩ ds'`.
Note `K^*ψ ≠ 0` (otherwise `z̄` would be an eigenvalue of the dissipative `(L_E − K)^*` with
`Re z > −λ_η`), so take `W₁(s) = a(s) f` with `f` a real radial test field, `⟨ψ, K f⟩ ≠ 0`,
`‖f‖_{X^{2k}_{η_}} = 1`, `|a| ≤ 1` smooth and supported in `[0, S + 1]`: `W₁` is a macro family
with `‖W₁(s)‖_{X^{2k}_{η_}} ≤ 1` and `M < ∞`. If `L_E` has an eigenvalue with
`−λ_s < Re z ≤ 0`, choosing `a(s') ≈ cos(Im z s' + φ)` on `[0, S]` gives
`|∫₀^∞ e^{−zs'} a(s') ds'| ≳ S → ∞`, contradicting the uniform bound of `A2_uniform` (`n = 2k`,
`j = 0`, `T = 0`; `X^{2k}_{η̄} ⊂ X^{2k}_{η_}`). Part B does not exclude such eigenvalues (the
unstable projection collects all spectrum with `Re z > −λ_s`), so the statement holds only under
an unproved spectral condition (all unstable eigenvalues have `Re z > 0`).

**Correction made** (matching the ball (9.36), where `‖W₁(s)‖ < (δe^{−ωs})^{2/3}`, `δ < 1`, as
used by `exists_fixedPoint_bs`): in `A2_uniform` (here and in `MacroStability.A2_uniform`) replace
`XnNorm … (W1 s) ≤ 1` by `Real.exp (2 / 3 * omega γ P.r * s) * XnNorm … (W1 s) ≤ 1`. Then
`|W_{2,u}(0)| ≲ ∫₀^∞ e^{(λ_s+ε)s'} e^{−(2/3)ωs'} ds' < ∞` uniformly and the paper's (9.4) works. -/
theorem exists_bridgeA2 : ∃ A2 : (ℝ → MacroField) → ℝ → MacroField,
    (∀ W1, IsMacroFamily (etaBar P.r) W1 →
      IsMacroFamily (etaBar P.r) (A2 W1) ∧ IsMacroFamilyLoc (etaBar P.r) (A2 W1) ∧
      ∀ s, 0 < s → ∀ X,
        HasDerivAt (fun τ => A2 W1 τ X) (stdLE P (A2 W1 s) X + stdKop P hadm (W1 s) X) s) ∧
    (∃ C : ℝ, ∀ W1, IsMacroFamily (etaBar P.r) W1 → ∀ M : ℝ,
      (∀ s, 0 ≤ s → Real.exp (2 / 3 * omega γ P.r * s) *
        XnNorm (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ (W1 s) ≤ M) →
      ∀ s, 0 ≤ s →
        XnNorm (stdWt P) (2 * stdK P + 6) (stdEtaLow P γ) (stdData P hadm).ϖ (A2 W1 s) ≤
          C * Real.exp (-((stdParams P hadm hc ht).lamS * s)) * M) ∧
    (∀ n : ℕ, ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ W1, IsMacroFamily (etaBar P.r) W1 →
      (∀ s, 0 ≤ s → XnNorm (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ (W1 s) ≤
        (δ * Real.exp (-(omega γ P.r * s))) ^ (2 / 3 : ℝ)) →
      XnNorm (stdWt P) n (etaBar P.r) (stdData P hadm).ϖ (A2 W1 0) ≤ C * δ ^ (2 / 3 : ℝ)) ∧
    (∀ (n j : ℕ) (T : ℝ) (Min : ℕ → ℝ), ∃ C : ℝ, ∀ W1, IsMacroFamily (etaBar P.r) W1 →
      (∀ s, 0 ≤ s → Real.exp (2 / 3 * omega γ P.r * s) *
        XnNorm (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ (W1 s) ≤ 1) →
      (∀ i < j, ∀ s ∈ Icc 0 T,
        XnNorm (stdWt P) 0 (etaBar P.r) (stdData P hadm).ϖ (iterDtW i W1 s) ≤ Min i) →
      ∀ s ∈ Icc 0 T, XnNorm (stdWt P) n (etaBar P.r) (stdData P hadm).ϖ (iterDtW j (A2 W1) s) ≤
        C) ∧
    (∃ R : ℝ, ∀ W1, IsMacroFamily (etaBar P.r) W1 → ∀ X : Vel 3, R ≤ ‖X‖ → A2 W1 0 X = 0) ∧
    (∀ Wa Wb, IsMacroFamily (etaBar P.r) Wa → IsMacroFamily (etaBar P.r) Wb →
      (∃ M, ∀ s, 0 ≤ s → Real.exp (2 / 3 * omega γ P.r * s) *
        XnNorm (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ (Wa s) ≤ M) →
      (∃ M, ∀ s, 0 ≤ s → Real.exp (2 / 3 * omega γ P.r * s) *
        XnNorm (stdWt P) (2 * stdK P) (stdEtaLow P γ) (stdData P hadm).ϖ (Wb s) ≤ M) →
      ∀ s, 0 ≤ s → A2 (fun τ => Wa τ - Wb τ) s = A2 Wa s - A2 Wb s) := by
  -- all six conjuncts, `A2_uniform` included (`A2Uniform.lean`: explicit formula for `∂ₛʲU`,
  -- uniform pointwise bounds on a fixed ball, `|cᵢ^{(m)}| ≲ ‖∂ₛᵐW₁‖_{X⁰_{η̄}}`)
  exact A2.exists_A2_full P hadm hc ht

end Gaps

section Package

variable (P : ImplodingProfile) {γ : ℝ} (hadm : Admissible γ P.r) (hc : LandauCoercive γ)
  (ht : LandauTrilinear γ)

/-- **The macroscopic package of part B** for the standard background, weight and parameters.

* `ϖ` (constant), `ϖ_pos`: the `ϖ` of `CompactData` (part B Thm. 4.2 / Prop. 4.6,
  `coercivity_strong`, `exists_mul_integral_closedBall_norm_sq_le`);
* `R01`, `one_le_R01`: `stdR01` (part B's threshold `R₀₁` of (4.2a), at least `1`);
* `ϖZ`, `ϖZ_pos`, `coercive_Z`: `bridge_coercive_Z` (proved); `coercive_low`:
  `bridge_coercive_low` ((4.18), proved);
* `LEs`, `LE`: part B's `LU, LP, LB` (3.9c) (`eulerOp`; = part B's `opE` by
  `macroToSt5_eulerOp`);
* `K`, `K_finiteRank`, `K_regular`, `K_bound`: `finRankK` of the data of Prop. 4.6 (proved);
* `macro_identity`: `bridge_macro_identity` (App. A.2, proved in `Bridge/MomentIdentity/MacroIdentity.lean`);
* `critical`: `bridge_critical` (corrected (4.5c), proved);
* `error`: `bridge_error` (part B Prop. 4.10 at even orders, proved);
* `A2`, `A2_solves`, `A2_bound`, `A2_initial`, `A2_uniform`, `A2_sub`: `exists_bridgeA2`
  (proved; `A2_sub` from the canonical unstable correction of `exists_unstable_correction`);
* `LE_sub`: `stdLE_sub` (`eulerOp` is additive on differentiable fields).
-/
def bridgeMacro : MacroStability (stdBackground P) (landauOf P hadm hc ht) (stdWt P)
    (stdParams P hadm hc ht) where
  ϖ _ _ := (stdData P hadm).ϖ
  ϖ_pos _ _ := (stdData P hadm).ϖ_pos
  ϖZ := Classical.choose (bridge_coercive_Z P hadm hc ht)
  ϖZ_pos := (Classical.choose_spec (bridge_coercive_Z P hadm hc ht)).1
  LEs := stdLEs
  LE := stdLE P
  K := stdKop P hadm
  K_finiteRank := finRankK_finiteRank _ _ _ _
  K_regular f := finRankK_regular _ _ _ _ _ f
  K_bound := bridge_K_bound P hadm
  A2 := Classical.choose (exists_bridgeA2 P hadm hc ht)
  R01 := stdR01 P
  one_le_R01 := le_max_left _ _
  macro_identity := bridge_macro_identity (stdBackground P) (landauOf P hadm hc ht)
  coercive_Z := (Classical.choose_spec (bridge_coercive_Z P hadm hc ht)).2
  coercive_low := bridge_coercive_low P hadm hc ht
  critical := bridge_critical P hadm
  error := bridge_error P hadm
  A2_solves := (Classical.choose_spec (exists_bridgeA2 P hadm hc ht)).1
  A2_bound := (Classical.choose_spec (exists_bridgeA2 P hadm hc ht)).2.1
  A2_initial := (Classical.choose_spec (exists_bridgeA2 P hadm hc ht)).2.2.1
  A2_uniform := (Classical.choose_spec (exists_bridgeA2 P hadm hc ht)).2.2.2.1
  LE_sub _ _ hf hg := stdLE_sub P (hf.1.differentiable (by simp)) (hg.1.differentiable (by simp))
  A2_sub := (Classical.choose_spec (exists_bridgeA2 P hadm hc ht)).2.2.2.2.2

/-- **(9.4d)** for the package: `W₂(0) = A₂(W₁)(0)` is supported in a fixed ball (from
`exists_bridgeA2`). -/
theorem bridge_initialSupport : MacroInitialSupport (bridgeMacro P hadm hc ht) :=
  (Classical.choose_spec (exists_bridgeA2 P hadm hc ht)).2.2.2.2.1

end Package

/-! ### 6. Theorem 1.1 from the profile, Guo's coercivity and local well-posedness -/

/-- **Local well-posedness of (10.1) for the bridge package** (BCGJVY Theorem 10.1; assumed by
user decision): for admissible `(γ, r)` and every Landau coercivity witness,
`LandauLocalWellPosed` holds for `bridgeMacro` (with Guo's trilinear estimate
`landauTrilinear_of_le`). The package enters (10.1) only through `K` (finite rank, smoothing),
`A₂` (via `A₂(W₁)` for the data `W₁`) and the `X`-norms. -/
def BridgeLocalWellPosed (γ : ℝ) (P : ImplodingProfile) : Prop :=
  ∀ (hadm : Admissible γ P.r) (hc : LandauCoercive γ),
    LandauLocalWellPosed (bridgeMacro P hadm hc
      (landauTrilinear_of_le (nonneg_of_sqrt3_lt hadm.sqrt3_lt)))

/-- **BCGJVY Theorem 1.1 from its assumptions** (energy conjunct corrected, see
`Construction.lean`): an imploding Euler profile with `(γ+3)/(γ+2) < r` (and `r < 3 − √3`, the
field `ImplodingProfile.r_lt`), Guo's coercivity `GuoCoercive 3 γ δ`, and local well-posedness
`BridgeLocalWellPosed γ P` (Theorem 10.1). Proof: `landau_implosion_of_framework` with the weight,
parameters and package of this file. -/
theorem landau_implosion_of_assumptions {γ : ℝ} (hγ : √3 < γ) (hγ2 : γ ≤ 2)
    (P : ImplodingProfile) (hr : (γ + 3) / (γ + 2) < P.r)
    (hguo : ∃ δ : ℝ, Landau.GuoCoercive 3 γ δ) (hlwp : BridgeLocalWellPosed γ P) :
    ∃ εs : ℝ, 0 < εs ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ εs →
      ∃ (fin : Vel 3 → Vel 3 → ℝ) (f : ℝ → Vel 3 → Vel 3 → ℝ),
        -- the initial datum
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : Vel 3 × Vel 3 => fin p.1 p.2) ∧
        (∀ x v, 0 < fin x v) ∧
        (∃ c K : ℝ, 0 < K ∧ ∀ x v, fin x v ≤ c * Real.exp (-K * ‖v‖ ^ 2)) ∧
        (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ x, c₁ ≤ massDensity fin x ∧ massDensity fin x ≤ c₂) ∧
        (∃ K : ℝ, ∀ x, ‖momentumDensity fin x‖ ≤ K ∧ energyDensity fin x ≤ K) ∧
        Tendsto (fun x => momentumDensity fin x) (cocompact (Vel 3)) (𝓝 0) ∧
        (∃ e : ℝ, 0 < e ∧ Tendsto (fun x => energyDensity fin x) (cocompact (Vel 3)) (𝓝 e)) ∧
        -- the solution
        IsLandauSolution γ ε₀ 1 f ∧ (∀ x v, f 0 x v = fin x v) ∧
        -- (a) regularity: bounded, Hölder and gradient blowup at the origin, smooth elsewhere
        (∃ K : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, f t x v ≤ K) ∧
        (∀ (α : NNReal), 0 < α → α ≤ 1 → ∀ K : NNReal, ∃ t₀ < (1 : ℝ),
          ∀ t ∈ Ioo t₀ 1, ¬ HolderWith K α (fun x => f t x 0)) ∧
        (∀ v (M : ℝ), ∃ t₀ < (1 : ℝ), ∀ t ∈ Ioo t₀ 1, ∃ x : Vel 3,
          ‖x‖ ≤ (1 - t) ^ (1 / P.r) ∧ M < ‖fderiv ℝ (fun y => f t y v) x‖) ∧
        (∀ x : Vel 3, x ≠ 0 → ∀ v, ∀ j : ℕ, j ≤ 16 → ∃ K : ℝ, ∀ t ∈ Ico (0 : ℝ) 1,
          ‖iteratedFDeriv ℝ j (fun p : Vel 3 × Vel 3 => f t p.1 p.2) (x, v)‖ ≤ K) ∧
        -- (b) hydrodynamic limit in self-similar variables (1.6)
        (∀ X V : Vel 3, Tendsto
          (fun t => f t ((1 - t) ^ (1 / P.r) • X) ((1 - t) ^ (1 / P.r - 1) • V))
          (𝓝[<] 1) (𝓝 (profileMaxwellian P X V))) ∧
        -- (c) implosion of the hydrodynamic fields (1.7)
        (∀ X : Vel 3, Tendsto
          (fun t => (1 - t) ^ (3 * (P.r - 1) / P.r) *
            massDensity (f t) ((1 - t) ^ (1 / P.r) • X)) (𝓝[<] 1) (𝓝 (P.rho X))) ∧
        (∀ X : Vel 3, Tendsto
          (fun t => (1 - t) ^ (4 * (P.r - 1) / P.r) •
            momentumDensity (f t) ((1 - t) ^ (1 / P.r) • X)) (𝓝[<] 1)
            (𝓝 (P.rho X • P.vel X))) ∧
        (∀ X : Vel 3, Tendsto
          (fun t => (1 - t) ^ (5 * (P.r - 1) / P.r) *
            energyDensity (f t) ((1 - t) ^ (1 / P.r) • X)) (𝓝[<] 1)
            (𝓝 (3 * P.rho X * P.theta X + P.rho X * ‖P.vel X‖ ^ 2))) := by
  have hγ0 := nonneg_of_sqrt3_lt hγ
  have hadm : Admissible γ P.r := ⟨hγ, hγ2, hr, P.r_lt⟩
  have hc : LandauCoercive γ := hguo.elim fun δ h => landauCoercive_of_guo hγ0 h
  have ht : LandauTrilinear γ := landauTrilinear_of_le hγ0
  exact landau_implosion_of_framework hγ hγ2 P hr hc ht (stdWt P) (stdParams P hadm hc ht)
    (bridgeMacro P hadm hc ht) (bridge_initialSupport P hadm hc ht)
    (stdParams_nuAdmissible P hadm hc ht) (hlwp hadm hc) (kL_le_stdK P)

end KineticTheory.Landau.Implosion
