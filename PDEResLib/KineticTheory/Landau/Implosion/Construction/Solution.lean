import PDEResLib.KineticTheory.Landau.Implosion.Construction.Augmented.AugmentedFinal
import PDEResLib.KineticTheory.Landau.Operator.Equation
import PDEResLib.KineticTheory.Landau.Implosion.LocalExistence.Barrier

/-!
# Construction (BCGJVY §9.5): the constructed solution

`initialSmall_construction` ((9.19)–(9.10)), the constructed solution (`IsConstructed`) from the
bootstrap and local well-posedness; hydrodynamic fields from the moment formulas (generic,
section `HydroGeneric`), Steps 1–3 of the proof of Theorem 1.1.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff

noncomputable section

open PDEResLib (bracket bracket_pos one_le_bracket)

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open FluidEquations.CompressibleEuler.Implosion

section Construction

variable {γ : ℝ} {hγ : 0 ≤ γ} {hc : LandauCoercive γ} {ht : LandauTrilinear γ} {B : Background}
  {Wt : SpatialWeight} {Par : Parameters B (landau γ hγ hc ht)}
  (H : MacroStability B (landau γ hγ hc ht) Wt Par)

/-- **The initial data satisfy (9.10)** ((9.19c) with `H = 0`, `ω = 0`, `δ₁ = δ^{2/3}`): for `δ`
small, `(W₁(0), F̃_m(0)) = (0, δ^{2/3} F_{m,pos})` is in the smallness class (9.10) at scale
`R₀ = δ^{−ℓ_r}`. -/
theorem initialSmall_construction :
    ∃ δi : ℝ, 0 < δi ∧ ∀ δ, 0 < δ → δ < δi → ∀ (hR : 1 ≤ δ ^ (-ellR γ B.r)),
      H.InitialSmall (B.atScale (landau γ hγ hc ht) δ hR) δ 0
        (δ ^ (2 / 3 : ℝ) • FmPos (B.atScale (landau γ hγ hc ht) δ hR) (lInit B.r)) := by
  obtain ⟨C, hC⟩ := FmPos_normSq_le B Wt (lInit_gt B.r) (2 * Par.k + 2) Par.ν Par.ν_pos
  have hC' : 0 ≤ max C 0 := le_max_right _ _
  have hK : 1 ≤ 1 + √(max C 0) := by have := Real.sqrt_nonneg (max C 0); linarith
  refine ⟨(1 + √(max C 0)) ^ (-6 : ℝ), Real.rpow_pos_of_pos (by linarith) _,
    fun δ hδ hδK hR ↦ ?_⟩
  have hδ1 : δ ≤ 1 :=
    (hδK.trans_le (Real.rpow_le_one_of_one_le_of_nonpos hK (by norm_num))).le
  -- `δ^{1/6} √C < 1`
  have h16 : δ ^ (1 / 6 : ℝ) * √(max C 0) < 1 := by
    have h := Real.rpow_lt_rpow hδ.le hδK (by norm_num : (0 : ℝ) < 1 / 6)
    rw [← Real.rpow_mul (by linarith), show (-6 : ℝ) * (1 / 6) = -1 by norm_num,
      Real.rpow_neg_one] at h
    calc δ ^ (1 / 6 : ℝ) * √(max C 0) ≤ (1 + √(max C 0))⁻¹ * √(max C 0) :=
          mul_le_mul_of_nonneg_right h.le (Real.sqrt_nonneg _)
      _ < 1 := by rw [inv_mul_lt_iff₀ (by linarith)]; linarith
  -- the norm of the initial micro-perturbation
  have hnorm : ∀ η ≤ etaBar B.r,
      (B.atScale (landau γ hγ hc ht) δ hR).YkNorm Wt 0 Par.ν (2 * Par.k + 2) η
        (δ ^ (2 / 3 : ℝ) • FmPos (B.atScale (landau γ hγ hc ht) δ hR) (lInit B.r)) ≤
        δ ^ (2 / 3 : ℝ) * √(max C 0) := by
    intro η hη
    unfold Background.YkNorm
    rw [YkNormSq_smul]
    have h0 := YkNormSq_mono_eta (B.atScale (landau γ hγ hc ht) δ hR) Wt 0 Par.ν (2 * Par.k + 2)
      hη (FmPos (B.atScale (landau γ hγ hc ht) δ hR) (lInit B.r))
    have hC1 := hC (B.atScale (landau γ hγ hc ht) δ hR) (sibling_atScale B (landau γ hγ hc ht) hR)
    have h1 := (h0.trans hC1).trans (ENNReal.ofReal_le_ofReal (le_max_left C 0))
    have h2 := ENNReal.toReal_le_of_le_ofReal hC' h1
    have hpos : 0 ≤ (δ ^ (2 / 3 : ℝ)) ^ 2 := sq_nonneg _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos]
    calc √((δ ^ (2 / 3 : ℝ)) ^ 2 * _) ≤ √((δ ^ (2 / 3 : ℝ)) ^ 2 * max C 0) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h2 hpos)
      _ = δ ^ (2 / 3 : ℝ) * √(max C 0) := by
          rw [Real.sqrt_mul hpos, Real.sqrt_sq (Real.rpow_nonneg hδ.le _)]
  have hwin := parameters_etaLow_window Par
  have hsplit : δ ^ (2 / 3 : ℝ) = δ ^ (1 / 2 : ℝ) * δ ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hδ]; norm_num
  have hsplit' : δ ^ (2 / 3 : ℝ) = δ ^ (2 * ell) * δ ^ (2 / 3 - 2 * ell) := by
    rw [← Real.rpow_add hδ]; norm_num
  have hmono : δ ^ (2 / 3 - 2 * ell) ≤ δ ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by unfold ell; norm_num)
  have hp12 : 0 < δ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hδ _
  have hpl : 0 < δ ^ (2 * ell) := Real.rpow_pos_of_pos hδ _
  refine ⟨?_, ?_, ?_⟩
  · rw [MacroStability.X, Implosion.XnNorm_zero_fpi, zero_add]
    calc _ ≤ δ ^ (2 / 3 : ℝ) * √(max C 0) := hnorm _ hwin.1.le
      _ = δ ^ (1 / 2 : ℝ) * (δ ^ (1 / 6 : ℝ) * √(max C 0)) := by rw [hsplit]; ring
      _ < δ ^ (1 / 2 : ℝ) := by nlinarith
  · rw [MacroStability.X, Implosion.XnNorm_zero_fpi, zero_add]
    have h0 : 0 ≤ δ ^ (2 / 3 - 2 * ell) * √(max C 0) :=
      mul_nonneg (Real.rpow_nonneg hδ.le _) (Real.sqrt_nonneg _)
    have h3 : δ ^ (2 / 3 - 2 * ell) * √(max C 0) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hmono (Real.sqrt_nonneg _)) h16
    calc _ ≤ δ ^ (2 / 3 : ℝ) * √(max C 0) := hnorm _ le_rfl
      _ = δ ^ (2 * ell) * (δ ^ (2 / 3 - 2 * ell) * √(max C 0)) := by rw [hsplit']; ring
      _ < δ ^ (2 * ell) := by nlinarith
  · rw [MacroStability.X, Implosion.XnNorm_zero_fpi]
    exact Real.rpow_pos_of_pos hδ _

/-- **The augmented datum (9.40)** (BCGJVY §9.4): for `δ` small, data (9.10) and input `Ŵ₁` in
the ball (9.36), `F̃(0) = F̃_m(0) + F_M(W₁(0) + A₂(Ŵ₁)(0))` is phase-regular with
`‖F̃(0)‖_{Y^{k_L}_{η̄}} < ζ₂` (from `isPhaseRegular_FM`, `k_L ≤ 2k + 2`, Lemma C.13
`YNorm_FM_comparable`, (9.10) and `A2_initial`: `‖F̃(0)‖_{Y^{k_L}_{η̄}} ≲ δ^{2ℓ} + δ^{2/3}`). -/
theorem augmented_data (hk22 : 22 ≤ 2 * Par.k + 2) {ζ₂ : ℝ} (hζ₂ : 0 < ζ₂) :
    ∃ δd : ℝ, 0 < δd ∧ ∀ δ, 0 < δ → δ < δd → ∀ (hR : 1 ≤ δ ^ (-ellR γ B.r)),
      let B' := B.atScale (landau γ hγ hc ht) δ hR
      ∀ W1in Fmin, H.InitialSmall B' δ W1in Fmin → IsMacroRegular (etaBar B.r) W1in →
      IsPhaseRegular (etaBar B.r) Fmin →
      ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * Par.k) Par.etaLow (W1hat s) <
        (B'.eps (landau γ hγ hc ht) δ s) ^ (2 / 3 : ℝ)) →
      IsPhaseRegular (etaBar B.r) (fun X V ↦ Fmin X V + B'.FM 0 (W1in + H.A2 W1hat 0) X V) ∧
      ykL Wt B' Par 0 (fun X V ↦ Fmin X V + B'.FM 0 (W1in + H.A2 W1hat 0) X V) < ζ₂ := by
  obtain ⟨cF, CF, hcF, hFM⟩ := Background.YNorm_FM_comparable B Wt Par.ν Par.ν_pos (Par.k + 1)
    (by omega) (etaBar B.r) (H.ϖ (2 * Par.k + 2) (etaBar B.r)) (H.ϖ_pos _ _)
  have e2 : 2 * (Par.k + 1) = 2 * Par.k + 2 := by ring
  rw [e2] at hFM
  obtain ⟨CA, hCA⟩ := H.A2_initial (2 * Par.k + 2)
  set K : ℝ := 2 * (1 + 2 * |CF| * (1 + |CA|)) with hK
  have hK0 : 0 < K := by positivity
  set δd : ℝ := min 1 ((ζ₂ / K) ^ (1 / (2 * ell))) with hδd
  have hl : 0 < 2 * ell := by unfold ell; norm_num
  refine ⟨δd, lt_min one_pos (Real.rpow_pos_of_pos (div_pos hζ₂ hK0) _), fun δ hδ hδd' hR ↦ ?_⟩
  intro B' W1in Fmin hsm hW1r hFr W1hat hW1hat hball
  have hB' : B.Sibling B' := sibling_atScale B (landau γ hγ hc ht) hR
  have hδ1 : δ ≤ 1 := (lt_of_lt_of_le hδd' (min_le_left _ _)).le
  have hA2r : IsMacroRegular (etaBar B.r) (H.A2 W1hat 0) := ((H.A2_solves W1hat hW1hat).1.2.1 0).1
  have hFM1 := isPhaseRegular_FM B' le_rfl hW1r
  have hFM2 := isPhaseRegular_FM B' le_rfl hA2r
  have hFMs := isPhaseRegular_FM B' le_rfl (Background.isMacroRegular_add_bs hW1r hA2r)
  refine ⟨isPhaseRegular_add hFr hFMs, ?_⟩
  -- the three pieces
  have hFm : B'.YkNorm Wt 0 Par.ν (2 * Par.k + 2) (etaBar B.r) Fmin < δ ^ (2 * ell) := by
    have h := hsm.2.1
    have h0 : 0 ≤ H.X (2 * Par.k + 2) (etaBar B.r) W1in := Real.sqrt_nonneg _
    linarith
  have hW1 : H.X (2 * Par.k + 2) (etaBar B.r) W1in < δ ^ (2 * ell) := by
    have h := hsm.2.1
    have h0 : 0 ≤ B'.YkNorm Wt 0 Par.ν (2 * Par.k + 2) (etaBar B.r) Fmin := Real.sqrt_nonneg _
    linarith
  have hA2 : H.X (2 * Par.k + 2) (etaBar B.r) (H.A2 W1hat 0) ≤ CA * δ ^ (2 / 3 : ℝ) := by
    refine hCA δ hδ hδ1 W1hat hW1hat fun s hs ↦ (hball s hs).le
  have hFMW1 := (hFM B' hB' 0 le_rfl W1in hW1r).2
  have hFMA2 := (hFM B' hB' 0 le_rfl _ hA2r).2
  -- assemble
  have hν := Par.ν_pos
  have hν1 := Par.ν_le_one
  have hkL : kL ≤ 2 * Par.k + 2 := by rw [kL_eq]; exact hk22
  have hsplit : (fun X V ↦ B'.FM 0 (W1in + H.A2 W1hat 0) X V) =
      fun X V ↦ B'.FM 0 W1in X V + B'.FM 0 (H.A2 W1hat 0) X V :=
    funext fun X ↦ funext fun V ↦ B'.FM_add 0 _ _ X V
  have hd23 : δ ^ (2 / 3 : ℝ) ≤ δ ^ (2 * ell) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by unfold ell; norm_num)
  have hdl : 0 < δ ^ (2 * ell) := Real.rpow_pos_of_pos hδ _
  set N := fun g : PhaseFn ↦ B'.YkNorm Wt 0 Par.ν (2 * Par.k + 2) (etaBar B.r) g with hN
  have h1 : ykL Wt B' Par 0 (fun X V ↦ Fmin X V + B'.FM 0 (W1in + H.A2 W1hat 0) X V) ≤
      2 * (N Fmin + 2 * (N (B'.FM 0 W1in) + N (B'.FM 0 (H.A2 W1hat 0)))) := by
    unfold ykL
    refine (aug_YkNorm_mono_k B Wt hB' le_rfl hν hν1 hkL _ (isPhaseRegular_add hFr hFMs)).trans ?_
    refine (aug_YkNorm_add_le B Wt hB' le_rfl _ _ _ hFr hFMs).trans ?_
    gcongr
    have e : B'.FM 0 (W1in + H.A2 W1hat 0) =
        fun X V ↦ B'.FM 0 W1in X V + B'.FM 0 (H.A2 W1hat 0) X V := hsplit
    rw [e]
    exact aug_YkNorm_add_le B Wt hB' le_rfl _ _ _ hFM1 hFM2
  have h2 : N (B'.FM 0 W1in) ≤ |CF| * δ ^ (2 * ell) := by
    refine hFMW1.trans ?_
    have h0 : 0 ≤ XnNorm Wt (2 * Par.k + 2) (etaBar B.r) (H.ϖ (2 * Par.k + 2) (etaBar B.r)) W1in :=
      Real.sqrt_nonneg _
    exact (mul_le_mul_of_nonneg_right (le_abs_self CF) h0).trans
      (mul_le_mul_of_nonneg_left hW1.le (abs_nonneg _))
  have h3 : N (B'.FM 0 (H.A2 W1hat 0)) ≤ |CF| * (|CA| * δ ^ (2 * ell)) := by
    refine hFMA2.trans ?_
    have h0 : 0 ≤ XnNorm Wt (2 * Par.k + 2) (etaBar B.r) (H.ϖ (2 * Par.k + 2) (etaBar B.r))
      (H.A2 W1hat 0) := Real.sqrt_nonneg _
    refine (mul_le_mul_of_nonneg_right (le_abs_self CF) h0).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    calc _ ≤ CA * δ ^ (2 / 3 : ℝ) := hA2
      _ ≤ |CA| * δ ^ (2 * ell) := mul_le_mul (le_abs_self _) hd23
          (Real.rpow_nonneg hδ.le _) (abs_nonneg _)
  have h4 : 2 * (N Fmin + 2 * (N (B'.FM 0 W1in) + N (B'.FM 0 (H.A2 W1hat 0)))) ≤
      K * δ ^ (2 * ell) := by
    rw [hK]; nlinarith [abs_nonneg CF, abs_nonneg CA, hFm.le]
  have h5 : K * δ ^ (2 * ell) < ζ₂ := by
    have hδs : δ < (ζ₂ / K) ^ (1 / (2 * ell)) := lt_of_lt_of_le hδd' (min_le_right _ _)
    have h6 : δ ^ (2 * ell) < ((ζ₂ / K) ^ (1 / (2 * ell))) ^ (2 * ell) :=
      Real.rpow_lt_rpow hδ.le hδs hl
    rw [← Real.rpow_mul (div_pos hζ₂ hK0).le, one_div_mul_cancel hl.ne', Real.rpow_one] at h6
    rw [lt_div_iff₀ hK0] at h6
    linarith
  exact lt_of_le_of_lt (h1.trans h4) h5

/-- **`‖F̃‖_{Y^{k_L}_{η̄}}` from the energy (9.37b)**: for `F̃ = F̃_m + F_M(W)`,
`‖F̃‖_{Y^{k_L}_{η̄}} ≲ E_{k+1,η̄}(W, F̃_m)^{1/2}` (`k_L ≤ 2k + 2`, Lemma C.13). -/
theorem ykL_le_energyBar (hk22 : 22 ≤ 2 * Par.k + 2) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' →
    ∀ s, 0 ≤ s → ∀ W, IsMacroRegular (etaBar B.r) W → ∀ Fm, IsPhaseRegular (etaBar B.r) Fm →
      ykL Wt B' Par s (fun X V ↦ Fm X V + B'.FM s W X V) ≤ K * √(H.energyBar B' s W Fm) := by
  obtain ⟨cF, CF, hcF, hFM⟩ := Background.YNorm_FM_comparable B Wt Par.ν Par.ν_pos (Par.k + 1)
    (by omega) (etaBar B.r) (H.ϖ (2 * Par.k + 2) (etaBar B.r)) (H.ϖ_pos _ _)
  have e2 : 2 * (Par.k + 1) = 2 * Par.k + 2 := by ring
  rw [e2] at hFM
  have hκ : 0 < kappa := by unfold kappa; norm_num
  refine ⟨2 * (1 + |CF| / √kappa), by positivity, fun B' hB' s hs W hW Fm hFm ↦ ?_⟩
  have hFW := isPhaseRegular_FM B' hs hW
  have hkL : kL ≤ 2 * Par.k + 2 := by rw [kL_eq]; exact hk22
  set N := fun g : PhaseFn ↦ B'.YkNorm Wt s Par.ν (2 * Par.k + 2) (etaBar B.r) g
  set E := H.energyBar B' s W Fm with hE
  set x := H.X (2 * Par.k + 2) (etaBar B.r) W with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hN0 : 0 ≤ N Fm := Real.sqrt_nonneg _
  have hEeq : E = kappa * x ^ 2 + N Fm ^ 2 := rfl
  have hE0 : 0 ≤ E := by rw [hEeq]; positivity
  have h1 : N Fm ≤ √E := Real.le_sqrt_of_sq_le (by rw [hEeq]; nlinarith [sq_nonneg x])
  have h2 : √kappa * x ≤ √E := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hκ.le, hEeq]; nlinarith [sq_nonneg (N Fm)]
  have h3 : N (B'.FM s W) ≤ |CF| / √kappa * √E := by
    refine (hFM B' hB' s hs W hW).2.trans ?_
    have hsk : 0 < √kappa := Real.sqrt_pos.2 hκ
    calc CF * x ≤ |CF| * x := mul_le_mul_of_nonneg_right (le_abs_self _) hx0
      _ = |CF| / √kappa * (√kappa * x) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  unfold ykL
  refine (aug_YkNorm_mono_k B Wt hB' hs Par.ν_pos Par.ν_le_one hkL _
    (isPhaseRegular_add hFm hFW)).trans ?_
  refine (aug_YkNorm_add_le B Wt hB' hs _ _ _ hFm hFW).trans ?_
  have hsE := Real.sqrt_nonneg E
  calc 2 * (N Fm + N (B'.FM s W)) ≤ 2 * (√E + |CF| / √kappa * √E) := by gcongr
    _ = _ := by ring

/-- **The reformulation §10.1 on finite intervals** (BCGJVY): a solution `F̃` of (10.1)
(`g = 1`, input `Ŵ₁`) on `[0, T)` in the class `‖F̃‖_{Y^{k_L}_{η̄}} ≤ ζ₁`, from the datum
`F̃_m(0) + F_M(W₁(0) + A₂(Ŵ₁)(0))`, gives on each `[0, T')`, `T' < T`, a solution
`W₁ = F_E(G) − A₂(Ŵ₁)`, `F̃_m = P_m G` of (9.39) (`IsSystemOn`) with `F̃ = F̃_m + F_M(W₁ + A₂(Ŵ₁))`
on `[0, T')`, where `G` is the regular family of the persistence clause of `LWPHolds`
(`rf_exists_family`). (9.39a) is the moment identity (3.11) (`MacroStability.macro_identity`)
with `F_E(residual G) = F_E(F_M(K_k(Ŵ₁ − W₁))) = K_k(Ŵ₁ − W₁)` and `LEs_add_bs`; (9.39b) is
Lemma 6.2 for `G`, whose residual is macroscopic.

**Status: proved** (no `sorry`), via three framework-level helpers in
`Reformulation.lean`: `rf_FE_family`, `rf_projMicro_family` (`F_E`, `P_m` of regular families),
and `rf_projMicro_residual_exact` — Lemma 6.2 for families *exactly*. The previously
cited `projMicro_residual_bs` holds only modulo the macroscopic subspace (`+ Σᵢ cᵢΦᵢ`), which
determines the micro equation of `P_m G` only up to that remainder: `∂_s` of a micro family is not
micro (the subspace moves with `s`), and `cᵢ = 0` is the identity `P_M[∂_s h − L_mic h] = 0` for
micro `h` (see `Reformulation.lean`). -/
theorem isSystemOn_of_augmented {ζ₁ ζ₂ c Cb : ℝ} (hL : LWPHolds H ζ₁ ζ₂ c Cb) :
    ∀ δ, 0 < δ → δ ≤ 1 → ∀ (hR : 1 ≤ δ ^ (-ellR γ B.r)),
      let B' := B.atScale (landau γ hγ hc ht) δ hR
      ∀ W1in Fmin, IsMacroRegular (etaBar B.r) W1in → IsRadialMacro W1in →
      IsPhaseRegular (etaBar B.r) Fmin → B'.projMicro 0 Fmin = Fmin → IsRotInvariant Fmin →
      ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * Par.k) Par.etaLow (W1hat s) <
        (B'.eps (landau γ hγ hc ht) δ s) ^ (2 / 3 : ℝ)) →
      ∀ T Ft, IsAugmentedSolutionOn H B' δ 1 W1hat T Ft →
        Ft 0 = (fun X V ↦ Fmin X V + B'.FM 0 (W1in + H.A2 W1hat 0) X V) →
        (∀ s ∈ Ico 0 T, ykL Wt B' Par s (Ft s) ≤ ζ₁) →
        ∀ T', T' < T → ∃ W1 Fm, H.IsSystemOn B' δ W1hat W1 Fm T' ∧ W1 0 = W1in ∧
          Fm 0 = Fmin ∧
          ∀ s ∈ Ico 0 T', Ft s = fun X V ↦ Fm s X V + B'.FM s (W1 s + H.A2 W1hat s) X V := by
  intro δ hδ hδ1 hR B' W1in Fmin hW1r hW1rad hFr hFmic hFrot W1hat hW1hat hball T Ft hsol hFt0
    hcl T' hT'
  have hB' : B.Sibling B' := sibling_atScale B (landau γ hγ hc ht) hR
  obtain ⟨hA2fam, hA2loc, hA2d⟩ := H.A2_solves W1hat hW1hat
  have hFS : ∀ X, IsSchwartzFn (Fmin X) := hFr.schwartzFn
  -- the datum is regular and rotation invariant
  have hreg0 : IsPhaseRegular (etaBar B.r) (Ft 0) := by
    rw [hFt0]
    exact isPhaseRegular_add hFr (isPhaseRegular_FM B' le_rfl
      (Background.isMacroRegular_add_bs hW1r (hA2fam.2.1 0).1))
  have hrot0 : IsRotInvariant (Ft 0) := by
    rw [hFt0]
    exact rf_isRotInvariant_add hFrot
      (rf_FM_rot (Implosion.MacroStability.isRadialMacro_add_bs hW1rad (hA2fam.2.1 0).2) 0)
  -- the regular family `G` and its hydrodynamic and micro parts
  obtain ⟨G, hG, hGrot, hG0, hGF, hGev⟩ :=
    rf_exists_family H hL hB' hδ hδ1 hW1hat hball hsol hcl hreg0 hrot0 hT'
  obtain ⟨hFEfam, hFEloc⟩ := rf_FE_family hG hGrot
  obtain ⟨hPm, hPmrot⟩ := rf_projMicro_family hG hGrot
  have hGS : ∀ τ X, IsSchwartzFn (G τ X) := fun τ X ↦
    (hG.isPhaseRegular τ).schwartzFn X
  have hdec : ∀ τ, G τ = fun X V ↦ B'.projMicro τ (G τ) X V + B'.FM τ (B'.FE τ (G τ)) X V := by
    intro τ; funext X V
    rw [B'.FM_FE τ (hGS τ)]; simp only [Background.projMicro]; ring
  set W1 : ℝ → MacroField := fun s ↦ B'.FE s (G s) + -H.A2 W1hat s with hW1def
  have hW1A : ∀ s, W1 s + H.A2 W1hat s = B'.FE s (G s) := fun s ↦ by
    simp only [hW1def]; abel
  have hW1fam : IsMacroFamily (etaBar B.r) W1 := rf_isMacroFamily_add_neg hFEfam hA2fam
  have hW1r : ∀ s, IsMacroRegular (etaBar B.r) (W1 s) := fun s ↦ (hW1fam.2.1 s).1
  refine ⟨W1, fun s ↦ B'.projMicro s (G s), ⟨hW1fam, hPm,
    fun s _ ↦ ⟨projMicro_projMicro B' s (G s), hPmrot s⟩, fun s hs ↦ ?_,
    hFEloc.add_bs (Implosion.IsMacroFamilyLoc.neg_df hA2loc)⟩, ?_, ?_, ?_⟩
  · -- the equations on `(0, T')`
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans hT'⟩
    have hGs : G s = Ft s := hGF s ⟨hs.1.le, hs.2⟩
    -- the residual of `G` at `s` is the macroscopic forcing of (10.1)
    have hres : B'.residual (landau γ hγ hc ht) δ G s =
        B'.FM s (H.K (W1hat s + H.A2 W1hat s - B'.FE s (Ft s))) := by
      funext X V
      have hd : deriv (fun τ ↦ G τ X V) s = augRHS H B' δ 1 W1hat s (Ft s) X V := by
        rw [← (hsol.2.2 s hsT X V).deriv]
        exact Filter.EventuallyEq.deriv_eq ((hGev s hs).mono fun τ h ↦ congrFun (congrFun h X) V)
      simp only [Background.residual, hd, hGs, augRHS]
      ring
    refine ⟨fun X ↦ ?_, fun X V ↦ ?_⟩
    · -- (9.39a) from the moment identity (3.11)
      have hmi := H.macro_identity B' hB' δ G hG s hs.1 X
      rw [hres, B'.FE_FM, ← hGs] at hmi
      have hdFE : DifferentiableAt ℝ (fun τ ↦ B'.FE τ (G τ) X) s :=
        ((hFEfam.1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) s
      have h := hdFE.hasDerivAt.add (hA2d s hs.1 X).neg
      refine h.congr_deriv ?_
      have hLE : H.LEs B' s (B'.FE s (G s)) X = H.LEs B' s (W1 s) X +
          H.LEs B' s (H.A2 W1hat s) X := by
        rw [← hW1A s, H.LEs_add_bs hB' hs.1 (hW1r s) (hA2fam.2.1 s).1]; rfl
      have hK : H.K (W1hat s + H.A2 W1hat s - B'.FE s (G s)) X =
          H.K (W1hat s) X - H.K (W1 s) X := by
        rw [← hW1A s, show W1hat s + H.A2 W1hat s - (W1 s + H.A2 W1hat s) = W1hat s - W1 s by
          abel, map_sub]; rfl
      have hderiv : deriv (fun τ ↦ B'.FE τ (G τ) X) s =
          H.K (W1hat s + H.A2 W1hat s - B'.FE s (G s)) X + H.LEs B' s (B'.FE s (G s)) X +
            B'.microForcing s (B'.projMicro s (G s)) X - B'.errorMacro s X := by
        rw [← hmi]; abel
      beta_reduce
      rw [hderiv, hLE, hK]
      abel
    · -- (9.39b) from Lemma 6.2 for families
      have hex := rf_projMicro_residual_exact (landau γ hγ hc ht) (B' := B')
        (ε₀ := δ) hG hs.1 X V
      rw [hres] at hex
      have hpm0 : ∀ k : MacroField, B'.projMicro s (B'.FM s k) X V = 0 := fun k ↦ by
        have h := B'.projMicro_add_FM_bs (g := fun _ _ ↦ 0) (fun _ ↦ ⟨0, rfl⟩)
          (by funext Y U; simp [Background.projMicro, Background.projMacro, pairV]) k (s := s)
        simpa using congrFun (congrFun h X) V
      rw [hpm0] at hex
      have hdP : DifferentiableAt ℝ (fun τ ↦ B'.projMicro τ (G τ) X V) s :=
        ((hPm.1.comp (contDiff_id.prodMk (contDiff_const (c := (X, V))))).differentiable
          (by simp)) s
      refine hdP.hasDerivAt.congr_deriv ?_
      beta_reduce
      rw [hW1A s, ← hdec s, B'.FM_FE s (hGS s)]
      linarith
  · -- `W₁(0) = W₁ⁱⁿ`
    change B'.FE 0 (G 0) + -H.A2 W1hat 0 = W1in
    rw [hG0, hFt0, B'.FE_add_bs 0 hFS (fun X ↦ B'.isSchwartzFn_FM_rm 0 _ X),
      B'.FE_eq_zero_of_micro_bs 0 hFS hFmic, B'.FE_FM]
    abel
  · -- `F̃_m(0) = F̃_mⁱⁿ`
    change B'.projMicro 0 (G 0) = Fmin
    rw [hG0, hFt0]
    exact B'.projMicro_add_FM_bs hFS hFmic _
  · intro s hs
    rw [← hGF s hs, hW1A s]
    exact hdec s

/-- **Data and a priori bound for (10.1) with `g = 1`** (BCGJVY (9.40) and Proposition 9.5, through
the reformulation §10.1): for `δ` small, the datum `F̃(0) = F̃_m(0) + F_M(W₁(0) + W₂(0))`
of (9.10) is regular with `‖F̃(0)‖_{Y^{k_L}_{η̄}} < ζ₂`, and every solution of (10.1) (`g = 1`,
input `Ŵ₁` in the ball (9.36)) on a finite `[0, T)` in the class `‖F̃‖_{Y^{k_L}_{η̄}} ≤ ζ₁` obeys
`‖F̃‖_{Y^{k_L}_{η̄}} ≤ ζ < ζ₂`.

**Proof (2026-11-16).** The data part is `augmented_data` (proved). For the bound, `s ∈ [0, T)`
lies in `[0, T')`, `T' = (s + T)/2 < T`, on which `F̃ = F̃_m + F_M(W₁ + A₂(Ŵ₁))` for a solution
`(W₁, F̃_m)` of (9.39) (`isSystemOn_of_augmented`, the reformulation §10.1);
the framework's Proposition 9.5 on finite intervals (`fixedPoint_invariant_on`, with the
`Y`-estimates `landauYEstimates`) gives `E_{k+1,η̄} < δ^{2ℓ}`, and `ykL_le_energyBar` gives
`‖F̃‖_{Y^{k_L}_{η̄}} ≤ Kδ^ℓ =: ζ < ζ₂` for `δ` small. -/
theorem augmented_apriori (hadm : Admissible γ B.r) (hν : Par.NuAdmissible Wt hc.const)
    (hk22 : 22 ≤ 2 * Par.k + 2) {ζ₁ ζ₂ c Cb : ℝ} (hL : LWPHolds H ζ₁ ζ₂ c Cb) :
    ∃ δa : ℝ, 0 < δa ∧ ∀ δ, 0 < δ → δ < δa → ∀ (hR : 1 ≤ δ ^ (-ellR γ B.r)),
      let B' := B.atScale (landau γ hγ hc ht) δ hR
      ∀ W1in Fmin, H.InitialSmall B' δ W1in Fmin → IsMacroRegular (etaBar B.r) W1in →
      IsRadialMacro W1in → IsPhaseRegular (etaBar B.r) Fmin → B'.projMicro 0 Fmin = Fmin →
      IsRotInvariant Fmin →
      ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * Par.k) Par.etaLow (W1hat s) <
        (B'.eps (landau γ hγ hc ht) δ s) ^ (2 / 3 : ℝ)) →
      IsPhaseRegular (etaBar B.r) (fun X V ↦ Fmin X V + B'.FM 0 (W1in + H.A2 W1hat 0) X V) ∧
      ykL Wt B' Par 0 (fun X V ↦ Fmin X V + B'.FM 0 (W1in + H.A2 W1hat 0) X V) < ζ₂ ∧
      ∃ ζ < ζ₂, ∀ T, 0 < T → ∀ Ft, IsAugmentedSolutionOn H B' δ 1 W1hat T Ft →
        Ft 0 = (fun X V ↦ Fmin X V + B'.FM 0 (W1in + H.A2 W1hat 0) X V) →
        (∀ s ∈ Ico 0 T, ykL Wt B' Par s (Ft s) ≤ ζ₁) →
        ∀ s ∈ Ico 0 T, ykL Wt B' Par s (Ft s) ≤ ζ := by
  have hQ := landau_transportAdmissible (hγ := hγ) (hc := hc) (ht := ht) hadm
  have hwin := parameters_etaLow_window Par
  obtain ⟨δ₀, C₀, hδ₀, hinv⟩ := fixedPoint_invariant_on hQ
    (landauYEstimates hγ hc ht B Wt hadm Par.etaLow hwin.1 hwin.2) H rfl hν hk22
    (by rw [landau_gain]; linarith [hadm.le_two])
  obtain ⟨δd, hδd, hdata⟩ := augmented_data H hk22 hL.1
  obtain ⟨K, hK0, hK⟩ := ykL_le_energyBar H hk22
  have hl : 0 < ell := by unfold ell; norm_num
  set δs : ℝ := (ζ₂ / (K + 1)) ^ (1 / ell) with hδs
  have hδs0 : 0 < δs := Real.rpow_pos_of_pos (div_pos hL.1 (by linarith)) _
  refine ⟨min (min δd δ₀) (min δs 1), lt_min (lt_min hδd hδ₀) (lt_min hδs0 one_pos),
    fun δ hδ hδa hR ↦ ?_⟩
  intro B' W1in Fmin hsm hW1r hW1rad hFr hFm hFrot W1hat hW1hat hball
  have hδd' : δ < δd := lt_of_lt_of_le hδa ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₀' : δ < δ₀ := lt_of_lt_of_le hδa ((min_le_left _ _).trans (min_le_right _ _))
  have hδs' : δ < δs := lt_of_lt_of_le hδa ((min_le_right _ _).trans (min_le_left _ _))
  have hδ1 : δ ≤ 1 := (lt_of_lt_of_le hδa ((min_le_right _ _).trans (min_le_right _ _))).le
  have hB' : B.Sibling B' := sibling_atScale B (landau γ hγ hc ht) hR
  obtain ⟨hreg, hsmall⟩ := hdata δ hδ hδd' hR W1in Fmin hsm hW1r hFr W1hat hW1hat hball
  refine ⟨hreg, hsmall, K * δ ^ ell, ?_, fun T hT Ft hFt hFt0 hcl s hs ↦ ?_⟩
  · -- `K δ^ℓ < ζ₂`
    have h6 : δ ^ ell < (ζ₂ / (K + 1)) := by
      have := Real.rpow_lt_rpow hδ.le hδs' hl
      rwa [hδs, ← Real.rpow_mul (div_pos hL.1 (by linarith)).le, one_div_mul_cancel hl.ne',
        Real.rpow_one] at this
    rw [lt_div_iff₀ (by linarith)] at h6
    nlinarith [Real.rpow_pos_of_pos hδ ell]
  · -- the a priori bound on `[0, (s + T)/2)`
    obtain ⟨T', hT'd⟩ : ∃ T' : ℝ, T' = (s + T) / 2 := ⟨_, rfl⟩
    have hT' : T' < T := by linarith [hs.2]
    have hsT' : s ∈ Ico 0 T' := ⟨hs.1, by linarith [hs.2]⟩
    obtain ⟨W1, Fm, hsys, hW10, hFm0, hrep⟩ := isSystemOn_of_augmented H hL δ hδ hδ1 hR W1in
      Fmin hW1r hW1rad hFr hFm hFrot W1hat hW1hat hball T Ft hFt hFt0 hcl T' hT'
    have hinit : H.InitialSmall B' δ (W1 0) (Fm 0) := by rw [hW10, hFm0]; exact hsm
    obtain ⟨-, -, -, hE, -⟩ := hinv δ hδ hδ₀' hR W1hat hW1hat hball T' W1 Fm hsys hinit s hsT'
    have hWr : IsMacroRegular (etaBar B.r) (W1 s + H.A2 W1hat s) := by
      have h1 := (hsys.1.2.1 s).1
      have h2 := ((H.A2_solves W1hat hW1hat).1.2.1 s).1
      have hr : etaBar B'.r = etaBar B.r := rfl
      rw [hr] at h1
      exact Background.isMacroRegular_add_bs h1 h2
    have hFmr : IsPhaseRegular (etaBar B.r) (Fm s) := hsys.2.1.isPhaseRegular s
    rw [hrep s hsT']
    refine (hK B' hB' s hs.1 _ hWr _ hFmr).trans ?_
    have hEs : √(H.energyBar B' s (W1 s + H.A2 W1hat s) (Fm s)) ≤ δ ^ ell := by
      rw [show δ ^ ell = √(δ ^ (2 * ell)) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδ.le]; congr 1; ring]
      exact Real.sqrt_le_sqrt hE.le
    exact mul_le_mul_of_nonneg_left hEs hK0

/-- **The reformulation §10.1** (BCGJVY, proved): a global solution `F̃` of (10.1) with `g = 1`
and input `Ŵ₁`, in the class `‖F̃‖_{Y^{k_L}_{η̄}} ≤ ζ₁` of Theorem 10.1, from the datum
`F̃_m(0) + F_M(W₁(0) + A₂(Ŵ₁)(0))`, gives the global solution `W₁ = F_E(F̃) − A₂(Ŵ₁)`,
`F̃_m = P_m F̃` of (9.39), with the uniform higher-order bounds `SolutionBounds` for a bound
function `C_b` chosen before `Ŵ₁` (uniform over the ball (9.36)). Uses the moment identity (3.11)
(`MacroStability.macro_identity`), `A2_solves`, linearity of `K_k`, rotation invariance, and
from `LWPHolds`: persistence of regularity (BCGJVY Remark 10.3) and the uniform bounds (10.77).

**Status (2026-11-17, W14-D15b): proved** (`aug_system_of_augmented`, `AugmentedFinal.lean`) modulo
the framework lemmas `aug_FE_dt_regular_of`, `aug_FE_projMicro_dt_bound` (time derivatives of
`F_E(G)`, `P_m G`) and `rf_projMicro_family`; formerly open, derivable since the correction
below. The uniform clause of `LWPHolds` read `∀ n j T M Min, ∃ N C, ∀ F₀, ‖F₀‖_{Y^N_{η̄}} ≤ M → …`:
  the data order `N`
may depend on the data bound `M`. Here `F₀ = F̃_m(0) + F_M(W₁(0) + A₂(Ŵ₁)(0))` ranges over the ball
(9.36), on which `b(N) := sup ‖F₀‖_{Y^N_{η̄}}` is finite for each `N` (Lemma C.13, `A2_initial`) but
not bounded in `N`; one needs `M ≥ b(N(M))`, which an arbitrary witness `N(·)` (e.g. one growing
fast, which still satisfies the clause since `Y^N` norms increase with `N`) does not allow.
**Correction of `LWPHolds`, made 2026-11-17 by user decision** (Theorem101.lean): `∀ n j T Min, ∃ N,
∀ M, ∃ C` (the order of the energy estimates (10.77) does not depend on the size of the data). With
it, the remaining steps are: the `IsSystem` part by gluing the persistence families (on `(−∞, 1)`
the family for `T' = 2`, on `(0, n)` the one for `T' = n`) and the steps of
`isSystemOn_of_augmented` (same helpers); `SolutionBounds` by recursion on `j` (`Min i = C_s(0, i,
T)`, `M = b(N)`), with `‖∂_s^j F_E g‖_{Xⁿ}`, `‖∂_s^j P_m g‖_{Yⁿ}` bounded by `Σ_{i ≤ j} ‖∂_s^i
g‖_{Y^{n'}}` (the `s`-dependence of `M₁`, `Φᵢ`), `A2_uniform`, and `s = 0` by
continuity of the glued family. -/
theorem system_of_augmented {ζ₁ ζ₂ c Cb : ℝ}
    (hL : LWPHolds H ζ₁ ζ₂ c Cb) :
    ∀ δ, 0 < δ → δ ≤ 1 → ∀ (hR : 1 ≤ δ ^ (-ellR γ B.r)),
      let B' := B.atScale (landau γ hγ hc ht) δ hR
      ∀ W1in Fmin, IsMacroRegular (etaBar B.r) W1in →
      IsRadialMacro W1in → IsPhaseRegular (etaBar B.r) Fmin → B'.projMicro 0 Fmin = Fmin →
      IsRotInvariant Fmin →
      ∃ Cs : ℕ → ℕ → ℝ → ℝ, (∀ n j T, 0 ≤ Cs n j T) ∧
      ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * Par.k) Par.etaLow (W1hat s) <
        (B'.eps (landau γ hγ hc ht) δ s) ^ (2 / 3 : ℝ)) →
      H.InputBounds Cs W1hat →
      ∀ Ft : ℝ → PhaseFn,
        Ft 0 = (fun X V ↦ Fmin X V + B'.FM 0 (W1in + H.A2 W1hat 0) X V) →
        (∀ T, 0 < T → IsAugmentedSolutionOn H B' δ 1 W1hat T Ft ∧
          ∀ s ∈ Ico 0 T, ykL Wt B' Par s (Ft s) ≤ ζ₁) →
        ∃ W1 Fm, H.IsSystem B' δ W1hat W1 Fm ∧ W1 0 = W1in ∧ Fm 0 = Fmin ∧
          H.SolutionBounds B' Cs W1 Fm :=
  aug_system_of_augmented H hL

/-- **Solvability of (9.39)** (BCGJVY §9.4 after (9.40): Theorem 10.1 with `g = 1`, the
reformulation §10.1, the continuation criterion (10.7) and the a priori bound of Proposition 9.5,
`augmented_apriori`): for `δ` small, data (9.10) that are regular, radial and microscopic, and
input `Ŵ₁` in the ball (9.36), the system (9.39) has a global solution, with the uniform
higher-order bounds `SolutionBounds` (bound function chosen before `Ŵ₁`; BCGJVY §10.2–10.3). This
is the hypothesis `hsolve` of the framework's `nonlinear_stability` (strengthened 2026-11-16 by
`SolutionBounds`, so that the fixed point `exists_fixedPoint_bs` can be, and since 2026-11-17
is, proved). Proved
from the hypothesis `LandauLocalWellPosed` (Theorem 10.1, with the constants of `LWPHolds`) through
`augmented_global` (local existence + uniqueness + continuation ⇒ global), with the data/a priori
step `augmented_apriori` and the reformulation `system_of_augmented` isolated. Takes the parameter
conditions `hν`, `hk22` of Proposition 9.5 (for `augmented_apriori`). -/
theorem fixedPoint_solvable (hadm : Admissible γ B.r) (hν : Par.NuAdmissible Wt hc.const)
    (hk22 : 22 ≤ 2 * Par.k + 2) (hlwp : LandauLocalWellPosed H) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ, 0 < δ → δ < δ₁ → ∀ (hR : 1 ≤ δ ^ (-ellR γ B.r)),
      let B' := B.atScale (landau γ hγ hc ht) δ hR
      ∀ W1in Fmin, H.InitialSmall B' δ W1in Fmin → IsMacroRegular (etaBar B.r) W1in →
      IsRadialMacro W1in → IsPhaseRegular (etaBar B.r) Fmin → B'.projMicro 0 Fmin = Fmin →
      IsRotInvariant Fmin →
      ∃ Cs : ℕ → ℕ → ℝ → ℝ, (∀ n j T, 0 ≤ Cs n j T) ∧
      ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * Par.k) Par.etaLow (W1hat s) <
        (B'.eps (landau γ hγ hc ht) δ s) ^ (2 / 3 : ℝ)) →
      H.InputBounds Cs W1hat →
      ∃ W1 Fm, H.IsSystem B' δ W1hat W1 Fm ∧ W1 0 = W1in ∧ Fm 0 = Fmin ∧
        H.SolutionBounds B' Cs W1 Fm := by
  obtain ⟨ζ₁, ζ₂, c, Cb, hL⟩ := local_wellposed H hadm hlwp
  have hglob := augmented_global H hL
  obtain ⟨δa, hδa, hapr⟩ := augmented_apriori H hadm hν hk22 hL
  refine ⟨min δa 1, lt_min hδa one_pos, fun δ hδ hδ₁ hR ↦ ?_⟩
  intro B' W1in Fmin hsm hW1r hW1rad hFr hFm hFrot
  have hδa' : δ < δa := lt_of_lt_of_le hδ₁ (min_le_left _ _)
  have hδ1 : δ ≤ 1 := (lt_of_lt_of_le hδ₁ (min_le_right _ _)).le
  obtain ⟨Cs, hCs0, hCs⟩ :=
    system_of_augmented H hL δ hδ hδ1 hR W1in Fmin hW1r hW1rad hFr hFm hFrot
  refine ⟨Cs, hCs0, fun W1hat hW1hat hball hin ↦ ?_⟩
  obtain ⟨hF0r, hF0s, ζ, hζ, hb⟩ :=
    hapr δ hδ hδa' hR W1in Fmin hsm hW1r hW1rad hFr hFm hFrot W1hat hW1hat hball
  obtain ⟨Ft, hFt0, hFt⟩ := hglob 1 (Or.inr rfl) δ hδ hδ1 B'
    (sibling_atScale B (landau γ hγ hc ht) hR) W1hat hW1hat (fun _ s hs ↦ hball s hs) _ hF0r hF0s
    ⟨ζ, hζ, hb⟩
  exact hCs W1hat hW1hat hball hin Ft hFt0 hFt

/-! ### The constructed solution -/

/-- **Part B input (9.4d)/(9.19d)**: `W₂(0) = A₂(W₁)(0)` is supported in a fixed ball
(`B(8R_η)`, from the cutoff in (9.4a)). Needed for the positivity of the initial datum (9.21). -/
def MacroInitialSupport : Prop :=
  ∃ R : ℝ, ∀ W1, IsMacroFamily (etaBar B.r) W1 → ∀ X : Vel 3, R ≤ ‖X‖ → H.A2 W1 0 X = 0

/-- The self-similar solution `F = M + M₁^{1/2}(F̃_m + F_M(W₁ + A₂(W₁)))` ((9.1), (9.2)). -/
def solF (B' : Background) (W1 : ℝ → MacroField) (Fm : ℝ → PhaseFn) (s : ℝ) : PhaseFn :=
  fun X V ↦ B'.M s X V + √(B'.M1 s X V) * (Fm s X V + B'.FM s (W1 s + H.A2 W1 s) X V)

/-- Its lift (2.1) to physical variables, `f(t, x, v) = F(−log(1−t), x/(1−t)^{c̄_x},
v/(1−t)^{c̄_v})`. -/
def solf (B' : Background) (W1 : ℝ → MacroField) (Fm : ℝ → PhaseFn) : ℝ → Vel 3 → Vel 3 → ℝ :=
  ssLift 0 B'.cx B'.cv (solF H B' W1 Fm)

/-- The output of Theorem 9.2 applied to the initial data of §9.3 at scale `δ`, with the bounds
(9.11)–(9.13) (constant `C`). -/
structure IsConstructed (δ : ℝ) (hR : 1 ≤ δ ^ (-ellR γ B.r)) (C : ℝ) (W1 : ℝ → MacroField)
    (Fm : ℝ → PhaseFn) : Prop where
  /-- `δ` is positive. -/
  delta_pos : 0 < δ
  /-- `δ` is bounded above by `1`. -/
  delta_le : δ ≤ 1
  /-- The macroscopic and microscopic fields solve the coupled system for the Landau collision
  operator at the prescribed scale. -/
  system : H.IsSystem (B.atScale (landau γ hγ hc ht) δ hR) δ W1 W1 Fm
  /-- `W1 0` vanishes. -/
  W1_zero : W1 0 = 0
  /-- `Fm 0` equals `δ ^ (2 / 3 : ℝ) • FmPos (B.atScale (landau γ hγ hc ht) δ hR) (lInit B.r)`. -/
  Fm_zero : Fm 0 = δ ^ (2 / 3 : ℝ) • FmPos (B.atScale (landau γ hγ hc ht) δ hR) (lInit B.r)
  /-- The constructed macro and microscopic fields satisfy the weighted bootstrap bounds with
  constants uniform in time. -/
  bounds : ∀ s, 0 ≤ s →
    H.X (2 * Par.k + 2) Par.etaLow (W1 s) + (B.atScale (landau γ hγ hc ht) δ hR).YkNorm Wt s Par.ν
        (2 * Par.k + 2) Par.etaLow (Fm s) ≤
      C * ((B.atScale (landau γ hγ hc ht) δ hR).eps (landau γ hγ hc ht) δ s) ^ (1 / 2 - ell) ∧
    H.X (2 * Par.k) Par.etaLow (W1 s) <
      ((B.atScale (landau γ hγ hc ht) δ hR).eps (landau γ hγ hc ht) δ s) ^ (2 / 3 : ℝ) ∧
    H.X (2 * Par.k + 6) Par.etaLow (H.A2 W1 s) ≤
      C * ((B.atScale (landau γ hγ hc ht) δ hR).eps (landau γ hγ hc ht) δ s) ^ (2 / 3 - ell) ∧
    H.X (2 * Par.k + 2) (etaBar B.r) (W1 s + H.A2 W1 s) +
        (B.atScale (landau γ hγ hc ht) δ hR).YkNorm Wt s Par.ν (2 * Par.k + 2) (etaBar B.r) (Fm s)
      ≤ C * δ ^ ell

/-- **`L∞` smallness of `W₂(0)`** (BCGJVY (9.21) input): for inputs in the ball (9.36),
`sup |A₂(W₁)(0)| ≲ δ^{2/3}`. From `A2_initial` (`‖W₂(0)‖_{X²_{η̄}} ≲ δ^{2/3}`), the support
property `MacroInitialSupport` and the Sobolev embedding `X²_{η̄} ⊂ L∞` for fields supported in a
fixed ball (with `ϖ > 0`, `MacroStability.ϖ_pos`). -/
theorem A2_initial_sup (hsupp : MacroInitialSupport H) : ∃ K : ℝ, ∀ δ, 0 < δ → δ ≤ 1 →
    ∀ W1, IsMacroFamily (etaBar B.r) W1 →
    (∀ s, 0 ≤ s → H.X (2 * Par.k) Par.etaLow (W1 s) ≤
      (δ * Real.exp (-(omega γ B.r * s))) ^ (2 / 3 : ℝ)) →
    ∀ X, ‖H.A2 W1 0 X‖ ≤ K * δ ^ (2 / 3 : ℝ) := by
  have _unused := hsupp
  obtain ⟨C, hC0, hC⟩ := macro_pointwise_le B Wt (etaBar B.r) Par.ν_pos Par.ν_le_one
    (k := 4) (by norm_num) ⟨2, rfl⟩ (H.ϖ 4 (etaBar B.r)) (H.ϖ_pos _ _)
  obtain ⟨CA, hCA⟩ := H.A2_initial 4
  refine ⟨C * CA, fun δ hδ hδ1 W1 hW1 hb X ↦ ?_⟩
  have hreg := ((H.A2_solves W1 hW1).1.2.1 0).1
  have h1 := hC _ hreg X
  have h2 : XnNorm Wt 4 (etaBar B.r) (H.ϖ 4 (etaBar B.r)) (H.A2 W1 0) ≤ CA * δ ^ (2 / 3 : ℝ) :=
    hCA δ hδ hδ1 W1 hW1 hb
  have hJ : bracket X ^ (-(etaBar B.r + 3) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket X)
      (by unfold etaBar; linarith [B.P.one_lt_r])
  have hJ0 := Real.rpow_nonneg (bracket_pos X).le (-(etaBar B.r + 3) / 2)
  have hXn : 0 ≤ XnNorm Wt 4 (etaBar B.r) (H.ϖ 4 (etaBar B.r)) (H.A2 W1 0) := Real.sqrt_nonneg _
  calc ‖H.A2 W1 0 X‖ ≤ C * bracket X ^ (-(etaBar B.r + 3) / 2) *
        XnNorm Wt 4 (etaBar B.r) (H.ϖ 4 (etaBar B.r)) (H.A2 W1 0) := h1
    _ ≤ C * 1 * (CA * δ ^ (2 / 3 : ℝ)) := by gcongr
    _ = C * CA * δ ^ (2 / 3 : ℝ) := by ring

/-- The initial datum: `F_in = µ^{1/2}(V̊)(µ^{1/2}(V̊) + C̄_0^{−3}(δ^{2/3}⟨X⟩^{−l}G(V̊) +
Σᵢ cᵢ(W₂(0)) Φᵢ^µ(V̊)))`. -/
theorem solF_zero_rep {δ : ℝ} {hR : 1 ≤ δ ^ (-ellR γ B.r)} {C : ℝ}
    {W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} (hcon : IsConstructed H δ hR C W1 Fm) (X V : Vel 3) :
    let B' := B.atScale (landau γ hγ hc ht) δ hR
    solF H B' W1 Fm 0 X V = √(mu (B'.Vring 0 X V)) * (√(mu (B'.Vring 0 X V)) +
      (B'.Cs 0 X ^ 3)⁻¹ * (δ ^ (2 / 3 : ℝ) * bracket X ^ (-lInit B.r) * Gpos (B'.Vring 0 X V) +
        ∑ i, Background.fmCoef (H.A2 W1 0 X) i * refBasis i (B'.Vring 0 X V))) := by
  intro B'
  have hC := B'.Cs_pos 0 X
  have hsq : B'.Cs 0 X ^ (-(3 / 2 : ℝ)) * B'.Cs 0 X ^ (-(3 / 2 : ℝ)) = (B'.Cs 0 X ^ 3)⁻¹ := by
    rw [← Real.rpow_add hC, ← Real.rpow_natCast, ← Real.rpow_neg hC.le]; norm_num
  have hmu := Real.mul_self_sqrt (Implosion.mu_pos_lb (B'.Vring 0 X V)).le
  have hS : ∑ i, Background.fmCoef (H.A2 W1 0 X) i * B'.basis i 0 X V =
      B'.Cs 0 X ^ (-(3 / 2 : ℝ)) *
        ∑ i, Background.fmCoef (H.A2 W1 0 X) i * refBasis i (B'.Vring 0 X V) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Implosion.SymCalcT.basis_eq_rpow]; ring
  have h0 : (W1 0 + H.A2 W1 0) X = H.A2 W1 0 X := by rw [hcon.W1_zero, zero_add]
  simp only [solF, hcon.Fm_zero, Pi.smul_apply, smul_eq_mul]
  rw [FmPos_eq, Background.FM_eq_sum, h0, hS, sqrt_M1_eq, B'.M_eq_mu]
  linear_combination (-1 : ℝ) * hmu + (√(mu (B'.Vring 0 X V)) *
    (δ ^ (2 / 3 : ℝ) * bracket X ^ (-lInit B.r) * Gpos (B'.Vring 0 X V) +
      ∑ i, Background.fmCoef (H.A2 W1 0 X) i * refBasis i (B'.Vring 0 X V))) * hsq

/-- **(9.20)–(9.22)**: for `δ` small, the initial datum satisfies `F_in ≥ M/2`. (The micro part
`δ^{2/3} M₁^{1/2} F_{m,pos} = δ^{2/3}⟨X⟩^{−l}C̄_s^{−3}µ^{1/2}G(V̊)` has the positive leading part
`µ^{3/4}`, which dominates `|V̊|²µ` for large `V̊`; the macro part `M₁^{1/2}F_M(W₂(0))` is
supported in `|X| ≤ R` (`MacroInitialSupport`) and of size `‖W₂(0)‖_{L∞} ≲ δ^{2/3}` by
`A2_initial` and Sobolev embedding.) -/
theorem initial_half_lower (hsupp : MacroInitialSupport H) (C : ℝ) :
    ∃ δa : ℝ, 0 < δa ∧ ∀ δ, δ < δa → ∀ hR W1 Fm, IsConstructed H δ hR C W1 Fm → ∀ X V,
      (B.atScale (landau γ hγ hc ht) δ hR).M 0 X V / 2 ≤
        solF H (B.atScale (landau γ hγ hc ht) δ hR) W1 Fm 0 X V := by
  obtain ⟨KA, hKA⟩ := A2_initial_sup H hsupp
  obtain ⟨R, hRs⟩ := hsupp
  obtain ⟨cC, CC, hcC, hcomp⟩ := B.Cs_comparable
  have hr := B.P.one_lt_r
  set l := lInit B.r with hl
  set R' := max R 0 with hR'
  set jR := (√(1 + R' ^ 2)) ^ (-l) with hjR
  have hjR0 : 0 < jR := Real.rpow_pos_of_pos (by positivity) _
  set Kc := 4 * max KA 0 with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set q₀ := ∑ i, |Apos i| * 2 + jR⁻¹ * Kc * 10 with hq₀
  have hq₀0 : 0 ≤ q₀ := add_nonneg (Finset.sum_nonneg fun i _ ↦ by positivity) (by positivity)
  obtain ⟨Y, hY0, hY⟩ := exp_ge_poly q₀
  set L := (cC ^ 3)⁻¹ * (q₀ * (1 + Y)) with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨(1 / (2 * L + 2)) ^ (3 / 2 : ℝ), Real.rpow_pos_of_pos (by positivity) _,
    fun δ hδ hR W1 Fm hcon X V ↦ ?_⟩
  set B' := B.atScale (landau γ hγ hc ht) δ hR with hB'
  have hδ0 := hcon.delta_pos
  set d := δ ^ (2 / 3 : ℝ) with hd
  have hd0 : 0 ≤ d := Real.rpow_nonneg hδ0.le _
  have hLd : L * d ≤ 1 / 2 := by
    have h1 : d < 1 / (2 * L + 2) := by
      have := Real.rpow_lt_rpow hδ0.le hδ (by norm_num : (0 : ℝ) < 2 / 3)
      rwa [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num,
        Real.rpow_one] at this
    rw [lt_div_iff₀ (by positivity)] at h1
    linarith
  have hW1fam : IsMacroFamily (etaBar B.r) W1 := hcon.system.1
  have hsupW : ∀ Y : Vel 3, R ≤ ‖Y‖ → H.A2 W1 0 Y = 0 := hRs W1 hW1fam
  have hball : ∀ s, 0 ≤ s → H.X (2 * Par.k) Par.etaLow (W1 s) ≤
      (δ * Real.exp (-(omega γ B.r * s))) ^ (2 / 3 : ℝ) := fun s hs ↦
    ((hcon.bounds s hs).2.1).le
  have hW2 := hKA δ hδ0 hcon.delta_le W1 hW1fam hball X
  -- notation at `(X, V)`
  set w := B'.Vring 0 X V with hw
  have hC := B'.Cs_pos 0 X
  have hj := bracket_pos X
  set β := (B'.Cs 0 X ^ 3)⁻¹ with hβ
  set j := bracket X ^ (-l) with hjdef
  have hβ0 : 0 ≤ β := by positivity
  have hj0 : 0 ≤ j := Real.rpow_nonneg hj.le _
  -- `β j ≤ c⁻³`
  have hβj : β * j ≤ (cC ^ 3)⁻¹ := by
    have h := (hcomp (δ ^ (-ellR (landau γ hγ hc ht).γ B.r)) hR 0 le_rfl X).1
    have hRp : 0 ≤ (B.withR0 (δ ^ (-ellR (landau γ hγ hc ht).γ B.r)) hR).Rs 0 ^ (-B.r + 1) :=
      Real.rpow_nonneg (le_of_lt (Background.Rs_pos _ 0)) _
    have h1 : cC * bracket X ^ (-B.r + 1) ≤ B'.Cs 0 X :=
      le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hRp) hcC.le) h
    have h2 : (B'.Cs 0 X ^ 3)⁻¹ ≤ ((cC * bracket X ^ (-B.r + 1)) ^ 3)⁻¹ := by
      have hp : 0 < cC * bracket X ^ (-B.r + 1) := mul_pos hcC (Real.rpow_pos_of_pos hj _)
      exact inv_anti₀ (pow_pos hp 3) (pow_le_pow_left₀ hp.le h1 3)
    have h3 : ((cC * bracket X ^ (-B.r + 1)) ^ 3)⁻¹ * j = (cC ^ 3)⁻¹ * bracket X ^ (-1 : ℝ) := by
      rw [hjdef, hl, lInit, mul_pow, mul_inv, ← Real.rpow_natCast (bracket X ^ (-B.r + 1)) 3,
        ← Real.rpow_mul hj.le, ← Real.rpow_neg hj.le, mul_assoc, ← Real.rpow_add hj]
      congr 2; push_cast; ring
    have h4 : bracket X ^ (-1 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket X) (by norm_num)
    calc β * j ≤ ((cC * bracket X ^ (-B.r + 1)) ^ 3)⁻¹ * j := mul_le_mul_of_nonneg_right h2 hj0
      _ = (cC ^ 3)⁻¹ * bracket X ^ (-1 : ℝ) := h3
      _ ≤ (cC ^ 3)⁻¹ * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := mul_one _
  -- the coefficients of `F_M(W₂(0))`
  have hci : ∀ i, |Background.fmCoef (H.A2 W1 0 X) i| ≤ Kc * d * j * jR⁻¹ := by
    intro i
    by_cases hX : R ≤ ‖X‖
    · rw [hsupW X hX]
      have : Background.fmCoef (0 : Vel 3 × ℝ × ℝ) i = 0 := by
        fin_cases i <;> simp [Background.fmCoef]
      rw [this, abs_zero]; positivity
    · have hjj : jR ≤ j := by
        refine Real.rpow_le_rpow_of_nonpos hj ?_ (by rw [hl]; unfold lInit; linarith)
        unfold bracket
        refine Real.sqrt_le_sqrt ?_
        have : ‖X‖ ≤ R' := (le_of_lt (not_le.mp hX)).trans (le_max_left _ _)
        nlinarith [norm_nonneg X]
      have h1 := fmCoef_abs_le (H.A2 W1 0 X) i
      have h2 : ‖H.A2 W1 0 X‖ ≤ max KA 0 * d :=
        hW2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd0)
      have h3 : 1 ≤ j * jR⁻¹ := by rw [le_mul_inv_iff₀ hjR0]; linarith
      calc |Background.fmCoef (H.A2 W1 0 X) i| ≤ 4 * (max KA 0 * d) := by linarith
        _ = Kc * d * 1 := by rw [hKc]; ring
        _ ≤ Kc * d * (j * jR⁻¹) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
  -- the bracket
  have hQle : ∑ i, |Apos i| * |refPoly i w| + jR⁻¹ * Kc * ∑ i, |refPoly i w| ≤
      q₀ * (1 + ‖w‖ ^ 2) := by
    have hp := fun i ↦ refPoly_abs_le i w
    have h1 : ∑ i, |Apos i| * |refPoly i w| ≤ (∑ i, |Apos i| * 2) * (1 + ‖w‖ ^ 2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hp i) (abs_nonneg _)
    have h2 : ∑ i, |refPoly i w| ≤ 10 * (1 + ‖w‖ ^ 2) := by
      calc ∑ i, |refPoly i w| ≤ ∑ _i : Fin 5, 2 * (1 + ‖w‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hp i
        _ = 10 * (1 + ‖w‖ ^ 2) := by simp; ring
    have h3 : jR⁻¹ * Kc * ∑ i, |refPoly i w| ≤ jR⁻¹ * Kc * (10 * (1 + ‖w‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [hq₀]; nlinarith
  have hE : |β * d * j * ∑ i, Apos i * refPoly i w -
      β * ∑ i, Background.fmCoef (H.A2 W1 0 X) i * refPoly i w| ≤
      β * d * j * (∑ i, |Apos i| * |refPoly i w| + jR⁻¹ * Kc * ∑ i, |refPoly i w|) := by
    have h1 : |∑ i, Apos i * refPoly i w| ≤ ∑ i, |Apos i| * |refPoly i w| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (by simp [abs_mul]))
    have h2 : |∑ i, Background.fmCoef (H.A2 W1 0 X) i * refPoly i w| ≤
        d * j * (jR⁻¹ * Kc * ∑ i, |refPoly i w|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul]
      calc |Background.fmCoef (H.A2 W1 0 X) i| * |refPoly i w|
          ≤ (Kc * d * j * jR⁻¹) * |refPoly i w| :=
            mul_le_mul_of_nonneg_right (hci i) (abs_nonneg _)
        _ = _ := by ring
    have hbdj : 0 ≤ β * d * j := by positivity
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (β * d * j), abs_mul β, abs_of_nonneg hbdj, abs_of_nonneg hβ0]
    refine (add_le_add (mul_le_mul_of_nonneg_left h1 hbdj)
      (mul_le_mul_of_nonneg_left h2 hβ0)).trans (le_of_eq ?_)
    ring
  have hG : Gpos w = mu w ^ (1 / 4 : ℝ) - (∑ i, Apos i * refPoly i w) * √(mu w) := by
    simp only [Gpos, refBasis, Finset.sum_mul, mul_assoc]
  have hS : ∑ i, Background.fmCoef (H.A2 W1 0 X) i * refBasis i w =
      (∑ i, Background.fmCoef (H.A2 W1 0 X) i * refPoly i w) * √(mu w) := by
    simp only [refBasis, Finset.sum_mul, mul_assoc]
  have hM : B'.M 0 X V = √(mu w) * √(mu w) := by
    rw [B'.M_eq_mu, Real.mul_self_sqrt (Implosion.mu_pos_lb _).le]
  have hrep := solF_zero_rep H hcon X V
  simp only [] at hrep
  rw [hrep, hM, ← hw, hG, hS]
  refine half_lower_pt (Real.sqrt_nonneg _) (Real.rpow_nonneg (Implosion.mu_pos_lb w).le _) hβ0 hd0
      hj0 hE
    (by positivity) hQle hβj ?_ hq₀0 fun hY' ↦ sqrt_mu_mul_le (le_trans ?_ (hY _ hY'))
  · rw [hL] at hLd; linarith
  · exact hQle

/-- The perturbation `F̃ = F̃_m + F_M(W₁ + A₂(W₁))` of the constructed solution solves the
perturbation equation, i.e. (10.1) with `g = 0`, on every `[0, T)` (from `IsSystem` through the
framework's `selfSimilar_of_system` and `isPerturbationSolution_iff`; phase regularity of
`F_M(W)` for `W ∈ IsMacroRegular`). -/
theorem constructed_augmented {δ : ℝ} {hR : 1 ≤ δ ^ (-ellR γ B.r)} {C : ℝ}
    {W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} (hcon : IsConstructed H δ hR C W1 Fm) (T : ℝ) :
    IsAugmentedSolutionOn H (B.atScale (landau γ hγ hc ht) δ hR) δ 0 W1 T
      (fun s X V ↦ Fm s X V +
        (B.atScale (landau γ hγ hc ht) δ hR).FM s (W1 s + H.A2 W1 s) X V) := by
  set B' := B.atScale (landau γ hγ hc ht) δ hR with hB'
  have hB : B.Sibling B' := sibling_atScale B (landau γ hγ hc ht) hR
  have hfam : IsMacroFamily (etaBar B.r) W1 := hcon.system.1
  have hA2 := (H.A2_solves W1 hfam).1
  have hFm : IsRegularFamily (etaBar B.r) Fm := hcon.system.2.1
  have hWc : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 ↦ (fun τ ↦ W1 τ + H.A2 W1 τ) p.1 p.2) :=
    hfam.1.add hA2.1
  let G (p : ℝ × Vel 3 × Vel 3) : ℝ :=
    Fm p.1 p.2.1 p.2.2 + B'.FM p.1 (W1 p.1 + H.A2 W1 p.1) p.2.1 p.2.2
  have hsm : ContDiff ℝ ∞ G :=
    hFm.1.add (B'.contDiff_FM_rm (W := fun τ ↦ W1 τ + H.A2 W1 τ) hWc)
  have hslice (s : ℝ) (X V : Vel 3) :
      DifferentiableAt ℝ (fun τ : ℝ ↦ Fm τ X V + B'.FM τ (W1 τ + H.A2 W1 τ) X V) s := by
    have hd : Differentiable ℝ G := hsm.differentiable (by simp)
    let k (τ : ℝ) : ℝ × Vel 3 × Vel 3 := (τ, X, V)
    have hk : DifferentiableAt ℝ k s :=
      differentiableAt_id.prodMk (differentiableAt_const (X, V))
    change DifferentiableAt ℝ (G ∘ k) s
    clear_value G k
    exact (hd (k s)).comp s hk
  have hreg : ∀ s, 0 ≤ s → ∀ X,
      IsSchwartzFn ((fun τ Y U ↦ Fm τ Y U + B'.FM τ (W1 τ + H.A2 W1 τ) Y U) s X) := by
    intro s _ X
    obtain ⟨φ, hφ⟩ := (hFm.isPhaseRegular s).schwartzFn X
    obtain ⟨ψ, hψ⟩ := B'.isSchwartzFn_FM_rm s (W1 s + H.A2 W1 s) X
    exact ⟨φ + ψ, by funext U; simp [hφ, hψ]⟩
  have hSS := selfSimilar_of_system H hB hcon.system
  have hPS := (B'.isPerturbationSolution_iff (landau γ hγ hc ht) δ _ hreg hsm).1 hSS
  refine ⟨fun s hs ↦ ?_, fun X V ↦ ?_, fun s hs X V ↦ ?_⟩
  · exact isPhaseRegular_add (hFm.isPhaseRegular s)
      (isPhaseRegular_FM B' hs.1 (Background.isMacroRegular_add_bs (hfam.2.1 s).1 (hA2.2.1 s).1))
  · exact (hslice 0 X V).continuousAt.continuousWithinAt
  · have hd := hslice s X V
    have heq := hPS.2.2 s hs.1 X V
    refine hd.hasDerivAt.congr_deriv ?_
    simp only [augRHS, zero_mul, add_zero]
    unfold Background.eps
    linarith

/-- `‖F̃(s)‖_{Y^{2k+2}_{η̄}} ≲ δ^ℓ` along the constructed solution, from (9.13)
(`IsConstructed.bounds`) and `‖F_M(W)‖_{Y^{2k+2}_{η̄}} ≲ ‖W‖_{X^{2k+2}_{η̄}}`. -/
theorem constructed_Yn_le (C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ hR W1 Fm, IsConstructed H δ hR C W1 Fm → ∀ s, 0 ≤ s →
      (B.atScale (landau γ hγ hc ht) δ hR).YkNormSq Wt s Par.ν (2 * Par.k + 2) (etaBar B.r)
        (fun X V ↦ Fm s X V + (B.atScale (landau γ hγ hc ht) δ hR).FM s (W1 s + H.A2 W1 s) X V)
        ≤ ENNReal.ofReal ((K * δ ^ ell) ^ 2) := by
  obtain ⟨CF, hCF0, hCF⟩ := Background.CrossAux.YkNorm_FM_le_even B Wt Par.ν_pos
    (k := 2 * Par.k + 2) ⟨Par.k + 1, by ring⟩ (etaBar B.r) (H.ϖ (2 * Par.k + 2) (etaBar B.r))
    (H.ϖ_pos _ _)
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  refine ⟨√2 * ((1 + CF) * C'), by positivity, fun δ hR W1 Fm hcon s hs ↦ ?_⟩
  set B' := B.atScale (landau γ hγ hc ht) δ hR with hB'
  have hB : B.Sibling B' := sibling_atScale B (landau γ hγ hc ht) hR
  have hfam : IsMacroFamily (etaBar B.r) W1 := hcon.system.1
  have hA2 := (H.A2_solves W1 hfam).1
  set W := W1 s + H.A2 W1 s with hW
  have hWr : IsMacroRegular (etaBar B.r) W :=
    Background.isMacroRegular_add_bs (hfam.2.1 s).1 (hA2.2.1 s).1
  have hFmR : IsPhaseRegular (etaBar B.r) (Fm s) := hcon.system.2.1.isPhaseRegular s
  have hsmW : PhaseCalc.Sm (B'.FM s W) := Background.FMAux.sm_FM B' s hWr.1
  set n := 2 * Par.k + 2 with hn
  have hfF : B'.YkNormSq Wt s Par.ν n (etaBar B.r) (Fm s) < ⊤ :=
    lwp_YkNormSq_lt_top B Wt _ _ _ B' hB s hs _ hFmR
  have hfW : B'.YkNormSq Wt s Par.ν n (etaBar B.r) (B'.FM s W) < ⊤ :=
    Background.CrossAux.YkNormSq_FM_lt_top B' Wt hs _ _ hWr
  set YF := B'.YkNorm Wt s Par.ν n (etaBar B.r) (Fm s) with hYF
  set YW := B'.YkNorm Wt s Par.ν n (etaBar B.r) (B'.FM s W) with hYW
  have hYF0 : 0 ≤ YF := Real.sqrt_nonneg _
  have hYW0 : 0 ≤ YW := Real.sqrt_nonneg _
  have eF : B'.YkNormSq Wt s Par.ν n (etaBar B.r) (Fm s) = ENNReal.ofReal (YF ^ 2) := by
    rw [hYF, Background.YkNorm, Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hfF.ne]
  have eW : B'.YkNormSq Wt s Par.ν n (etaBar B.r) (B'.FM s W) = ENNReal.ofReal (YW ^ 2) := by
    rw [hYW, Background.YkNorm, Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hfW.ne]
  obtain ⟨-, -, -, b4⟩ := hcon.bounds s hs
  have hX0 : 0 ≤ H.X n (etaBar B.r) W := Real.sqrt_nonneg _
  have hYWle : YW ≤ CF * H.X n (etaBar B.r) W := hCF B' hB s hs W hWr
  have hδl : 0 ≤ δ ^ ell := Real.rpow_nonneg hcon.delta_pos.le _
  have hsum : YF + YW ≤ (1 + CF) * C' * δ ^ ell := by
    have hb : H.X n (etaBar B.r) W + YF ≤ C' * δ ^ ell :=
      b4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδl)
    have e : (1 + CF) * (H.X n (etaBar B.r) W + YF) =
        H.X n (etaBar B.r) W + YF + CF * H.X n (etaBar B.r) W + CF * YF := by ring
    have h1 := mul_nonneg hCF0 hYF0
    have h2 := mul_le_mul_of_nonneg_left hb (by linarith : (0 : ℝ) ≤ 1 + CF)
    calc YF + YW ≤ (1 + CF) * (H.X n (etaBar B.r) W + YF) := by rw [e]; linarith
      _ ≤ (1 + CF) * (C' * δ ^ ell) := h2
      _ = _ := by ring
  have h2 : 2 * YF ^ 2 + 2 * YW ^ 2 ≤ (√2 * ((1 + CF) * C') * δ ^ ell) ^ 2 := by
    have e : (√2 * ((1 + CF) * C') * δ ^ ell) ^ 2 = 2 * ((1 + CF) * C' * δ ^ ell) ^ 2 := by
      rw [mul_assoc, mul_pow, Real.sq_sqrt (by norm_num)]
    have hS : (YF + YW) ^ 2 ≤ ((1 + CF) * C' * δ ^ ell) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg hYF0 hYW0) hsum 2
    have := mul_nonneg hYF0 hYW0
    linarith
  refine (YkNormSq_add_le B' Wt s Par.ν n (etaBar B.r) hFmR.1 hsmW).trans ?_
  rw [eF, eW, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal h2

/-- `‖F̃(s)‖_{Y^{k_L}_{η̄}} ≲ δ^ℓ` along the constructed solution, from (9.13)
(`IsConstructed.bounds`), `k_L ≤ 2k + 2`, `ν ≤ 1` and the comparability `‖F_M(W)‖_{Y^{2k+2}_{η̄}}
≲ ‖W‖_{X^{2k+2}_{η̄}}` (framework `YNorm_FM_comparable`; uses `MacroStability.ϖ_pos`). -/
theorem constructed_ykL_le (hk : kL ≤ Par.k) (C : ℝ) :
    ∃ K : ℝ, ∀ δ hR W1 Fm, IsConstructed H δ hR C W1 Fm → ∀ s, 0 ≤ s →
      ykL Wt (B.atScale (landau γ hγ hc ht) δ hR) Par s (fun X V ↦ Fm s X V +
        (B.atScale (landau γ hγ hc ht) δ hR).FM s (W1 s + H.A2 W1 s) X V) ≤ K * δ ^ ell := by
  obtain ⟨K, hK0, hK⟩ := constructed_Yn_le H C
  refine ⟨K, fun δ hR W1 Fm hcon s hs ↦ ?_⟩
  have h := (YkNormSq_mono_k _ Wt s Par.ν_pos Par.ν_le_one (by omega : kL ≤ 2 * Par.k + 2)
    (etaBar B.r) _).trans (hK δ hR W1 Fm hcon s hs)
  have hδl : 0 ≤ δ ^ ell := Real.rpow_nonneg hcon.delta_pos.le _
  unfold ykL Background.YkNorm
  calc _ ≤ √((K * δ ^ ell) ^ 2) :=
        Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) h)
    _ = K * δ ^ ell := Real.sqrt_sq (mul_nonneg hK0 hδl)

/-- **Positivity of the constructed solution** (BCGJVY (9.20)–(9.22): `F_in > M/2`; then
Proposition 10.2 (`gaussian_lower_bound`) along the solution, whose `Y^{k_L}_{η̄}` norm stays
`≲ δ^{2ℓ}` by (9.13)): for `δ` small, `F(s) > 0` for all `s ≥ 0`. -/
theorem constructed_pos (hadm : Admissible γ B.r) (hsupp : MacroInitialSupport H)
    (hk : kL ≤ Par.k) (C : ℝ) :
    ∃ δp : ℝ, 0 < δp ∧ ∀ δ, δ < δp → ∀ hR W1 Fm, IsConstructed H δ hR C W1 Fm →
      ∀ s, 0 ≤ s → ∀ X V, 0 < solF H (B.atScale (landau γ hγ hc ht) δ hR) W1 Fm s X V := by
  obtain ⟨a₀, ζ, ha₀, hζ, hgl⟩ := gaussian_lower_bound hγ hc ht B Wt Par H hadm
  obtain ⟨b, hb, hgl'⟩ := hgl a₀ le_rfl
  obtain ⟨δa, hδa, hinit⟩ := initial_half_lower H hsupp C
  obtain ⟨K, hK⟩ := constructed_ykL_le H hk C
  have hell : (0 : ℝ) < ell := by unfold ell; norm_num
  set δy := (ζ / (|K| + 1)) ^ (1 / ell) with hδy
  have hδy0 : 0 < δy := Real.rpow_pos_of_pos (div_pos hζ (by positivity)) _
  refine ⟨min δa δy, lt_min hδa hδy0, fun δ hδ hR W1 Fm hcon s hs X V ↦ ?_⟩
  set B' := B.atScale (landau γ hγ hc ht) δ hR with hB'
  have hδ0 := hcon.delta_pos
  -- smallness of `‖F̃‖_{Y^{k_L}_{η̄}}`
  have hsmall : ∀ τ ∈ Ico (0 : ℝ) (s + 1), ykL Wt B' Par τ (fun X V ↦ Fm τ X V +
      B'.FM τ (W1 τ + H.A2 W1 τ) X V) < ζ := by
    intro τ hτ
    refine (hK δ hR W1 Fm hcon τ hτ.1).trans_lt ?_
    have h1 : δ ^ ell < δy ^ ell :=
      Real.rpow_lt_rpow hδ0.le (lt_of_lt_of_le hδ (min_le_right _ _)) hell
    have h2 : δy ^ ell = ζ / (|K| + 1) := by
      rw [hδy, ← Real.rpow_mul (div_pos hζ (by positivity)).le, one_div_mul_cancel hell.ne',
        Real.rpow_one]
    have h3 : 0 ≤ δ ^ ell := Real.rpow_nonneg hδ0.le _
    calc K * δ ^ ell ≤ |K| * δ ^ ell := mul_le_mul_of_nonneg_right (le_abs_self K) h3
      _ ≤ (|K| + 1) * δ ^ ell := mul_le_mul_of_nonneg_right (by linarith) h3
      _ < (|K| + 1) * (ζ / (|K| + 1)) := by rw [← h2]; gcongr
      _ = ζ := by field_simp
  -- the initial lower bound `F_in ≥ ½ M(0)^{a₀}`
  have hin : ∀ (X : Vel 3) V, 1 / 2 * bracket X ^ (-(0 : ℝ)) * B'.M 0 X V ^ a₀ ≤ B'.M 0 X V +
      √(B'.M1 0 X V) * (fun X V ↦ Fm 0 X V + B'.FM 0 (W1 0 + H.A2 W1 0) X V) X V := by
    intro X V
    have hM : 0 < B'.M 0 X V := by rw [B'.M_eq_mu]; exact Implosion.mu_pos_lb _
    have hM1 : B'.M 0 X V ≤ 1 := by rw [B'.M_eq_mu]; exact lwp_mu_le_one _
    have hpow : B'.M 0 X V ^ a₀ ≤ B'.M 0 X V := by
      calc B'.M 0 X V ^ a₀ ≤ B'.M 0 X V ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hM hM1 ha₀
        _ = B'.M 0 X V := Real.rpow_one _
    have h := hinit δ (lt_of_lt_of_le hδ (min_le_left _ _)) hR W1 Fm hcon X V
    rw [neg_zero, Real.rpow_zero, mul_one]
    calc 1 / 2 * B'.M 0 X V ^ a₀ ≤ B'.M 0 X V / 2 := by linarith
      _ ≤ _ := h
  have h := hgl' 0 ⟨le_rfl, by norm_num⟩ (1 / 2) (by norm_num) δ hδ0 hcon.delta_le B'
    (sibling_atScale B (landau γ hγ hc ht) hR) W1 (s + 1) _ (constructed_augmented H hcon (s + 1))
    hsmall hin s ⟨hs, by linarith⟩ X V
  have hpos : 0 < 1 / 2 * Real.exp (b * (δ⁻¹ - (B'.eps (landau γ hγ hc ht) δ s)⁻¹)) *
      bracket X ^ (-(0 : ℝ)) * B'.M s X V ^ a₀ := by
    have hM : 0 < B'.M s X V := by rw [B'.M_eq_mu]; exact Implosion.mu_pos_lb _
    have := Real.rpow_pos_of_pos hM a₀
    have := Real.exp_pos (b * (δ⁻¹ - (B'.eps (landau γ hγ hc ht) δ s)⁻¹))
    rw [neg_zero, Real.rpow_zero, mul_one]
    positivity
  exact lt_of_lt_of_le hpos h

/-- **The lift is a Landau solution** (BCGJVY §9.1 and §9.3 Step 2): from the framework's
`selfSimilar_of_system` and `isKineticSolution_of_selfSimilar` (which also give the Schwartz
velocity slices), with positivity from `constructed_pos`. -/
theorem landauSolution_of_constructed {δ : ℝ} {hR : 1 ≤ δ ^ (-ellR γ B.r)} {C : ℝ}
    {W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} (hcon : IsConstructed H δ hR C W1 Fm)
    (hpos : ∀ s, 0 ≤ s → ∀ X V, 0 < solF H (B.atScale (landau γ hγ hc ht) δ hR) W1 Fm s X V) :
    IsLandauSolution γ δ 1 (solf H (B.atScale (landau γ hγ hc ht) δ hR) W1 Fm) := by
  set B' := B.atScale (landau γ hγ hc ht) δ hR
  have hSS := selfSimilar_of_system H (sibling_atScale B (landau γ hγ hc ht) hR) hcon.system
  have hsS : IsSelfSimilarSolution (landau γ hγ hc ht) 0 B'.cx B'.cv δ (solF H B' W1 Fm) := hSS
  have hK := isKineticSolution_of_selfSimilar (landau γ hγ hc ht) (by simp) hsS
  obtain ⟨hS, hCt, hE⟩ := hK
  have hlog : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ -Real.log (1 - t) := fun t ht ↦
    neg_nonneg.mpr (Real.log_nonpos (by linarith [ht.2]) (by linarith [ht.1]))
  refine ⟨fun t ht x v ↦ ?_, hS, hCt, fun x v ↦ ?_, hE⟩
  · simp only [solf, ssLift, Real.rpow_zero, one_mul]
    exact hpos _ (hlog t ht) _ _
  · -- continuity in `t` of the lift
    have hF : Continuous fun p : ℝ × Vel 3 × Vel 3 ↦ solF H B' W1 Fm p.1 p.2.1 p.2.2 :=
      hsS.2.1.continuous
    refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    have h1 : 0 < 1 - t := by linarith [ht.2]
    have hc1 : ContinuousAt (fun τ : ℝ ↦ 1 - τ) t :=
      (continuous_const.sub continuous_id).continuousAt
    have hlogc : ContinuousAt (fun τ : ℝ ↦ -Real.log (1 - τ)) t :=
      ((Real.continuousAt_log h1.ne').comp hc1).neg
    have hpow : ∀ a : ℝ, ContinuousAt (fun τ : ℝ ↦ (1 - τ) ^ a) t := fun a ↦
      (Real.continuousAt_rpow_const _ _ (Or.inl h1.ne')).comp hc1
    have hin : ContinuousAt (fun τ : ℝ ↦ (-Real.log (1 - τ), (1 - τ) ^ (-B'.cx) • x,
        (1 - τ) ^ (-B'.cv) • v)) t :=
      hlogc.prodMk (((hpow _).smul continuousAt_const).prodMk ((hpow _).smul continuousAt_const))
    have := hF.continuousAt.comp hin
    simpa [solf, ssLift, Function.comp_def] using this

/-! ### Steps 1–3 of the proof of Theorem 1.1 -/

/-! ### Hydrodynamic fields from the moment formulas (generic) -/

section HydroGeneric

variable {mass en Cs : Vel 3 → ℝ} {mom U : Vel 3 → Vel 3} {W : MacroField}

/-- The hydrodynamic mass density is bounded above and uniformly separated from zero. -/
theorem hydro_bounds {c₀ C₀ R KW : ℝ}
    (hmass : ∀ X, mass X = Cs X ^ 3 + (W X).2.1 + (W X).2.2)
    (hpos : ∀ X, 0 < Cs X ^ 3 + (W X).2.1 + (W X).2.2)
    (hmc : Continuous (fun X ↦ Cs X ^ 3 + (W X).2.1 + (W X).2.2))
    (hCs : ∀ X, c₀ ≤ Cs X ∧ Cs X ≤ C₀) (hc₀ : 0 < c₀) (hWz : ∀ X : Vel 3, R ≤ ‖X‖ → W X = 0)
    (hW : ∀ X, ‖W X‖ ≤ KW) :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ X, c₁ ≤ mass X ∧ mass X ≤ c₂) ∧ True := by
  have hP : ∀ X, |(W X).2.1| ≤ KW := fun X ↦
    ((norm_fst_le (W X).2).trans (norm_snd_le (W X))).trans (hW X)
  have hBc : ∀ X, |(W X).2.2| ≤ KW := fun X ↦
    ((norm_snd_le (W X).2).trans (norm_snd_le (W X))).trans (hW X)
  obtain ⟨X₀, -, hmin⟩ := (isCompact_closedBall (0 : Vel 3) (max R 0)).exists_isMinOn
    ⟨0, by simp⟩ hmc.continuousOn
  refine ⟨⟨min (Cs X₀ ^ 3 + (W X₀).2.1 + (W X₀).2.2) (c₀ ^ 3), C₀ ^ 3 + 2 * KW,
    lt_min (hpos X₀) (pow_pos hc₀ 3), fun X ↦ ?_⟩, trivial⟩
  rw [hmass X]
  constructor
  · by_cases hX : ‖X‖ ≤ max R 0
    · exact (min_le_left _ _).trans (hmin (by simpa using hX))
    · rw [hWz X ((le_max_left R 0).trans (not_le.mp hX).le)]
      simp only [Prod.snd_zero, Prod.fst_zero, add_zero]
      exact (min_le_right _ _).trans (pow_le_pow_left₀ hc₀.le (hCs X).1 3)
  · have h1 := hP X; have h2 := hBc X
    have h3 := pow_le_pow_left₀ (hc₀.trans_le (hCs X).1).le (hCs X).2 3
    linarith [le_abs_self ((W X).2.1), le_abs_self ((W X).2.2)]

/-- The hydrodynamic momentum norm and energy have a common upper bound. -/
theorem hydro_bounds2 {c₀ C₀ KU KW : ℝ}
    (hmom : ∀ X, mom X = (Cs X ^ 3 + (W X).2.1 + (W X).2.2) • U X + Cs X • (W X).1)
    (hen : ∀ X, en X = (Cs X ^ 3 + (W X).2.1 + (W X).2.2) * ‖U X‖ ^ 2 +
      2 * Cs X * ⟪U X, (W X).1⟫ + 3 * Cs X ^ 2 * ((W X).2.1 + 3 / 5 * Cs X ^ 3))
    (hpos : ∀ X, 0 < Cs X ^ 3 + (W X).2.1 + (W X).2.2)
    (hCs : ∀ X, c₀ ≤ Cs X ∧ Cs X ≤ C₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hU : ∀ X, ‖U X‖ ≤ KU) (hKU0 : 0 ≤ KU) (hKW0 : 0 ≤ KW) (hW : ∀ X, ‖W X‖ ≤ KW) :
    (∃ K : ℝ, ∀ X, ‖mom X‖ ≤ K ∧ en X ≤ K) ∧ True := by
  refine ⟨⟨((C₀ ^ 3 + 2 * KW) * KU + C₀ * KW) + ((C₀ ^ 3 + 2 * KW) * KU ^ 2 +
    2 * C₀ * (KU * KW) + 3 * C₀ ^ 2 * (KW + 3 / 5 * C₀ ^ 3)), fun X ↦ ?_⟩, trivial⟩
  have hm0 := hpos X
  have hCX : 0 < Cs X := hc₀.trans_le (hCs X).1
  have hCle := (hCs X).2
  have h1 : |(W X).2.1| ≤ KW := ((norm_fst_le (W X).2).trans (norm_snd_le (W X))).trans (hW X)
  have h2 : |(W X).2.2| ≤ KW := ((norm_snd_le (W X).2).trans (norm_snd_le (W X))).trans (hW X)
  have h3 := pow_le_pow_left₀ hCX.le hCle 3
  have hmle : Cs X ^ 3 + (W X).2.1 + (W X).2.2 ≤ C₀ ^ 3 + 2 * KW := by
    linarith [le_abs_self ((W X).2.1), le_abs_self ((W X).2.2)]
  have hUn := hU X
  have hUWn : ‖(W X).1‖ ≤ KW := (norm_fst_le (W X)).trans (hW X)
  have hm' : 0 ≤ C₀ ^ 3 + 2 * KW := add_nonneg (pow_nonneg hC₀.le 3) (by linarith)
  have hC3 : 0 ≤ C₀ ^ 3 := pow_nonneg hC₀.le 3
  have hy : 0 ≤ KW + 3 / 5 * C₀ ^ 3 := add_nonneg hKW0 (by linarith)
  have hA : 0 ≤ (C₀ ^ 3 + 2 * KW) * KU + C₀ * KW :=
    add_nonneg (mul_nonneg hm' hKU0) (mul_nonneg hC₀.le hKW0)
  have hB : 0 ≤ (C₀ ^ 3 + 2 * KW) * KU ^ 2 + 2 * C₀ * (KU * KW) +
      3 * C₀ ^ 2 * (KW + 3 / 5 * C₀ ^ 3) :=
    add_nonneg (add_nonneg (mul_nonneg hm' (sq_nonneg _))
      (mul_nonneg (by linarith) (mul_nonneg hKU0 hKW0)))
      (mul_nonneg (by nlinarith [sq_nonneg C₀]) hy)
  constructor
  · rw [hmom]
    calc _ ≤ ‖(Cs X ^ 3 + (W X).2.1 + (W X).2.2) • U X‖ + ‖Cs X • (W X).1‖ := norm_add_le _ _
      _ ≤ (C₀ ^ 3 + 2 * KW) * KU + C₀ * KW := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hm0,
          abs_of_pos hCX]
        exact add_le_add (mul_le_mul hmle hUn (norm_nonneg _) hm')
          (mul_le_mul hCle hUWn (norm_nonneg _) hC₀.le)
      _ ≤ _ := le_add_of_nonneg_right hB
  · rw [hen]
    have t1 : (Cs X ^ 3 + (W X).2.1 + (W X).2.2) * ‖U X‖ ^ 2 ≤ (C₀ ^ 3 + 2 * KW) * KU ^ 2 :=
      mul_le_mul hmle (pow_le_pow_left₀ (norm_nonneg _) hUn 2) (sq_nonneg _) hm'
    have t2 : 2 * Cs X * ⟪U X, (W X).1⟫ ≤ 2 * C₀ * (KU * KW) := by
      have hi1 := abs_real_inner_le_norm (U X) (W X).1
      have hi2 := mul_le_mul hUn hUWn (norm_nonneg _) hKU0
      have hi : ⟪U X, (W X).1⟫ ≤ KU * KW := (le_abs_self _).trans (hi1.trans hi2)
      have hi' : -(KU * KW) ≤ ⟪U X, (W X).1⟫ := by linarith [neg_abs_le ⟪U X, (W X).1⟫]
      have hKK : 0 ≤ KU * KW := mul_nonneg hKU0 hKW0
      have := mul_le_mul_of_nonneg_left hi hCX.le
      have := mul_le_mul_of_nonneg_right hCle hKK
      linarith
    have t3 : 3 * Cs X ^ 2 * ((W X).2.1 + 3 / 5 * Cs X ^ 3) ≤
        3 * C₀ ^ 2 * (KW + 3 / 5 * C₀ ^ 3) := by
      have hx : (W X).2.1 + 3 / 5 * Cs X ^ 3 ≤ KW + 3 / 5 * C₀ ^ 3 := by
        linarith [le_abs_self ((W X).2.1)]
      have hz : Cs X ^ 2 ≤ C₀ ^ 2 := pow_le_pow_left₀ hCX.le hCle 2
      rcases le_total 0 ((W X).2.1 + 3 / 5 * Cs X ^ 3) with h | h
      · linarith [mul_le_mul hz hx h (sq_nonneg C₀)]
      · linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (Cs X)) h,
          mul_nonneg (sq_nonneg C₀) hy]
    linarith

/-- Assume `∀ X, mom X = (Cs X ^ 3 + (W X).2.1 + (W X).2.2) • U X + Cs X • (W X).1`, `∀ X, c₀ ≤ Cs
X ∧ Cs X ≤ C₀`, `∀ X : Vel 3, R ≤ ‖X‖ → W X = 0`, `U` converges to `0` along `cocompact (Vel 3)`,
and `0 < c₀`. Then `mom` converges to `0` along `cocompact (Vel 3)`. -/
theorem hydro_mom_decay {c₀ C₀ R : ℝ}
    (hmom : ∀ X, mom X = (Cs X ^ 3 + (W X).2.1 + (W X).2.2) • U X + Cs X • (W X).1)
    (hCs : ∀ X, c₀ ≤ Cs X ∧ Cs X ≤ C₀) (hWz : ∀ X : Vel 3, R ≤ ‖X‖ → W X = 0)
    (hU : Tendsto U (cocompact (Vel 3)) (𝓝 0)) (hc₀ : 0 < c₀) :
    Tendsto mom (cocompact (Vel 3)) (𝓝 0) := by
  have hev : ∀ᶠ X in cocompact (Vel 3), ‖mom X‖ ≤ C₀ ^ 3 * ‖U X‖ := by
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop R] with X hX
    have hCX : 0 < Cs X := hc₀.trans_le (hCs X).1
    rw [hmom X, hWz X hX]
    simp only [Prod.fst_zero, Prod.snd_zero, add_zero, smul_zero]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hCX 3)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hCX.le (hCs X).2 3) (norm_nonneg _)
  refine squeeze_zero_norm' hev ?_
  have := (hU.norm).const_mul (C₀ ^ 3)
  simpa using this

/-- The hydrodynamic energy tends to a strictly positive constant at spatial infinity. -/
theorem hydro_energy_limit {R Rinf Cinf : ℝ}
    (hen : ∀ X, en X = (Cs X ^ 3 + (W X).2.1 + (W X).2.2) * ‖U X‖ ^ 2 +
      2 * Cs X * ⟪U X, (W X).1⟫ + 3 * Cs X ^ 2 * ((W X).2.1 + 3 / 5 * Cs X ^ 3))
    (hWz : ∀ X : Vel 3, R ≤ ‖X‖ → W X = 0) (hU : Tendsto U (cocompact (Vel 3)) (𝓝 0))
    (hCinf : 0 < Cinf) (hfar : ∀ X : Vel 3, Rinf ≤ ‖X‖ → Cs X = Cinf) :
    ∃ e : ℝ, 0 < e ∧ Tendsto en (cocompact (Vel 3)) (𝓝 e) := by
  refine ⟨3 * Cinf ^ 2 * (3 / 5 * Cinf ^ 3),
    mul_pos (mul_pos three_pos (pow_pos hCinf 2)) (mul_pos (by norm_num) (pow_pos hCinf 3)), ?_⟩
  have hev : (fun X ↦ Cinf ^ 3 * ‖U X‖ ^ 2 + 3 * Cinf ^ 2 * (3 / 5 * Cinf ^ 3))
      =ᶠ[cocompact (Vel 3)] en := by
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (max R Rinf)] with X hX
    rw [hen X, hWz X ((le_max_left _ _).trans hX), hfar X ((le_max_right _ _).trans hX)]
    simp only [Prod.fst_zero, Prod.snd_zero, add_zero, zero_add, inner_zero_right, mul_zero]
  refine Tendsto.congr' hev ?_
  have := (((hU.norm).pow 2).const_mul (Cinf ^ 3)).add_const (3 * Cinf ^ 2 * (3 / 5 * Cinf ^ 3))
  simpa using this

end HydroGeneric

/-- Gaussian upper bound of the initial data (step in the proof of `initial_data_properties`). -/
private theorem initial_data_properties_step2 {C δ : ℝ} (hR : 1 ≤ δ ^ (-ellR γ B.r))
    {W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} (hcon : IsConstructed H δ hR C W1 Fm)
    {fin : Vel 3 → Vel 3 → ℝ} {B' : Background} {l : ℝ} (hl : l = lInit B.r) {W2 : MacroField}
    {R : ℝ} (hW2zero : ∀ X : Vel 3, R ≤ ‖X‖ → W2 X = 0) (hW2c : ContDiff ℝ ∞ W2) (hδ0 : 0 < δ)
    (hfin : ∀ x v, fin x v = B'.M 0 x v + √(B'.M1 0 x v) * (δ ^ (2 / 3 : ℝ) * FmPos B' l x v + B'.FM
    0 W2 x v)) (hr : 1 < B.P.r)
    {c₀ C₀ : ℝ} (hc₀pos : 0 < c₀) (hCs : ∀ X, c₀ ≤ B'.Cs 0 X ∧ B'.Cs 0 X ≤ C₀) (hC₀pos : 0 < C₀)
    {KU' : ℝ} (hU : ∀ X, ‖B'.Ubar X‖ ≤ KU') :
    ∃ c K, 0 < K ∧ ∀ (x v : Vel 3), fin x v ≤ c * rexp (-K * ‖v‖ ^ 2) := by
  -- Gaussian decay in `v`
  have hb : ∀ i, ∃ K, 0 ≤ K ∧ ∀ w, |refBasis i w| ≤ K := fun i ↦
    bounded_of_isSchwartzFn (Implosion.isSchwartzFn_refBasis_lb i)
  choose Kb hKb0 hKb using hb
  obtain ⟨KG, hKG0, hKG⟩ := bounded_of_isSchwartzFn isSchwartzFn_Gpos
  have hcoef : ∀ i, ∃ K, 0 ≤ K ∧ ∀ X, ‖Background.fmCoef (W2 X) i‖ ≤ K := fun i ↦
    bounded_of_vanish (R := R) ((contDiff_fmCoef i).continuous.comp hW2c.continuous)
      (fun X (hX : R ≤ ‖X‖) ↦ by
        simp only [hW2zero X hX]; fin_cases i <;> simp [Background.fmCoef])
  choose Kc hKc0 hKc using hcoef
  set cμ := √((2 * π * (3 / 5)) ^ (-(3 : ℝ) / 2)) with hcμ
  have hsμ : ∀ w, √(mu w) = cμ * gauss (5 / 12) w := fun w ↦ congrFun sqrt_mu_eq_gauss w
  have hgauss1 : ∀ w, gauss (5 / 12) w ≤ 1 := fun w ↦ by
    unfold gauss; rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖w‖]
  have hgauss0 : ∀ w, 0 ≤ gauss (5 / 12) w := fun w ↦ (Real.exp_pos _).le
  set Kbr := cμ + (c₀ ^ 3)⁻¹ * (KG + ∑ i, Kc i * Kb i) with hKbr
  have hrep : ∀ X V, fin X V = √(mu (B'.Vring 0 X V)) * (√(mu (B'.Vring 0 X V)) +
      (B'.Cs 0 X ^ 3)⁻¹ * (δ ^ (2 / 3 : ℝ) * bracket X ^ (-l) * Gpos (B'.Vring 0 X V) +
        ∑ i, Background.fmCoef (W2 X) i * refBasis i (B'.Vring 0 X V))) := by
    intro X V
    have hC := B'.Cs_pos 0 X
    have hsq : B'.Cs 0 X ^ (-(3 / 2 : ℝ)) * B'.Cs 0 X ^ (-(3 / 2 : ℝ)) =
        (B'.Cs 0 X ^ 3)⁻¹ := by
      rw [← Real.rpow_add hC, ← Real.rpow_natCast, ← Real.rpow_neg hC.le]; norm_num
    have hmu := Real.mul_self_sqrt (Implosion.mu_pos_lb (B'.Vring 0 X V)).le
    have hS : ∑ i, Background.fmCoef (W2 X) i * B'.basis i 0 X V =
        B'.Cs 0 X ^ (-(3 / 2 : ℝ)) *
          ∑ i, Background.fmCoef (W2 X) i * refBasis i (B'.Vring 0 X V) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Implosion.SymCalcT.basis_eq_rpow]; ring
    rw [hfin, FmPos_eq, Background.FM_eq_sum, hS, sqrt_M1_eq, B'.M_eq_mu]
    linear_combination (-1 : ℝ) * hmu + (√(mu (B'.Vring 0 X V)) *
      (δ ^ (2 / 3 : ℝ) * bracket X ^ (-l) * Gpos (B'.Vring 0 X V) +
        ∑ i, Background.fmCoef (W2 X) i * refBasis i (B'.Vring 0 X V))) * hsq
  have hδ1 : δ ^ (2 / 3 : ℝ) ≤ 1 :=
    Real.rpow_le_one hδ0.le hcon.delta_le (by norm_num)
  have hl0 : 0 ≤ l := by rw [hl]; unfold lInit; linarith
  have hbr : ∀ X V, |√(mu (B'.Vring 0 X V)) + (B'.Cs 0 X ^ 3)⁻¹ *
      (δ ^ (2 / 3 : ℝ) * bracket X ^ (-l) * Gpos (B'.Vring 0 X V) +
        ∑ i, Background.fmCoef (W2 X) i * refBasis i (B'.Vring 0 X V))| ≤ Kbr := by
    intro X V
    have hC := B'.Cs_pos 0 X
    have h1 : |√(mu (B'.Vring 0 X V))| ≤ cμ := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), hsμ]
      have := hgauss1 (B'.Vring 0 X V)
      have hcμ0 : 0 ≤ cμ := Real.sqrt_nonneg _
      nlinarith
    have hj : bracket X ^ (-l) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket X) (by linarith)
    have hj0 : 0 ≤ bracket X ^ (-l) := Real.rpow_nonneg (bracket_pos X).le _
    have h2 : |δ ^ (2 / 3 : ℝ) * bracket X ^ (-l) * Gpos (B'.Vring 0 X V)| ≤ KG := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hδ0.le _), abs_of_nonneg hj0]
      have := hKG (B'.Vring 0 X V)
      have h3 : δ ^ (2 / 3 : ℝ) * bracket X ^ (-l) ≤ 1 :=
        (mul_le_of_le_one_left hj0 hδ1).trans hj
      linarith [mul_le_mul h3 this (abs_nonneg _) zero_le_one]
    have h4 : |∑ i, Background.fmCoef (W2 X) i * refBasis i (B'.Vring 0 X V)| ≤
        ∑ i, Kc i * Kb i := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul (by simpa using hKc i X) (hKb i _) (abs_nonneg _) (hKc0 i)
    have h5 : (B'.Cs 0 X ^ 3)⁻¹ ≤ (c₀ ^ 3)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hc₀pos.le (hCs X).1 3)
    have h6 : 0 ≤ (B'.Cs 0 X ^ 3)⁻¹ := by positivity
    calc _ ≤ |√(mu (B'.Vring 0 X V))| + |(B'.Cs 0 X ^ 3)⁻¹ *
          (δ ^ (2 / 3 : ℝ) * bracket X ^ (-l) * Gpos (B'.Vring 0 X V) +
            ∑ i, Background.fmCoef (W2 X) i * refBasis i (B'.Vring 0 X V))| := abs_add_le _ _
      _ ≤ cμ + (c₀ ^ 3)⁻¹ * (KG + ∑ i, Kc i * Kb i) := by
        gcongr
        rw [abs_mul, abs_of_nonneg h6]
        exact mul_le_mul h5 ((abs_add_le _ _).trans (add_le_add h2 h4)) (abs_nonneg _)
          (by positivity)
  have hKbr0 : 0 ≤ Kbr := (abs_nonneg _).trans (hbr 0 0)
  refine ⟨cμ * Kbr * Real.exp (5 / 12 * (C₀⁻¹) ^ 2 * KU' ^ 2), 5 / 24 * (C₀⁻¹) ^ 2,
    by positivity, fun X V ↦ ?_⟩
  have hC := B'.Cs_pos 0 X
  have hV1 : (C₀⁻¹) ^ 2 * (‖V‖ ^ 2 / 2 - KU' ^ 2) ≤ ‖B'.Vring 0 X V‖ ^ 2 := by
    have hn : ‖B'.Vring 0 X V‖ = (B'.Cs 0 X)⁻¹ * ‖V - B'.Ubar X‖ := by
      rw [Background.Vring, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC)]
    have hi : C₀⁻¹ ≤ (B'.Cs 0 X)⁻¹ := inv_anti₀ hC (hCs X).2
    have h1 : ‖V‖ ≤ ‖V - B'.Ubar X‖ + ‖B'.Ubar X‖ := by
      have := norm_add_le (V - B'.Ubar X) (B'.Ubar X); simpa using this
    have h2 := hU X
    have h3 : ‖V‖ ^ 2 / 2 - KU' ^ 2 ≤ ‖V - B'.Ubar X‖ ^ 2 := by
      have hs1 := pow_le_pow_left₀ (norm_nonneg V) h1 2
      have hs2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      linarith [sq_nonneg (‖V - B'.Ubar X‖ - ‖B'.Ubar X‖)]
    rw [hn, mul_pow]
    have h4 : (C₀⁻¹) ^ 2 ≤ ((B'.Cs 0 X)⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) hi 2
    rcases le_total 0 (‖V‖ ^ 2 / 2 - KU' ^ 2) with h5 | h5
    · calc (C₀⁻¹) ^ 2 * (‖V‖ ^ 2 / 2 - KU' ^ 2) ≤ ((B'.Cs 0 X)⁻¹) ^ 2 * ‖V - B'.Ubar X‖ ^ 2 :=
          mul_le_mul h4 h3 h5 (by positivity)
        _ = _ := rfl
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h5).trans (by positivity)
  have hgV : gauss (5 / 12) (B'.Vring 0 X V) ≤
      Real.exp (5 / 12 * (C₀⁻¹) ^ 2 * KU' ^ 2) * Real.exp (-(5 / 24 * (C₀⁻¹) ^ 2) * ‖V‖ ^ 2) := by
    rw [← Real.exp_add, gauss]
    exact Real.exp_le_exp.mpr (by linarith [hV1])
  calc fin X V ≤ |fin X V| := le_abs_self _
    _ = √(mu (B'.Vring 0 X V)) * |√(mu (B'.Vring 0 X V)) + (B'.Cs 0 X ^ 3)⁻¹ *
        (δ ^ (2 / 3 : ℝ) * bracket X ^ (-l) * Gpos (B'.Vring 0 X V) +
          ∑ i, Background.fmCoef (W2 X) i * refBasis i (B'.Vring 0 X V))| := by
        rw [hrep, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ (cμ * gauss (5 / 12) (B'.Vring 0 X V)) * Kbr :=
        mul_le_mul (le_of_eq (hsμ _)) (hbr X V) (abs_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (hgauss0 _))
    _ ≤ cμ * (Real.exp (5 / 12 * (C₀⁻¹) ^ 2 * KU' ^ 2) *
          Real.exp (-(5 / 24 * (C₀⁻¹) ^ 2) * ‖V‖ ^ 2)) * Kbr := by
        gcongr
    _ = _ := by ring

/-- **Step 1 of the proof of Theorem 1.1** ((9.20)–(9.25)): properties of the initial datum
`f_in = f(0)`. The energy density converges to a positive constant at infinity (not to `0`, see the
module docstring). -/
theorem initial_data_properties (hadm : Admissible γ B.r) (hsupp : MacroInitialSupport H)
    (hk : kL ≤ Par.k) (C : ℝ) :
    ∃ δp : ℝ, 0 < δp ∧ ∀ δ, δ < δp → ∀ hR W1 Fm, IsConstructed H δ hR C W1 Fm →
      let fin : Vel 3 → Vel 3 → ℝ := solf H (B.atScale (landau γ hγ hc ht) δ hR) W1 Fm 0
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : Vel 3 × Vel 3 ↦ fin p.1 p.2) ∧
      (∀ x v, 0 < fin x v) ∧
      (∃ c K : ℝ, 0 < K ∧ ∀ x v, fin x v ≤ c * Real.exp (-K * ‖v‖ ^ 2)) ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ x, c₁ ≤ massDensity fin x ∧ massDensity fin x ≤ c₂) ∧
      (∃ K : ℝ, ∀ x, ‖momentumDensity fin x‖ ≤ K ∧ energyDensity fin x ≤ K) ∧
      Tendsto (fun x ↦ momentumDensity fin x) (cocompact (Vel 3)) (𝓝 0) ∧
      (∃ e : ℝ, 0 < e ∧ Tendsto (fun x ↦ energyDensity fin x) (cocompact (Vel 3)) (𝓝 e)) := by
  obtain ⟨δp, hδp, hpos⟩ := constructed_pos H hadm hsupp hk C
  refine ⟨δp, hδp, fun δ hδ hR W1 Fm hcon ↦ ?_⟩
  intro fin
  set B' := B.atScale (landau γ hγ hc ht) δ hR with hB'
  set l := lInit B.r with hl
  set W2 := H.A2 W1 0 with hW2def
  obtain ⟨R, hRsupp⟩ := hsupp
  have hW1fam : IsMacroFamily (etaBar B.r) W1 := hcon.system.1
  have hW2zero : ∀ X : Vel 3, R ≤ ‖X‖ → W2 X = 0 := hRsupp W1 hW1fam
  have hW2c : ContDiff ℝ ∞ W2 := (((H.A2_solves W1 hW1fam).1).2.1 0).1.1
  have hδ0 := hcon.delta_pos
  -- the initial datum
  have hfin : ∀ x v, fin x v = B'.M 0 x v +
      √(B'.M1 0 x v) * (δ ^ (2 / 3 : ℝ) * FmPos B' l x v + B'.FM 0 W2 x v) := by
    intro x v
    simp only [fin, solf, ssLift, solF, hcon.W1_zero, hcon.Fm_zero, zero_add, sub_zero,
      Real.one_rpow, one_mul, Real.log_one, neg_zero, one_smul, Pi.smul_apply, smul_eq_mul, hB',
      hW2def, hl]
  -- the micro part
  set g : PhaseFn := fun X V ↦ δ ^ (2 / 3 : ℝ) * FmPos B' l X V with hg
  have hgS : ∀ X, IsSchwartzFn (g X) := fun X ↦
    isSchwartzFn_const_mul (isSchwartzFn_FmPos B' l X) _
  have hgm : ∀ X j, pairV (g X) (B'.basis j 0 X) = 0 := fun X j ↦ by
    have h : pairV (FmPos B' l X) (B'.basis j 0 X) = 0 := pairV_projMicro_basis B' 0 _ X j
    unfold pairV at h ⊢
    simp only [hg, mul_assoc]
    rw [integral_const_mul, h, mul_zero]
  have hmom : ∀ X, massDensity fin X = B'.Cs 0 X ^ 3 + (W2 X).2.1 + (W2 X).2.2 ∧
      momentumDensity fin X = (B'.Cs 0 X ^ 3 + (W2 X).2.1 + (W2 X).2.2) • B'.Ubar X +
        B'.Cs 0 X • (W2 X).1 ∧
      energyDensity fin X = (B'.Cs 0 X ^ 3 + (W2 X).2.1 + (W2 X).2.2) * ‖B'.Ubar X‖ ^ 2 +
        2 * B'.Cs 0 X * ⟪B'.Ubar X, (W2 X).1⟫ +
          3 * B'.Cs 0 X ^ 2 * ((W2 X).2.1 + 3 / 5 * B'.Cs 0 X ^ 3) := by
    intro X
    have h := moments_solF B' 0 X g (hgS X) (hgm X) W2
    simp only [massDensity, momentumDensity, energyDensity, hfin]
    exact h
  -- bounds on the background at `s = 0`
  obtain ⟨cC, CC, hcC, hCcomp⟩ := B.Cs_comparable
  have hr := B.P.one_lt_r
  set Rs0 := B'.Rs 0 with hRs0
  have hRs0pos : 0 < Rs0 := B'.Rs_pos 0
  set c₀ := cC * Rs0 ^ (-B.r + 1) with hc₀
  set C₀ := CC * (1 + Rs0 ^ (-B.r + 1)) with hC₀
  have hc₀pos : 0 < c₀ := mul_pos hcC (Real.rpow_pos_of_pos hRs0pos _)
  have hCs : ∀ X, c₀ ≤ B'.Cs 0 X ∧ B'.Cs 0 X ≤ C₀ := fun X ↦ by
    have h := hCcomp (δ ^ (-ellR (landau γ hγ hc ht).γ B.r)) hR 0 le_rfl X
    have hj : bracket X ^ (-B.r + 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket X) (by linarith)
    have hj0 : 0 ≤ bracket X ^ (-B.r + 1) := Real.rpow_nonneg (bracket_pos X).le _
    have hRp : 0 ≤ Rs0 ^ (-B.r + 1) := Real.rpow_nonneg hRs0pos.le _
    have hC2 : 0 ≤ CC := by
      by_contra hneg
      have := h.2
      have : (B.withR0 (δ ^ (-ellR (landau γ hγ hc ht).γ B.r)) hR).Cs 0 X ≤ 0 :=
        this.trans (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hneg).le (add_nonneg hj0 hRp))
      linarith [(B.withR0 (δ ^ (-ellR (landau γ hγ hc ht).γ B.r)) hR).Cs_pos 0 X]
    constructor
    · calc c₀ ≤ cC * (bracket X ^ (-B.r + 1) + Rs0 ^ (-B.r + 1)) := by
            rw [hc₀]; exact mul_le_mul_of_nonneg_left (by linarith) hcC.le
        _ ≤ B'.Cs 0 X := h.1
    · calc B'.Cs 0 X ≤ CC * (bracket X ^ (-B.r + 1) + Rs0 ^ (-B.r + 1)) := h.2
        _ ≤ C₀ := by rw [hC₀]; exact mul_le_mul_of_nonneg_left (by linarith) hC2
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le hc₀pos ((hCs 0).1.trans (hCs 0).2)
  obtain ⟨KU, hKU⟩ := B.P.vel_decay 0
  set KU' := max KU 0 with hKU'
  have hU : ∀ X, ‖B'.Ubar X‖ ≤ KU' := fun X ↦ by
    have h := hKU X
    rw [norm_iteratedFDeriv_zero] at h
    have hj : bracket X ^ (-B.P.r + 1 - ((0 : ℕ) : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket X) (by push_cast; linarith)
    have hj0 : 0 ≤ bracket X ^ (-B.P.r + 1 - ((0 : ℕ) : ℝ)) := Real.rpow_nonneg (bracket_pos X).le _
    calc ‖B'.Ubar X‖ = ‖velField B.P.U X‖ := rfl
      _ ≤ KU * bracket X ^ (-B.P.r + 1 - ((0 : ℕ) : ℝ)) := h
      _ ≤ KU' * 1 := mul_le_mul (le_max_left _ _) hj hj0 (le_max_right _ _)
      _ = KU' := mul_one _
  have hKU0 : 0 ≤ KU' := le_max_right _ _
  obtain ⟨KW, hKW0, hKW⟩ := bounded_of_vanish hW2c.continuous hW2zero
  have hP : ∀ X, |(W2 X).2.1| ≤ KW := fun X ↦
    ((norm_fst_le (W2 X).2).trans (norm_snd_le (W2 X))).trans (hKW X)
  have hBc : ∀ X, |(W2 X).2.2| ≤ KW := fun X ↦
    ((norm_snd_le (W2 X).2).trans (norm_snd_le (W2 X))).trans (hKW X)
  have hUW : ∀ X, ‖(W2 X).1‖ ≤ KW := fun X ↦ (norm_fst_le (W2 X)).trans (hKW X)
  -- integrability and positivity of the mass
  have hfinS : ∀ X, IsSchwartzFn (fin X) := fun X ↦ by
    have h := Background.FMAux.isSchwartzFn_add (B'.isSchwartzFn_M 0 X)
      (B'.isSchwartzFn_sqrtM1_mul 0 X
        (Background.FMAux.isSchwartzFn_add (hgS X) (Implosion.Background.isSchwartzFn_FM_rm B' 0 W2
            X)))
    convert h using 1
    funext V; rw [hfin]
  have hfinpos : ∀ x v, 0 < fin x v := fun x v ↦ by
    have h := hpos δ hδ hR W1 Fm hcon 0 le_rfl x v
    have e : fin x v = solF H B' W1 Fm 0 x v := by
      simp only [fin, solf, ssLift, sub_zero, Real.one_rpow, one_mul, Real.log_one, neg_zero,
        one_smul, hB']
    rw [e]; exact h
  have hmasspos : ∀ X, 0 < B'.Cs 0 X ^ 3 + (W2 X).2.1 + (W2 X).2.2 := fun X ↦ by
    rw [← (hmom X).1]
    obtain ⟨φ, hφ⟩ := hfinS X
    have hint : Integrable (fin X) := by rw [← hφ]; exact φ.integrable
    unfold massDensity
    rw [integral_pos_iff_support_of_nonneg (fun v ↦ (hfinpos X v).le) hint]
    have : Function.support (fin X) = univ :=
      eq_univ_of_forall fun v ↦ (hfinpos X v).ne'
    rw [this]; simp
  refine ⟨?_, hfinpos, ?_, ?_, ?_, ?_, ?_⟩
  · -- smoothness
    have h0 : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 ↦ ((0 : ℝ), p.1, p.2)) :=
      contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)
    have hM : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 ↦ B'.M 0 p.1 p.2) := by
      have := B'.contDiff_M.comp h0; simpa [Function.comp_def] using this
    have hS : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 ↦ √(B'.M1 0 p.1 p.2)) := by
      have := B'.contDiff_sqrtM1.comp h0; simpa [Function.comp_def] using this
    have h := hM.add (hS.mul (((contDiff_const (c := δ ^ (2 / 3 : ℝ))).mul
      (contDiff_FmPos B' l)).add (contDiff_FM B' 0 hW2c)))
    have e : (fun p : Vel 3 × Vel 3 ↦ fin p.1 p.2) = fun p ↦ B'.M 0 p.1 p.2 +
        √(B'.M1 0 p.1 p.2) * (δ ^ (2 / 3 : ℝ) * FmPos B' l p.1 p.2 + B'.FM 0 W2 p.1 p.2) := by
      funext p; rw [hfin]
    rw [e]; exact h
  · exact initial_data_properties_step2 H hR hcon hl hW2zero hW2c hδ0 hfin hr hc₀pos
      hCs hC₀pos hU
  · -- the density is bounded above and below
    have hmc : Continuous (fun X ↦ B'.Cs 0 X ^ 3 + (W2 X).2.1 + (W2 X).2.2) :=
      (((Background.SpAux.contDiff_Cs B' 0).continuous.pow 3).add
        (continuous_fst.comp (continuous_snd.comp hW2c.continuous))).add
        (continuous_snd.comp (continuous_snd.comp hW2c.continuous))
    exact (hydro_bounds (fun X ↦ (hmom X).1) hmasspos hmc hCs hc₀pos hW2zero hKW).1
  · exact (hydro_bounds2 (fun X ↦ (hmom X).2.1) (fun X ↦ (hmom X).2.2) hmasspos hCs hc₀pos
      hC₀pos hU hKU0 hKW0 hKW).1
  · exact hydro_mom_decay (fun X ↦ (hmom X).2.1) hCs hW2zero (Ubar_tendsto_zero B') hc₀pos
  · have hrr : B'.r = B.r := rfl
    refine hydro_energy_limit (fun X ↦ (hmom X).2.2) hW2zero (Ubar_tendsto_zero B')
      (Rinf := 2 * Rs0) (Real.rpow_pos_of_pos hRs0pos (-B.r + 1)) fun X hX ↦ ?_
    rw [Cs_far B' 0 X hX, ← hRs0, hrr]

end Construction

end KineticTheory.Landau.Implosion
