import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop96.DiffEnergy
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop96.DiffLyapunov
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.Prop95

/-!
# Proposition 9.6: the contraction (BCGJVY §9.6)

Part of `KineticTheory/Implosion/Bootstrap.lean`. The proof of `fixedPoint_contraction`
(`FixedPoint.lean`), as `prop96_bs`, from

* Proposition 9.5 (`fixedPoint_invariant`) for both solutions: the bounds (9.70);
* the difference system (9.73) (`diffSystem_df`) and its differential inequalities (9.80),
  (9.81) (`diff_low_deriv_df`, `diff_mix_deriv_df`), combined into the inequality
  `E_mix' ≤ K G (E_mix + M²)` for `E_mix = ε_s⁻¹E_{k+1,Δ} + ε_s^{−4/3}‖W₁_Δ‖²_{X^{2k}_{η_}}`
  (`emix_deriv_df`, (9.82));
* the Lyapunov function `Ψ = −(E_{k+1,η̄}^a + E_{k+1,η̄}^b)/c + Φ` with `Ψ' ≥ G` by the
  `η̄`-energy inequalities (9.66)–(9.68) of both solutions (`boot_bar_deriv_bs`), replacing
  BCGJVY's Grönwall step with the time-integrated `g/ε_s` (which uses (9.70d), an integral that
  the Lean statement of Proposition 9.5 does not make integrable);
  `le_div_four_of_hasDerivAt_le_df`.
-/

open MeasureTheory Real Set Finset Filter
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion


variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}

namespace MacroStability

/-- **The bounds (9.70) at one time**, from the conclusions of Proposition 9.5 at `s`:
`‖W₁ + W₂‖_{X^{2k+2}_{η̄}}`, `‖F̃_m‖_{Y^{2k+2}_{η̄}} ≤ δ^ℓ` (from `E_{k+1,η̄} < δ^{2ℓ}`),
`‖W₁ + W₂‖_{X^{2k+2}_{η_}} ≤ K(1 + |C|)ε^{1/2−ℓ}`,
`‖W₁ + W₂‖_{X^{2k}_{η_}} ≤ K(1 + |C|)ε^{2/3−ℓ}`. -/
theorem sol_bounds_df (H : MacroStability B Q Wt P) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ δ, 0 < δ → δ ≤ 1 → ∀ (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)),
      let B' := B.atScale Q δ hR
      ∀ (C : ℝ) (W1hat W1 : ℝ → MacroField) (Fm : ℝ → PhaseFn) (s : ℝ), 0 ≤ s →
      IsMacroRegular (etaBar B.r) (W1 s) → IsMacroRegular (etaBar B.r) (H.A2 W1hat s) →
      H.X (2 * P.k + 6) P.etaLow (H.A2 W1hat s) ≤ C * (B'.eps Q δ s) ^ (2 / 3 - ell) →
      H.X (2 * P.k) P.etaLow (W1 s) ≤ C * δ ^ ell * (B'.eps Q δ s) ^ (2 / 3 : ℝ) →
      H.energyLow B' s (W1 s) (Fm s) < (B'.eps Q δ s) ^ (1 - 2 * ell) →
      H.energyBar B' s (W1 s + H.A2 W1hat s) (Fm s) < δ ^ (2 * ell) →
      H.X (2 * P.k + 2) (etaBar B.r) (W1 s + H.A2 W1hat s) ≤ δ ^ ell ∧
      B'.YkNorm Wt s P.ν (2 * P.k + 2) (etaBar B.r) (Fm s) ≤ δ ^ ell ∧
      H.X (2 * P.k + 2) P.etaLow (W1 s + H.A2 W1hat s) ≤
        Kc * (1 + |C|) * (B'.eps Q δ s) ^ (1 / 2 - ell) ∧
      H.X (2 * P.k) P.etaLow (W1 s + H.A2 W1hat s) ≤
        Kc * (1 + |C|) * (B'.eps Q δ s) ^ (2 / 3 - ell) := by
  set η := P.etaLow
  have hηl := etaLow_le_etaBar_bs P
  obtain ⟨Cn2, hCn20, hCn2⟩ := XnNorm_even_le_bs Wt (P.k + 1) 2 η (H.ϖ_pos (2 * P.k + 2) η).le
    (H.ϖ_pos (2 * P.k + 6) η)
  obtain ⟨Cz, hCz0, hCz⟩ := XnNorm_even_le_bs Wt P.k 3 η (H.ϖ_pos (2 * P.k) η).le
    (H.ϖ_pos (2 * P.k + 6) η)
  refine ⟨1 + Cn2 + Cz, by positivity, ?_⟩
  intro δ hδ hδ1 hR B' C W1hat W1 Fm s hs hW1 hW2 h1 h2 h3 h4
  obtain ⟨hε0, hεδ, -, -⟩ := scale_facts_bs P hδ hδ1 hR hs
  set ε := B'.eps Q δ s with hεdef
  have hε1 : ε ≤ 1 := hεδ.trans hδ1
  have hk1 : (1 : ℝ) ≤ kappa := by unfold kappa; norm_num
  have hk0 : (0 : ℝ) ≤ kappa := by unfold kappa; norm_num
  have hdl : 0 ≤ δ ^ ell := Real.rpow_nonneg hδ.le _
  have hd2 : δ ^ (2 * ell) = (δ ^ ell) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; ring_nf
  have hW1l := isMacroRegular_mono_bs hηl hW1
  have hW2l := isMacroRegular_mono_bs hηl hW2
  -- the `η̄` bounds
  have hEb : kappa * H.X (2 * P.k + 2) (etaBar B.r) (W1 s + H.A2 W1hat s) ^ 2 +
      B'.YkNorm Wt s P.ν (2 * P.k + 2) (etaBar B.r) (Fm s) ^ 2 < δ ^ (2 * ell) := h4
  have hXb0 : 0 ≤ H.X (2 * P.k + 2) (etaBar B.r) (W1 s + H.A2 W1hat s) := Real.sqrt_nonneg _
  have hYb0 : 0 ≤ B'.YkNorm Wt s P.ν (2 * P.k + 2) (etaBar B.r) (Fm s) :=
    B'.YkNorm_nonneg_ml Wt _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (pow_le_pow_iff_left₀ hXb0 hdl two_ne_zero).1 ?_
    rw [← hd2]
    have := mul_le_mul_of_nonneg_right hk1
      (sq_nonneg (H.X (2 * P.k + 2) (etaBar B.r) (W1 s + H.A2 W1hat s)))
    nlinarith [sq_nonneg (B'.YkNorm Wt s P.ν (2 * P.k + 2) (etaBar B.r) (Fm s))]
  · refine (pow_le_pow_iff_left₀ hYb0 hdl two_ne_zero).1 ?_
    rw [← hd2]
    have := mul_nonneg hk0 (sq_nonneg (H.X (2 * P.k + 2) (etaBar B.r) (W1 s + H.A2 W1hat s)))
    linarith
  · -- `‖W₁‖_{X^{2k+2}_{η_}} ≤ ε^{1/2−ℓ}` from `E_{k+1,η_} < ε^{1−2ℓ}`
    have hX1 : H.X (2 * P.k + 2) η (W1 s) ≤ ε ^ (1 / 2 - ell) := by
      have hZ0 : 0 ≤ XnInner Wt (2 * P.k) η (H.ϖ (2 * P.k) η) (W1 s) (W1 s) :=
        XnInner_self_nonneg_bs Wt _ _ (H.ϖ_pos _ _).le _
      have hZd : H.ZNormSq (W1 s) = H.X (2 * P.k + 2) η (W1 s) ^ 2 +
          H.ϖZ * XnInner Wt (2 * P.k) η (H.ϖ (2 * P.k) η) (W1 s) (W1 s) := by
        rw [H.X_sq_bs (2 * P.k + 2) η (W1 s)]; rfl
      have hEl : kappa * H.ZNormSq (W1 s) +
          B'.YkNorm Wt s P.ν (2 * P.k + 2) η (Fm s) ^ 2 < ε ^ (1 - 2 * ell) := h3
      have hZ : H.X (2 * P.k + 2) η (W1 s) ^ 2 ≤ ε ^ (1 - 2 * ell) := by
        rw [hZd, mul_add] at hEl
        have := mul_le_mul_of_nonneg_right hk1 (sq_nonneg (H.X (2 * P.k + 2) η (W1 s)))
        have := mul_nonneg hk0 (mul_nonneg H.ϖZ_pos.le hZ0)
        nlinarith [sq_nonneg (B'.YkNorm Wt s P.ν (2 * P.k + 2) η (Fm s))]
      have e : ε ^ (1 - 2 * ell) = (ε ^ (1 / 2 - ell)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; ring_nf
      rw [e] at hZ
      exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (Real.rpow_nonneg hε0.le _)
        two_ne_zero).1 hZ
    have hX2 : H.X (2 * P.k + 2) η (H.A2 W1hat s) ≤ Cn2 * (|C| * ε ^ (1 / 2 - ell)) := by
      have h := hCn2 _ hW2l
      rw [show 2 * (P.k + 1) = 2 * P.k + 2 by ring,
        show 2 * (P.k + 1 + 2) = 2 * P.k + 6 by ring] at h
      refine h.trans (mul_le_mul_of_nonneg_left (h1.trans ?_) hCn20)
      exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_ge hε0 hε1
        (by norm_num [ell])) (Real.rpow_nonneg hε0.le _) (abs_nonneg _)
    have hadd := XnNorm_add_le_bs Wt (P.k + 1) η (H.ϖ_pos (2 * (P.k + 1)) η).le hW1l hW2l
    rw [show 2 * (P.k + 1) = 2 * P.k + 2 by ring] at hadd
    have hp := Real.rpow_nonneg hε0.le (1 / 2 - ell)
    calc H.X (2 * P.k + 2) η (W1 s + H.A2 W1hat s)
        ≤ ε ^ (1 / 2 - ell) + Cn2 * (|C| * ε ^ (1 / 2 - ell)) := hadd.trans (add_le_add hX1 hX2)
      _ ≤ (1 + Cn2 + Cz) * (1 + |C|) * ε ^ (1 / 2 - ell) := by
          have := abs_nonneg C
          have : 0 ≤ Cz * (1 + |C|) * ε ^ (1 / 2 - ell) := by positivity
          have : 0 ≤ Cn2 * ε ^ (1 / 2 - ell) := by positivity
          nlinarith
  · have hpow : ε ^ (2 / 3 : ℝ) ≤ ε ^ (2 / 3 - ell) :=
      Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num [ell])
    have hdl1 : δ ^ ell ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by norm_num [ell])
    have hX1 : H.X (2 * P.k) η (W1 s) ≤ |C| * ε ^ (2 / 3 - ell) := by
      refine h2.trans ?_
      have h0 : 0 ≤ ε ^ (2 / 3 : ℝ) := Real.rpow_nonneg hε0.le _
      calc C * δ ^ ell * ε ^ (2 / 3 : ℝ) ≤ |C| * 1 * ε ^ (2 / 3 - ell) :=
            mul_le_mul (mul_le_mul (le_abs_self _) hdl1 hdl (abs_nonneg _)) hpow h0
              (by positivity)
        _ = _ := by ring
    have hX2 : H.X (2 * P.k) η (H.A2 W1hat s) ≤ Cz * (|C| * ε ^ (2 / 3 - ell)) := by
      have h := hCz _ hW2l
      rw [show 2 * (P.k + 3) = 2 * P.k + 6 by ring] at h
      exact h.trans (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right
        (le_abs_self _) (Real.rpow_nonneg hε0.le _))) hCz0)
    have hadd := XnNorm_add_le_bs Wt P.k η (H.ϖ_pos (2 * P.k) η).le hW1l hW2l
    have hp := Real.rpow_nonneg hε0.le (2 / 3 - ell)
    calc H.X (2 * P.k) η (W1 s + H.A2 W1hat s)
        ≤ |C| * ε ^ (2 / 3 - ell) + Cz * (|C| * ε ^ (2 / 3 - ell)) :=
          hadd.trans (add_le_add hX1 hX2)
      _ ≤ (1 + Cn2 + Cz) * (1 + |C|) * ε ^ (2 / 3 - ell) := by
          have := abs_nonneg C
          have : 0 ≤ (1 + Cn2) * ε ^ (2 / 3 - ell) := by positivity
          have : 0 ≤ Cn2 * |C| * ε ^ (2 / 3 - ell) := by positivity
          have : 0 ≤ (1 + Cz) * ε ^ (2 / 3 - ell) := by positivity
          nlinarith

/-- `d/dτ ε_τ^p = −pω ε_τ^p` (`ε_τ = δe^{−ωτ}`). -/
theorem hasDerivAt_eps_rpow_df (B' : Background) (Q : CollisionOperator) {δ : ℝ} (hδ : 0 < δ)
    (p τ : ℝ) :
    HasDerivAt (fun σ => (B'.eps Q δ σ) ^ p)
      (-(p * omega Q.γ B'.r) * (B'.eps Q δ τ) ^ p) τ := by
  have e : (fun σ => (B'.eps Q δ σ) ^ p) =
      fun σ => δ ^ p * Real.exp (-(p * omega Q.γ B'.r * σ)) :=
    funext fun σ => eps_rpow_eq_df B' Q hδ p σ
  rw [e, eps_rpow_eq_df B' Q hδ p τ]
  have h := (((hasDerivAt_id' τ).const_mul (p * omega Q.γ B'.r)).neg.exp).const_mul (δ ^ p)
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

/-- `ε_τ^p` is continuous in `τ`. -/
theorem continuous_eps_rpow_df (B' : Background) (Q : CollisionOperator) {δ : ℝ} (hδ : 0 < δ)
    (p : ℝ) : Continuous fun σ => (B'.eps Q δ σ) ^ p :=
  continuous_iff_continuousAt.2 fun τ => (hasDerivAt_eps_rpow_df B' Q hδ p τ).continuousAt

/-- **BCGJVY Proposition 9.6** (the statement of `fixedPoint_contraction`, `FixedPoint.lean`). -/
theorem prop96_bs (hQ : TransportAdmissible Q B.r)
    (E : B.CollisionYEstimates Q Wt) (H : MacroStability B Q Wt P) (hEta : E.etaLow = P.etaLow)
    (hν : P.NuAdmissible Wt E.Cγ) (hk22 : 22 ≤ 2 * P.k + 2) (hgain : Q.gain ≤ 6) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ < δ₀ → ∀ (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)),
      let B' := B.atScale Q δ hR
      ∀ Wa Wb, IsMacroFamily (etaBar B.r) Wa → IsMacroFamily (etaBar B.r) Wb →
      (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (Wa s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (Wb s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      ∀ W1a Fma W1b Fmb, H.IsSystem B' δ Wa W1a Fma → H.IsSystem B' δ Wb W1b Fmb →
      W1a 0 = W1b 0 → Fma 0 = Fmb 0 → H.InitialSmall B' δ (W1a 0) (Fma 0) →
      ∀ M : ℝ, (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (Wa s - Wb s) ≤
        M * (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      ∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1a s - W1b s) ≤
        M / 2 * (B'.eps Q δ s) ^ (2 / 3 : ℝ) := by
  have hω : 0 < omega Q.γ B.r := P.omega_pos
  have hlamω : omega Q.γ B.r < P.lam1 := P.lam1_gt
  have hr1 : 1 < B.r := B.P.one_lt_r
  have hηl := etaLow_le_etaBar_bs P
  obtain ⟨δI, CI, hδI, hinv⟩ := prop95_on_bs hQ E H hEta hν hk22 hgain
  obtain ⟨δB, cB, CB, hδB, hcB, hCB, hbar⟩ := boot_bar_deriv_bs hQ E H hEta hν hk22 hgain
  obtain ⟨Kc, hKc0, hsol⟩ := H.sol_bounds_df
  obtain ⟨Kb, hKb⟩ : ∃ K, K = 2 * (Kc * (1 + |CI|)) := ⟨_, rfl⟩
  have hKb0 : 0 ≤ Kb := by rw [hKb]; positivity
  obtain ⟨δL, cL, KL, hδL, hcL, hKL, hlow⟩ := H.diff_low_deriv_df hQ E hEta hν hk22 hgain Kb hKb0
  obtain ⟨δX, C2, hδX, hC2, hmix⟩ := H.diff_mix_deriv_df hQ
  obtain ⟨Cm0, hCm0, hA2d⟩ := H.A2_diff_bound_df
  obtain ⟨Kt, hKt⟩ : ∃ K, K = KL + (2 * KL + C2) * Cm0 ^ 2 := ⟨_, rfl⟩
  have hKt0 : 0 ≤ Kt := by rw [hKt]; positivity
  obtain ⟨gap, hgapd⟩ : ∃ g, g = 2 * P.lam1 - 4 / 3 * omega Q.γ B.r := ⟨_, rfl⟩
  have hgap : 0 < gap := by rw [hgapd]; linarith
  -- the smallness of `δ`
  obtain ⟨d1, hd1, hd1'⟩ := exists_small_rpow_bs (A := |CI|) (p := ell) (abs_nonneg _)
    (by norm_num [ell])
  obtain ⟨d2, hd2, hd2'⟩ := exists_small_rpow_bs (A := (C2 ^ 2 / (4 * cL) + C2 + KL) / gap)
    (p := 1 / 3 - 2 * ell) (by positivity) (by norm_num [ell])
  obtain ⟨ca, hca⟩ : ∃ c, c = 2 / cB + 2 * CB / cB * (B.r / (B.r - 1)) := ⟨_, rfl⟩
  obtain ⟨cb, hcb⟩ : ∃ c, c = 2 * CB / cB / (1 / 2 * omega Q.γ B.r) := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ c, c = 1 / ((1 / 3 - 4 * ell) * omega Q.γ B.r) := ⟨_, rfl⟩
  have hr0 : 0 < B.r - 1 := by linarith
  have hca0 : 0 ≤ ca := by rw [hca]; have := hr0; positivity
  have hcb0 : 0 ≤ cb := by rw [hcb]; positivity
  have hcc0 : 0 ≤ cc := by
    rw [hcc]; have : (0 : ℝ) < 1 / 3 - 4 * ell := by norm_num [ell]
    positivity
  obtain ⟨da, hda, hda'⟩ := exists_small_rpow_bs (A := 5 * (Kt * ca)) (p := 2 * ell)
    (by positivity) (by norm_num [ell])
  obtain ⟨db, hdb, hdb'⟩ := exists_small_rpow_bs (A := 5 * (Kt * cb)) (p := 1 / 2)
    (by positivity) (by norm_num)
  obtain ⟨dc, hdc, hdc'⟩ := exists_small_rpow_bs (A := 5 * (Kt * cc)) (p := 1 / 3 - 4 * ell)
    (by positivity) (by norm_num [ell])
  refine ⟨min δI (min δB (min δL (min δX (min d1 (min d2 (min da (min db (min dc 1)))))))),
    by simp only [lt_min_iff]; exact ⟨hδI, hδB, hδL, hδX, hd1, hd2, hda, hdb, hdc, one_pos⟩, ?_⟩
  intro δ hδ hδ0 hR B' Wa Wb hWa hWb hba hbb W1a Fma W1b Fmb hsa hsb hW0 hF0 hinit M hM s hs
  simp only [lt_min_iff] at hδ0
  obtain ⟨hδI', hδB', hδL', hδX', hδ1', hδ2', hδa', hδb', hδc', hδ1⟩ := hδ0
  have hδle : δ ≤ 1 := hδ1.le
  have hB : B.Sibling B' := ⟨rfl, rfl⟩
  have hrr : B'.r = B.r := rfl
  set η := P.etaLow with hηdef
  set k' := 2 * P.k + 2 with hk'
  have hinitb : H.InitialSmall B' δ (W1b 0) (Fmb 0) := by rw [← hW0, ← hF0]; exact hinit
  have Ia := fun τ (hτ : 0 ≤ τ) => hinv δ hδ hδI' hR Wa hWa hba (τ + 1) W1a Fma
    (hsa.isSystemOn H (τ + 1)) hinit τ ⟨hτ, by linarith⟩
  have Ib := fun τ (hτ : 0 ≤ τ) => hinv δ hδ hδI' hR Wb hWb hbb (τ + 1) W1b Fmb
    (hsb.isSystemOn H (τ + 1)) hinitb τ ⟨hτ, by linarith⟩
  have hD := H.diffSystem_df hB hWa hWb ⟨_, H.decay_of_ball_df hδ hR hba⟩
    ⟨_, H.decay_of_ball_df hδ hR hbb⟩ hsa hsb
  have hAa := H.A2_solves Wa hWa
  have hAb := H.A2_solves Wb hWb
  have hFa : IsRegularFamily (etaBar B.r) Fma := hsa.2.1
  have hFb : IsRegularFamily (etaBar B.r) Fmb := hsb.2.1
  have hεpos : ∀ τ, 0 < B'.eps Q δ τ := fun τ => mul_pos hδ (Real.exp_pos _)
  -- `M ≥ 0`
  have hM0 : 0 ≤ M := by
    have h0 := (Real.sqrt_nonneg _).trans (hM 0 le_rfl)
    exact nonneg_of_mul_nonneg_left h0 (Real.rpow_pos_of_pos (hεpos 0) _)
  -- the bounds of the two solutions at `τ ≥ 0`
  have hsolα : ∀ (Wh W1 : ℝ → MacroField) (Fm : ℝ → PhaseFn), IsMacroFamily (etaBar B.r) Wh →
      H.IsSystem B' δ Wh W1 Fm →
      (∀ τ, 0 ≤ τ →
        H.X (2 * P.k + 6) P.etaLow (H.A2 Wh τ) ≤ CI * (B'.eps Q δ τ) ^ (2 / 3 - ell) ∧
        H.X (2 * P.k) P.etaLow (W1 τ) ≤ CI * δ ^ ell * (B'.eps Q δ τ) ^ (2 / 3 : ℝ) ∧
        H.energyLow B' τ (W1 τ) (Fm τ) < (B'.eps Q δ τ) ^ (1 - 2 * ell) ∧
        H.energyBar B' τ (W1 τ + H.A2 Wh τ) (Fm τ) < δ ^ (2 * ell) ∧
        ∫ σ in (0 : ℝ)..τ, (B'.eps Q δ σ)⁻¹ *
          B'.YkLamNorm Q Wt σ P.ν (2 * P.k + 2) (etaBar B.r) (Fm σ) ^ 2 ≤ CI * δ ^ (2 * ell)) →
      ∀ τ, 0 ≤ τ →
        H.X k' (etaBar B.r) (W1 τ + H.A2 Wh τ) ≤ δ ^ ell ∧
        B'.YkNorm Wt τ P.ν k' (etaBar B.r) (Fm τ) ≤ δ ^ ell ∧
        H.X k' η (W1 τ + H.A2 Wh τ) ≤ Kc * (1 + |CI|) * (B'.eps Q δ τ) ^ (1 / 2 - ell) ∧
        H.X (2 * P.k) η (W1 τ + H.A2 Wh τ) ≤ Kc * (1 + |CI|) * (B'.eps Q δ τ) ^ (2 / 3 - ell) ∧
        H.BootAt B' δ Wh W1 Fm τ := by
    intro Wh W1 Fm hWh hsys I τ hτ
    obtain ⟨h1, h2, h3, h4, -⟩ := I τ hτ
    obtain ⟨x1, x2, x3, x4⟩ := hsol δ hδ hδle hR CI Wh W1 Fm τ hτ (hsys.1.2.1 τ).1
      ((H.A2_solves Wh hWh).1.2.1 τ).1 h1 h2 h3 h4
    refine ⟨x1, x2, x3, x4, h3.le, ?_, h4.le⟩
    have hε0 := hεpos τ
    have hx0 : 0 ≤ H.X (2 * P.k) η (W1 τ) := Real.sqrt_nonneg _
    have hp : 0 ≤ (B'.eps Q δ τ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hε0.le _
    have hb : H.X (2 * P.k) η (W1 τ) ≤ (B'.eps Q δ τ) ^ (2 / 3 : ℝ) := by
      refine h2.trans ?_
      have hd := hd1' δ hδ hδ1'
      have : CI * δ ^ ell ≤ 1 := (mul_le_mul_of_nonneg_right (le_abs_self CI)
        (Real.rpow_nonneg hδ.le _)).trans (by linarith)
      calc CI * δ ^ ell * (B'.eps Q δ τ) ^ (2 / 3 : ℝ) ≤ 1 * (B'.eps Q δ τ) ^ (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right this hp
        _ = _ := one_mul _
    have e : (B'.eps Q δ τ) ^ (4 / 3 : ℝ) = ((B'.eps Q δ τ) ^ (2 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; norm_num
    rw [e]
    exact pow_le_pow_left₀ hx0 hb 2
  have Sa := hsolα Wa W1a Fma hWa hsa Ia
  have Sb := hsolα Wb W1b Fmb hWb hsb Ib
  -- the derivatives (chosen)
  have hlowτ : ∀ τ, 0 < τ → ∃ D, HasDerivAt (fun σ => H.energyLow B' σ (W1a σ - W1b σ)
      (fun Y U => Fma σ Y U - Fmb σ Y U)) D τ ∧
      D ≤ -(2 * P.lam1) * H.energyLow B' τ (W1a τ - W1b τ)
            (fun Y U => Fma τ Y U - Fmb τ Y U) -
          cL / B'.eps Q δ τ * B'.YkLamNorm Q Wt τ P.ν (2 * P.k + 2) P.etaLow
            (fun Y U => Fma τ Y U - Fmb τ Y U) ^ 2 +
          KL * ((B'.eps Q δ τ)⁻¹ *
              (B'.YkLamNorm Q Wt τ P.ν (2 * P.k + 2) (etaBar B.r) (Fma τ) ^ 2 +
                B'.YkLamNorm Q Wt τ P.ν (2 * P.k + 2) (etaBar B.r) (Fmb τ) ^ 2) +
            (B'.eps Q δ τ) ^ (1 / 3 - 4 * ell)) *
            (H.energyLow B' τ (W1a τ - W1b τ) (fun Y U => Fma τ Y U - Fmb τ Y U) +
              H.X (2 * P.k + 6) P.etaLow (H.A2 Wa τ - H.A2 Wb τ) ^ 2) +
          KL * (B'.eps Q δ τ) ^ (-(2 * ell)) *
            (H.X (2 * P.k) P.etaLow (W1a τ - W1b τ) ^ 2 +
              H.X (2 * P.k + 6) P.etaLow (H.A2 Wa τ - H.A2 Wb τ) ^ 2) := by
    intro τ hτ
    obtain ⟨a1, a2, a3, a4, -⟩ := Sa τ hτ.le
    obtain ⟨b1, b2, b3, b4, -⟩ := Sb τ hτ.le
    refine hlow δ hδ hδL' hR Wa Wb W1a W1b Fma Fmb hD τ hτ (hFa.isPhaseRegular τ)
      (hFb.isPhaseRegular τ)
      (Background.isMacroRegular_add_bs (hsa.1.2.1 τ).1 (hAa.1.2.1 τ).1)
      (Background.isMacroRegular_add_bs (hsb.1.2.1 τ).1 (hAb.1.2.1 τ).1) ?_ ?_ ?_
    · linarith
    · rw [hKb]; linarith
    · rw [hKb]; linarith
  choose! dE hdE using hlowτ
  choose! dX hdX using fun τ (hτ : 0 < τ) =>
    hmix δ hδ hδX' hR Wa Wb W1a W1b Fma Fmb hD τ hτ
  have hbarτ : ∀ (Wh W1 : ℝ → MacroField) (Fm : ℝ → PhaseFn), IsMacroFamily (etaBar B.r) Wh →
      (∀ τ, 0 ≤ τ → H.X (2 * P.k) P.etaLow (Wh τ) < (B'.eps Q δ τ) ^ (2 / 3 : ℝ)) →
      H.IsSystem B' δ Wh W1 Fm → (∀ τ, 0 ≤ τ → H.BootAt B' δ Wh W1 Fm τ) →
      ∀ τ, 0 < τ → ∃ D, HasDerivAt (fun σ => H.energyBar B' σ (W1 σ + H.A2 Wh σ) (Fm σ)) D τ ∧
        D ≤ -cB * ((B'.eps Q δ τ)⁻¹ *
            B'.YkLamNorm Q Wt τ P.ν (2 * P.k + 2) (etaBar B.r) (Fm τ) ^ 2) +
          CB * (B'.eps Q δ τ) ^ (1 / 2 : ℝ) + CB * B'.Rs τ ^ (-B.r + 1) * δ ^ (2 * ell) :=
    fun Wh W1 Fm hWh hball hsys hboot τ hτ =>
      hbar δ hδ hδB' hR Wh hWh hball (τ + 1) W1 Fm (hsys.isSystemOn H (τ + 1)) τ
        ⟨hτ, by linarith⟩ (hboot τ hτ.le)
  choose! dA hdA using hbarτ Wa W1a Fma hWa hba hsa (fun τ hτ => (Sa τ hτ).2.2.2.2)
  choose! dB hdB using hbarτ Wb W1b Fmb hWb hbb hsb (fun τ hτ => (Sb τ hτ).2.2.2.2)
  -- the mixed energy and the Lyapunov function
  set w := omega Q.γ B.r with hwdef
  set ED : ℝ → ℝ := fun σ => H.energyLow B' σ (W1a σ - W1b σ)
    (fun Y U => Fma σ Y U - Fmb σ Y U) with hED
  set xf : ℝ → ℝ := fun σ => H.X (2 * P.k) η (W1a σ - W1b σ) with hxf
  set Em : ℝ → ℝ := fun σ => (B'.eps Q δ σ) ^ (-1 : ℝ) * ED σ +
    (B'.eps Q δ σ) ^ (-(4 / 3 : ℝ)) * xf σ ^ 2 with hEm
  set Em' : ℝ → ℝ := fun σ => (B'.eps Q δ σ) ^ (-1 : ℝ) * dE σ +
    w * ((B'.eps Q δ σ) ^ (-1 : ℝ) * ED σ) + (B'.eps Q δ σ) ^ (-(4 / 3 : ℝ)) * dX σ +
    4 / 3 * w * ((B'.eps Q δ σ) ^ (-(4 / 3 : ℝ)) * xf σ ^ 2) with hEm'
  set A1 := 2 * CB / cB with hA1
  set A2 := 2 * CB * δ ^ (2 * ell) / cB with hA2
  set Ψ : ℝ → ℝ := fun σ => -(cB⁻¹ * (H.energyBar B' σ (W1a σ + H.A2 Wa σ) (Fma σ) +
    H.energyBar B' σ (W1b σ + H.A2 Wb σ) (Fmb σ))) + phiPrim_df B' Q δ A1 A2 1 σ with hΨ
  set Ψ' : ℝ → ℝ := fun σ => -(cB⁻¹ * (dA σ + dB σ)) +
    (A1 * (B'.eps Q δ σ) ^ (1 / 2 : ℝ) + A2 * B'.Rs σ ^ (-B'.r + 1) +
      1 * (B'.eps Q δ σ) ^ (1 / 3 - 4 * ell)) with hΨ'
  set t := s + 1 with ht
  have hloc : IsMacroFamilyLoc η (fun τ => W1a τ - W1b τ) := hD.loc.mono_eta hηl
  have hxf2 : ∀ σ, xf σ ^ 2 = XnInner Wt (2 * P.k) η (H.ϖ (2 * P.k) η)
      (W1a σ - W1b σ) (W1a σ - W1b σ) := fun σ => H.X_sq_bs _ _ _
  have hcx : Continuous fun σ => xf σ ^ 2 := by
    rw [show (fun σ => xf σ ^ 2) = fun σ => XnInner Wt (2 * P.k) η (H.ϖ (2 * P.k) η)
      (W1a σ - W1b σ) (W1a σ - W1b σ) from funext hxf2]
    exact continuous_iff_continuousAt.2 fun τ =>
      (hasDerivAt_XnInner_even Wt P.k _ hloc τ).continuousAt
  have hcED : ContinuousOn ED (Ici 0) := by
    refine ContinuousOn.add (Continuous.continuousOn ?_) ?_
    · exact continuous_const.mul (continuous_iff_continuousAt.2 fun τ =>
        (H.hasDerivAt_ZNormSq_bs hloc τ).continuousAt)
    · exact continuousOn_YkNorm_sq_bs (hD.regular.mono_bs hηl) B' P.ν_pos _
  have hcEm : ContinuousOn Em (Icc 0 t) := by
    refine ((continuous_eps_rpow_df B' Q hδ _).continuousOn.mul
      (hcED.mono Icc_subset_Ici_self)).add ?_
    exact ((continuous_eps_rpow_df B' Q hδ _).mul hcx).continuousOn
  have hcΨ : ContinuousOn Ψ (Icc 0 t) := by
    have ha := (H.boot_continuous_bs hB hWa (hsa.isSystemOn H t)).2.2
    have hb := (H.boot_continuous_bs hB hWb (hsb.isSystemOn H t)).2.2
    refine (((ha.add hb).const_smul cB⁻¹).neg.mono Icc_subset_Ici_self).add ?_
    exact (continuous_iff_continuousAt.2 fun τ =>
      (hasDerivAt_phiPrim_df B' Q hδ hω A1 A2 1 τ).continuousAt).continuousOn
  have hrr' : omega Q.γ B'.r = w := rfl
  -- the derivatives
  have hdEm : ∀ τ ∈ Ioo 0 t, HasDerivAt Em (Em' τ) τ := by
    intro τ hτ
    have h1 := hasDerivAt_eps_rpow_df B' Q hδ (-1) τ
    have h2 := hasDerivAt_eps_rpow_df B' Q hδ (-(4 / 3)) τ
    rw [hrr'] at h1 h2
    have hE := (hdE τ hτ.1).1
    have hX := (hdX τ hτ.1).1
    refine ((h1.mul hE).add (h2.mul hX)).congr_deriv ?_
    simp only [hEm']
    ring
  have hdΨ : ∀ τ ∈ Ioo 0 t, HasDerivAt Ψ (Ψ' τ) τ := by
    intro τ hτ
    have ha := (hdA τ hτ.1).1
    have hb := (hdB τ hτ.1).1
    have hp := hasDerivAt_phiPrim_df B' Q hδ hω A1 A2 1 τ
    exact ((ha.add hb).const_mul cB⁻¹).neg.add hp
  -- the differential inequality `E_mix' ≤ K Ψ' (E_mix + M²)`
  have hineq : ∀ τ ∈ Ioo 0 t, Em' τ ≤ Kt * Ψ' τ * (Em τ + M ^ 2) := by
    intro τ hτ
    have hε0 := hεpos τ
    obtain ⟨-, hεδ, -, -⟩ := scale_facts_bs P hδ hδle hR hτ.1.le
    have hm := hA2d δ hδ hδle hR Wa Wb hWa hWb hba hbb M hM τ hτ.1.le
    have hsm : (C2 ^ 2 / (4 * cL) + C2 + KL) * δ ^ (1 / 3 - 2 * ell) ≤
        2 * P.lam1 - 4 / 3 * w := by
      have h := hd2' δ hδ hδ2'
      have e : (C2 ^ 2 / (4 * cL) + C2 + KL) / gap * δ ^ (1 / 3 - 2 * ell) =
          (C2 ^ 2 / (4 * cL) + C2 + KL) * δ ^ (1 / 3 - 2 * ell) / gap := by ring
      rw [e, div_le_iff₀ hgap] at h
      rw [← hgapd]; linarith
    have hG : (B'.eps Q δ τ) ^ (1 / 3 - 4 * ell) ≤ (B'.eps Q δ τ)⁻¹ *
        (B'.YkLamNorm Q Wt τ P.ν (2 * P.k + 2) (etaBar B.r) (Fma τ) ^ 2 +
          B'.YkLamNorm Q Wt τ P.ν (2 * P.k + 2) (etaBar B.r) (Fmb τ) ^ 2) +
        (B'.eps Q δ τ) ^ (1 / 3 - 4 * ell) := by
      have : 0 ≤ (B'.eps Q δ τ)⁻¹ *
          (B'.YkLamNorm Q Wt τ P.ν (2 * P.k + 2) (etaBar B.r) (Fma τ) ^ 2 +
            B'.YkLamNorm Q Wt τ P.ν (2 * P.k + 2) (etaBar B.r) (Fmb τ) ^ 2) :=
        mul_nonneg (inv_nonneg.2 hε0.le) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      linarith
    have hem := emix_deriv_df hε0 hεδ hδle hω hlamω hcL hKL hC2
      (H.energyLow_nonneg_bs B' τ _ _) (Real.sqrt_nonneg _) hG hm (hdE τ hτ.1).2
      (hdX τ hτ.1).2 hsm
    have e1 : (B'.eps Q δ τ) ^ (-1 : ℝ) = (B'.eps Q δ τ)⁻¹ := Real.rpow_neg_one _
    have hEmτ : Em τ = (B'.eps Q δ τ)⁻¹ * ED τ +
        (B'.eps Q δ τ) ^ (-(4 / 3 : ℝ)) * xf τ ^ 2 := by simp only [hEm, e1]
    have hEm'τ : Em' τ = (B'.eps Q δ τ)⁻¹ * dE τ + w * ((B'.eps Q δ τ)⁻¹ * ED τ) +
        (B'.eps Q δ τ) ^ (-(4 / 3 : ℝ)) * dX τ +
        4 / 3 * w * ((B'.eps Q δ τ) ^ (-(4 / 3 : ℝ)) * xf τ ^ 2) := by simp only [hEm', e1]
    rw [← hKt, ← hEmτ, ← hEm'τ] at hem
    -- `G ≤ Ψ'`
    have hA := (hdA τ hτ.1).2
    have hB := (hdB τ hτ.1).2
    have hsum := mul_le_mul_of_nonneg_left (add_le_add hA hB) (inv_nonneg.2 hcB.le)
    have e2 : cB⁻¹ * (-cB * ((B'.eps Q δ τ)⁻¹ *
          B'.YkLamNorm Q Wt τ P.ν (2 * P.k + 2) (etaBar B.r) (Fma τ) ^ 2) +
        CB * (B'.eps Q δ τ) ^ (1 / 2 : ℝ) + CB * B'.Rs τ ^ (-B.r + 1) * δ ^ (2 * ell) +
        (-cB * ((B'.eps Q δ τ)⁻¹ *
          B'.YkLamNorm Q Wt τ P.ν (2 * P.k + 2) (etaBar B.r) (Fmb τ) ^ 2) +
        CB * (B'.eps Q δ τ) ^ (1 / 2 : ℝ) + CB * B'.Rs τ ^ (-B.r + 1) * δ ^ (2 * ell))) =
        -((B'.eps Q δ τ)⁻¹ *
          (B'.YkLamNorm Q Wt τ P.ν (2 * P.k + 2) (etaBar B.r) (Fma τ) ^ 2 +
            B'.YkLamNorm Q Wt τ P.ν (2 * P.k + 2) (etaBar B.r) (Fmb τ) ^ 2)) +
        A1 * (B'.eps Q δ τ) ^ (1 / 2 : ℝ) + A2 * B'.Rs τ ^ (-B.r + 1) := by
      rw [hA1, hA2]; field_simp; ring
    have hGΨ : (B'.eps Q δ τ)⁻¹ *
        (B'.YkLamNorm Q Wt τ P.ν (2 * P.k + 2) (etaBar B.r) (Fma τ) ^ 2 +
          B'.YkLamNorm Q Wt τ P.ν (2 * P.k + 2) (etaBar B.r) (Fmb τ) ^ 2) +
        (B'.eps Q δ τ) ^ (1 / 3 - 4 * ell) ≤ Ψ' τ := by
      simp only [hΨ', hrr]
      linarith
    have hEm0 : 0 ≤ Em τ + M ^ 2 := by
      rw [hEmτ]
      have hEn := H.energyLow_nonneg_bs B' τ (W1a τ - W1b τ)
        (fun Y U => Fma τ Y U - Fmb τ Y U)
      have hq := Real.rpow_nonneg hε0.le (-(4 / 3 : ℝ))
      have h1 : 0 ≤ (B'.eps Q δ τ)⁻¹ * ED τ := mul_nonneg (inv_nonneg.2 hε0.le) hEn
      have h2 : 0 ≤ (B'.eps Q δ τ) ^ (-(4 / 3 : ℝ)) * xf τ ^ 2 := mul_nonneg hq (sq_nonneg _)
      have h3 := sq_nonneg M
      linarith
    exact hem.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGΨ hKt0) hEm0)
  -- `E_mix(0) = 0`
  have h0W : W1a 0 - W1b 0 = 0 := by rw [hW0, sub_self]
  have h0F : (fun Y U => Fma 0 Y U - Fmb 0 Y U) = (0 : PhaseFn) := by
    funext Y U; rw [hF0]; simp
  have hED0 : ED 0 = 0 := by
    simp only [hED]; rw [h0W, h0F]; exact H.energyLow_zero_df B' 0
  have hxf0 : xf 0 = 0 := by simp only [hxf]; rw [h0W]; exact H.X_zero_df η
  have hEm00 : Em 0 = 0 := by simp only [hEm, hED0, hxf0]; ring
  -- `K(Ψ(s) − Ψ(0)) ≤ 1/5`
  have hsmallΨ : Kt * (Ψ s - Ψ 0) ≤ 1 / 5 := by
    have hA10 : 0 ≤ A1 := by rw [hA1]; positivity
    have hA20 : 0 ≤ A2 := by rw [hA2]; positivity
    have hφ := phiPrim_sub_le_df B' Q hδ hω hA10 hA20 zero_le_one s
    have hEa0 := (Ia 0 le_rfl).2.2.2.1
    have hEb0 := (Ib 0 le_rfl).2.2.2.1
    have hEas := H.energyBar_nonneg_bs B' s (W1a s + H.A2 Wa s) (Fma s)
    have hEbs := H.energyBar_nonneg_bs B' s (W1b s + H.A2 Wb s) (Fmb s)
    have hR0 : B'.R0 ^ (-B'.r + 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos B'.one_le_R0 (by rw [hrr]; linarith)
    have hd2l : 0 ≤ δ ^ (2 * ell) := Real.rpow_nonneg hδ.le _
    have hcBi : 0 < cB⁻¹ := inv_pos.2 hcB
    -- the terms of `Ψ(s) − Ψ(0)`
    have t1 : cB⁻¹ * (H.energyBar B' 0 (W1a 0 + H.A2 Wa 0) (Fma 0) +
        H.energyBar B' 0 (W1b 0 + H.A2 Wb 0) (Fmb 0)) ≤ 2 / cB * δ ^ (2 * ell) := by
      have := mul_le_mul_of_nonneg_left (add_le_add hEa0.le hEb0.le) hcBi.le
      have e : cB⁻¹ * (δ ^ (2 * ell) + δ ^ (2 * ell)) = 2 / cB * δ ^ (2 * ell) := by ring
      linarith
    have t2 : A1 * δ ^ (1 / 2 : ℝ) / (1 / 2 * omega Q.γ B'.r) = cb * δ ^ (1 / 2 : ℝ) := by
      rw [hA1, hcb, hrr']; ring
    have t3 : A2 * B'.R0 ^ (-B'.r + 1) / ((B'.r - 1) / B'.r) ≤
        2 * CB / cB * (B.r / (B.r - 1)) * δ ^ (2 * ell) := by
      rw [hrr, hA2]
      have hq : 0 ≤ 2 * CB * δ ^ (2 * ell) / cB * (B.r / (B.r - 1)) := by positivity
      have e : 2 * CB * δ ^ (2 * ell) / cB * B'.R0 ^ (-B.r + 1) / ((B.r - 1) / B.r) =
          2 * CB * δ ^ (2 * ell) / cB * (B.r / (B.r - 1)) * B'.R0 ^ (-B.r + 1) := by
        field_simp
      rw [e]
      have hR0' : B'.R0 ^ (-B.r + 1) ≤ 1 := by rw [← hrr]; exact hR0
      calc 2 * CB * δ ^ (2 * ell) / cB * (B.r / (B.r - 1)) * B'.R0 ^ (-B.r + 1)
          ≤ 2 * CB * δ ^ (2 * ell) / cB * (B.r / (B.r - 1)) * 1 :=
            mul_le_mul_of_nonneg_left hR0' hq
        _ = _ := by ring
    have t4 : 1 * δ ^ (1 / 3 - 4 * ell) / ((1 / 3 - 4 * ell) * omega Q.γ B'.r) =
        cc * δ ^ (1 / 3 - 4 * ell) := by rw [hcc, hrr']; ring
    have hΨd : Ψ s - Ψ 0 ≤ ca * δ ^ (2 * ell) + cb * δ ^ (1 / 2 : ℝ) +
        cc * δ ^ (1 / 3 - 4 * ell) := by
      simp only [hΨ]
      rw [t2, t4] at hφ
      have hEs : 0 ≤ cB⁻¹ * (H.energyBar B' s (W1a s + H.A2 Wa s) (Fma s) +
          H.energyBar B' s (W1b s + H.A2 Wb s) (Fmb s)) := by positivity
      have hca' : ca * δ ^ (2 * ell) = 2 / cB * δ ^ (2 * ell) +
          2 * CB / cB * (B.r / (B.r - 1)) * δ ^ (2 * ell) := by rw [hca]; ring
      linarith
    have s1 := hda' δ hδ hδa'
    have s2 := hdb' δ hδ hδb'
    have s3 := hdc' δ hδ hδc'
    have := mul_le_mul_of_nonneg_left hΨd hKt0
    linarith
  -- the conclusion
  have hst : s ∈ Icc 0 t := ⟨hs, by rw [ht]; linarith⟩
  have hfin := le_div_four_of_hasDerivAt_le_df (sq_nonneg M) hcEm hcΨ hdEm hdΨ hineq hEm00 hst
      hsmallΨ
  have hε0 := hεpos s
  have hq0 := Real.rpow_nonneg hε0.le (-(4 / 3 : ℝ))
  have hED0' : 0 ≤ (B'.eps Q δ s) ^ (-1 : ℝ) * ED s :=
    mul_nonneg (Real.rpow_nonneg hε0.le _) (H.energyLow_nonneg_bs B' s _ _)
  have hx2 : (B'.eps Q δ s) ^ (-(4 / 3 : ℝ)) * xf s ^ 2 ≤ M ^ 2 / 4 := by
    have : Em s = (B'.eps Q δ s) ^ (-1 : ℝ) * ED s +
        (B'.eps Q δ s) ^ (-(4 / 3 : ℝ)) * xf s ^ 2 := rfl
    linarith
  have hqq : (B'.eps Q δ s) ^ (4 / 3 : ℝ) * (B'.eps Q δ s) ^ (-(4 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hε0]; norm_num
  have hx2' : xf s ^ 2 ≤ (M / 2 * (B'.eps Q δ s) ^ (2 / 3 : ℝ)) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hx2 (Real.rpow_nonneg hε0.le (4 / 3 : ℝ))
    rw [← mul_assoc, hqq, one_mul] at h
    have e : (M / 2 * (B'.eps Q δ s) ^ (2 / 3 : ℝ)) ^ 2 =
        (B'.eps Q δ s) ^ (4 / 3 : ℝ) * (M ^ 2 / 4) := by
      have e0 : ((B'.eps Q δ s) ^ (2 / 3 : ℝ)) ^ 2 = (B'.eps Q δ s) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; norm_num
      rw [mul_pow, e0]; ring
    rw [e]; exact h
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _)
    (mul_nonneg (by linarith) (Real.rpow_nonneg hε0.le _)) two_ne_zero).1 hx2'

end MacroStability

end KineticTheory.Implosion

end
