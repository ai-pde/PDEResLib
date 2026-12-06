import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaBar.BarMicroBound

/-!
# Proposition 9.5: the `E_{k+1,η̄}` inequality (9.66)–(9.68)

Part of `KineticTheory/Implosion/Bootstrap.lean` (split from `Prop95.lean` 2026-11-17).
`boot_bar_deriv_bs` is used by `prop95_on_bs` in `Prop95.lean`.
-/

open MeasureTheory Real Set Finset Metric Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion


variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}

/-! ### The `η̄` differential inequality (BCGJVY §9.5.3) -/

/-- **The `E_{k+1,η̄}` differential inequality** (BCGJVY (9.66)–(9.68))
: under the hypotheses of `boot_low_deriv_bs`,
`d/ds E_{k+1,η̄}(W₁ + W₂, F̃_m) ≤ −c ε_s⁻¹‖F̃_m‖²_{Y^{2k+2}_{Λ,η̄}} + C ε_s^{1/2} +
C R_s^{−r+1} δ^{2ℓ}` (the last term is the extra term of the corrected (4.5c), `critical`, with
`‖W‖²_{X⁰_{η̄}} ≲ E_{k+1,η̄} ≤ δ^{2ℓ}`).

Route (§9.5.3): `hasDerivAt_XnInner_even` for `W = W₁ + W₂` (`IsMacroFamilyLoc.add_bs`), whose
equation is `∂_sW = L_{E,s}W + K_k(Ŵ₁ − W₁) − (I₁, I₂, −I₂)(F̃_m) − E` (`A2_solves`,
`LEs_add_bs`); `critical`, with `∫⟨X⟩^{η̄−r}|W|² ≲ ‖W‖²_{X⁰_{η_}}` (`η̄ − η_ < r`);
`⟨K_k(Ŵ₁ − W₁), W⟩_{X^{2k+2}_{η̄}}` by `K_bound` and the finite rank of `K_k` (on its
finite-dimensional range, of regular fields, the `X^{2k+2}_{η̄}` seminorm is bounded by the
`X^{2k+6}_{η_}` norm); Proposition 7.1 at `η̄`; (6.8b) at `η̄`; (8.2), (8.4a) at `η₁ = η₂ = η̄`.

**The macro–macro term** `ε_s⁻¹⟨N(F̃_M, F̃_M), F̃_m⟩_{Y^{2k+2}_{η̄}}` needs (8.4b) with the two
macroscopic factors in the *`η_` weight* and only `h` in the `η̄` weight: with all factors at
`η̄`, the `η̄`-norms of `F̃_M = F_M(W₁ + W₂)` are only `O(δ^ℓ)` (they need not decay, BCGJVY
Remark 9.3), leaving after Young the non-integrable forcing `δ^{4ℓ} ε_s⁻¹`. This mixed-weight
form is BCGJVY's (8.4b) *as printed* (`‖f‖_{Y^{k−4}_{η_}}`, `‖g‖_{Y^k_{η_}}`, …, `‖h‖_{Y^k_{Λ,η}}`),
and (9.57) uses it. (Status 2026-11-17: an earlier transcription of the field
`CollisionYEstimates.nonlinear_macro'` put `f`, `g` at `η`; this was a transcription error, not a
paper erratum, and is fixed: the field now has `f`, `g` at `E.etaLow` and `h` at any
`η ∈ [η_, η̄]`, proved for Landau in `T81Macro.lean` from the weight condition
`2η_ ≥ η + η̄ − r(1 + ω)`, i.e. (8.1).) -/
theorem boot_bar_deriv_bs (hQ : TransportAdmissible Q B.r) (E : B.CollisionYEstimates Q Wt)
    (H : MacroStability B Q Wt P) (hEta : E.etaLow = P.etaLow) (hν : P.NuAdmissible Wt E.Cγ)
    (hk22 : 22 ≤ 2 * P.k + 2) (hgain : Q.gain ≤ 6) :
    ∃ δ₁ c C : ℝ, 0 < δ₁ ∧ 0 < c ∧ 0 ≤ C ∧ ∀ δ, 0 < δ → δ < δ₁ →
      ∀ (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)),
      let B' := B.atScale Q δ hR
      ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1hat s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      ∀ (T : ℝ) W1 Fm, H.IsSystemOn B' δ W1hat W1 Fm T → ∀ s ∈ Ioo 0 T,
      H.BootAt B' δ W1hat W1 Fm s →
      ∃ D, HasDerivAt (fun τ => H.energyBar B' τ (W1 τ + H.A2 W1hat τ) (Fm τ)) D s ∧
        D ≤ -c * ((B'.eps Q δ s)⁻¹ *
            B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) (etaBar B.r) (Fm s) ^ 2) +
          C * (B'.eps Q δ s) ^ (1 / 2 : ℝ) + C * B'.Rs s ^ (-B.r + 1) * δ ^ (2 * ell) := by
  obtain ⟨δM, CM, hδM, hCM, hMac⟩ := H.bar_macro_bound_bs hQ
  obtain ⟨δm, Cmi, hδm, hCmi, hMic⟩ := H.bar_micro_bound_bs hQ E hEta hν hk22 hgain
  set ηb := etaBar B.r with hηb
  set k' := 2 * P.k + 2 with hk'
  have hk'e : Even k' := ⟨P.k + 1, by rw [hk']; ring⟩
  have hk'2 : 2 ≤ k' := by rw [hk']; omega
  set ϖb := H.ϖ k' ηb with hϖb
  have hϖb0 : 0 < ϖb := H.ϖ_pos _ _
  obtain ⟨Cx, hCx⟩ := B.cross_cancellation Q Wt hQ k' hk'e hk'2 (le_refl ηb) P.ν ϖb P.ν_pos
    P.ν_le_one hϖb0
  obtain ⟨Cd, hCd⟩ := B.cross_dM Q Wt hQ k' hk'e (le_refl ηb) P.ν ϖb P.ν_pos P.ν_le_one hϖb0
  have hCγ := E.Cγ_pos
  set u := E.Cγ / 24 with hu
  have hu0 : 0 < u := by positivity
  set K := (2 * (|Cx| + |Cd|)) ^ 2 / (4 * u) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨min (min δM δm) 1, E.Cγ / 6, CM + Cmi + K, lt_min (lt_min hδM hδm) one_pos,
    by positivity, by positivity, ?_⟩
  intro δ hδ hδ1 hR B' W1hat hW hball T W1 Fm hsys s hs hboot
  have hδM' : δ < δM := lt_of_lt_of_le hδ1 ((min_le_left _ _).trans (min_le_left _ _))
  have hδm' : δ < δm := lt_of_lt_of_le hδ1 ((min_le_left _ _).trans (min_le_right _ _))
  have hδle : δ ≤ 1 := (lt_of_lt_of_le hδ1 (min_le_right _ _)).le
  have hB : B.Sibling B' := ⟨rfl, rfl⟩
  have hs0 : 0 ≤ s := hs.1.le
  obtain ⟨DM, hDM, hDMle⟩ := hMac δ hδ hδM' hR W1hat hW hball T W1 Fm hsys s hs hboot
  obtain ⟨Dm, hDm, hDmle⟩ := hMic δ hδ hδm' hR W1hat hW hball T W1 Fm hsys s hs hboot
  refine ⟨DM + Dm, hDM.add hDm, ?_⟩
  obtain ⟨hε0, hεδ, -, -⟩ := scale_facts_bs P hδ hδle hR hs0
  -- the data at `s`
  have hFm : IsRegularFamily ηb Fm := hsys.2.1
  have hg : IsPhaseRegular ηb (Fm s) := hFm.isPhaseRegular s
  have hmic : B'.projMicro s (Fm s) = Fm s := (hsys.2.2.1 s ⟨hs0, hs.2⟩).1
  have hA2 := H.A2_solves W1hat hW
  have hW1 : IsMacroRegular ηb (W1 s) := (hsys.1.2.1 s).1
  have hW2 : IsMacroRegular ηb (H.A2 W1hat s) := (hA2.1.2.1 s).1
  have hWs : IsMacroRegular ηb (W1 s + H.A2 W1hat s) := Background.isMacroRegular_add_bs hW1 hW2
  -- the cross terms (7.1a), (7.1b)
  have hx := hCx B' hB s hs0 (W1 s + H.A2 W1hat s) hWs (Fm s) hg hmic
  have hy := hCd B' hB s hs0 (W1 s + H.A2 W1hat s) hWs (Fm s) hg hmic
  have hxb2 : H.X k' ηb (W1 s + H.A2 W1hat s) ^ 2 ≤ 1 := by
    have h := hboot.2.2
    have hd2 : δ ^ (2 * ell) ≤ 1 := Real.rpow_le_one hδ.le hδle (by norm_num [ell])
    have hk1 : (1 : ℝ) ≤ kappa := by unfold kappa; norm_num
    have h1 := mul_le_mul_of_nonneg_right hk1 (sq_nonneg (H.X k' ηb (W1 s + H.A2 W1hat s)))
    have h2 := sq_nonneg (B'.YkNorm Wt s P.ν (2 * P.k + 2) (etaBar B.r) (Fm s))
    simp only [MacroStability.energyBar] at h
    linarith
  set ε := B'.eps Q δ s with hεdef
  set xb := XnNorm Wt k' ηb ϖb (W1 s + H.A2 W1hat s) with hxbdef
  set Lb := B'.YkLamNorm Q Wt s P.ν k' ηb (Fm s) with hLbdef
  set I0 := XnInner Wt k' ηb ϖb (W1 s + H.A2 W1hat s) (B'.microForcing s (Fm s)) with hI0
  set Y1 := B'.YkInner Wt s P.ν k' ηb (B'.projMicro s (freeTransport
    (B'.FM s (W1 s + H.A2 W1hat s)))) (Fm s) with hY1
  set Y2 := B'.YkInner Wt s P.ν k' ηb (B'.projMicro s fun X V =>
    (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s (W1 s + H.A2 W1hat s) X V) (Fm s) with hY2
  have hxb0 : 0 ≤ xb := Real.sqrt_nonneg _
  have hLb0 : 0 ≤ Lb := B'.YkLamNorm_nonneg_ml Q Wt _ _ _ _ _
  have hxb2' : xb ^ 2 ≤ 1 := hxb2
  set R := B'.Rs s ^ (-B.r + 1) * δ ^ (2 * ell) with hR'
  have hR0 : 0 ≤ R := mul_nonneg (Real.rpow_nonneg (B'.Rs_pos s).le _) (Real.rpow_nonneg hδ.le _)
  have hDMle' : DM ≤ 2 * kappa * I0 + CM * ε ^ (1 / 2 : ℝ) + CM * R := by
    rw [hR', ← mul_assoc]; exact hDMle
  clear_value ε xb Lb I0 Y1 Y2 R
  -- `2κ⟨W, mF⟩ − 2Y₁ − 2Y₂ ≤ 2(|C_x| + |C_d|)‖W‖‖F̃_m‖_Λ`
  have hcross : 2 * kappa * I0 - 2 * Y1 - 2 * Y2 ≤ (2 * (|Cx| + |Cd|)) * xb * Lb := by
    have h1 : kappa * I0 - Y1 ≤ |Cx| * xb * Lb :=
      (le_abs_self _).trans (hx.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) hxb0) hLb0))
    have h2 : -Y2 ≤ |Cd| * xb * Lb :=
      (neg_le_abs _).trans (hy.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) hxb0) hLb0))
    linarith
  have hyoung := young_eps_half (C := 2 * (|Cx| + |Cd|)) (N := xb)
      (L := Lb) hu0 hε0
  have hε1 : ε ≤ 1 := hεδ.trans hδle
  have hp : ε ≤ ε ^ (1 / 2 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hKε : K * ε * xb ^ 2 ≤ K * ε ^ (1 / 2 : ℝ) := by
    have h1 : K * ε * xb ^ 2 ≤ K * ε * 1 :=
      mul_le_mul_of_nonneg_left hxb2' (mul_nonneg hK0 hε0.le)
    have h2 : K * ε * 1 ≤ K * ε ^ (1 / 2 : ℝ) := by
      rw [mul_one]; exact mul_le_mul_of_nonneg_left hp hK0
    linarith
  have e1 : u / ε * Lb ^ 2 = u * (ε⁻¹ * Lb ^ 2) := by rw [div_eq_mul_inv]; ring
  have e2 : 5 * E.Cγ / 24 * (ε⁻¹ * Lb ^ 2) = 5 * u * (ε⁻¹ * Lb ^ 2) := by rw [hu]; ring
  have e3 : E.Cγ / 6 * (ε⁻¹ * Lb ^ 2) = 4 * u * (ε⁻¹ * Lb ^ 2) := by rw [hu]; ring
  rw [e2] at hDmle
  have hCR : CM * R ≤ (CM + Cmi + K) * R := mul_le_mul_of_nonneg_right (by linarith) hR0
  have hCε : (CM + Cmi + K) * ε ^ (1 / 2 : ℝ) =
      CM * ε ^ (1 / 2 : ℝ) + Cmi * ε ^ (1 / 2 : ℝ) + K * ε ^ (1 / 2 : ℝ) := by ring
  have hRe : (CM + Cmi + K) * B'.Rs s ^ (-B.r + 1) * δ ^ (2 * ell) = (CM + Cmi + K) * R := by
    rw [hR']; ring
  rw [e1] at hyoung
  have hneg : -(E.Cγ / 6) * (ε⁻¹ * Lb ^ 2) = -(4 * u * (ε⁻¹ * Lb ^ 2)) := by rw [neg_mul, e3]
  rw [hneg, hRe, hCε]
  linarith

end KineticTheory.Implosion
