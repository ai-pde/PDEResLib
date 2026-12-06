import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaLow.LowMacro
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaLow.LowMicro

/-!
# Proposition 9.5: the `E_{k+1,η_}` inequality (9.58a)

Part of `KineticTheory/Implosion/Bootstrap.lean` (split from `Prop95.lean` 2026-11-17 so that
the three differential inequalities of §9.5.1–9.5.3 can be worked on separately).
`boot_low_deriv_bs` is used by `prop95_on_bs` in `Prop95.lean`.

Proved (W14-C25) from the macroscopic `Z`-energy identity (`MacroStability.low_macro_core_lw`,
`LowMacro.lean`), the microscopic bound (`MacroStability.low_micro_bound_lw`, `LowMicro.lean`)
and Proposition 7.1, with the auxiliary lemmas of `LowAux2.lean`. The micro bound needs the
finiteness of the `Y_{η_}` norms of the weighted derivatives of `N(f, g)`; it is taken from the
`η̄` statement `Background.yfin_nonlinColl_bs` (`BarNonlin.lean`) by monotonicity in the weight.
-/

open MeasureTheory Real Set Finset Metric Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion


variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}

/-! ### The pointwise differential inequalities (BCGJVY §9.5.1–9.5.3) -/

set_option maxHeartbeats 400000 in
/-- **The `E_{k+1,η_}` differential inequality** (BCGJVY (9.58a)): for `δ` small, along
a solution of (9.39) on `[0, T)` with input in the ball (9.36), at every `s ∈ (0, T)` where the
bootstrap assumptions (9.45) hold (`BootAt`),
`d/ds E_{k+1,η_} ≤ −2λ₁ E_{k+1,η_} − c ε_s⁻¹ ‖F̃_m‖²_{Y^{2k+2}_{Λ,η_}} + C ε_s`.

Route (§9.5.1): `hasDerivAt_ZNormSq_bs`, `Background.hasDerivAt_YkNormSq` and the equations of
`IsSystemOn`; `coercive_Z` (9.8) and (6.8b) at `ν = P.ν` (the proof of `Lmic_estimate_at_bs`
uses micro-ness of `F̃_m` only at `s`, which `IsSystemOn` gives for `s < T`); the cross terms by
Proposition 7.1 ((7.1a) for `W₁`, (7.1c) for the `ϖ'`-part of `Z`, (7.1b), (7.1d) for
`F_M(W₂)`); `(L_{E,s} − L_E)W₂` by `error` and (9.47a), with `R_s^{−r} = ε_s^{1/ω} ≤ ε_s²`; the
nonlinear term by (8.2) (`η₁ = η̄`, `η₂ = η_`), (8.4a) (`η₁ = η_`, `η₂ = η̄`) and (8.4b) at `η_`;
the errors by (A.6) (`XnNorm_error_le`) and (6.8e). Besides these it needs: the nestedness
`‖W‖_{Xⁿ_{η_}} ≲ ‖W‖_{X^{2k+6}_{η_}}`, `n ≤ 2k + 6` (from `FMAux.weighted_elliptic`), the
bilinearity of `⟨·,·⟩_{Xⁿ}`, `⟨·,·⟩_{Y^k}` and of `N` on regular arguments, and the regularity
(smoothness, integrable pairings) of `L_{E,s}f`, `L_E f`, `(I₁, I₂, −I₂)(F̃_m)` (for `L_{E,s}`
derivable from `macro_identity`, for `L_E W₂` from `A2_solves`). The rate is `c = C̄_γ/12`.
Depends on `Background.yfin_nonlinColl_bs` (finiteness of the `Y_η̄` norms of `D_{a,b}N(f, g)`)
and, through Theorem 6.3, on `Lmic_pairing_split`. -/
theorem boot_low_deriv_bs (hQ : TransportAdmissible Q B.r) (E : B.CollisionYEstimates Q Wt)
    (H : MacroStability B Q Wt P) (hEta : E.etaLow = P.etaLow) (hν : P.NuAdmissible Wt E.Cγ)
    (hk22 : 22 ≤ 2 * P.k + 2) (hgain : Q.gain ≤ 6) :
    ∃ δ₁ c C : ℝ, 0 < δ₁ ∧ 0 < c ∧ 0 ≤ C ∧ ∀ δ, 0 < δ → δ < δ₁ →
      ∀ (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)),
      let B' := B.atScale Q δ hR
      ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1hat s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      ∀ (T : ℝ) W1 Fm, H.IsSystemOn B' δ W1hat W1 Fm T → ∀ s ∈ Ioo 0 T,
      H.BootAt B' δ W1hat W1 Fm s →
      ∃ D, HasDerivAt (fun τ => H.energyLow B' τ (W1 τ) (Fm τ)) D s ∧
        D ≤ -(2 * P.lam1) * H.energyLow B' s (W1 s) (Fm s) -
          c * (B'.eps Q δ s)⁻¹ * B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) P.etaLow (Fm s) ^ 2 +
          C * B'.eps Q δ s := by
  -- the finiteness of the `Y_{η_}` norms of `D_{a,b}N(f, g)` (from the `η̄` ones)
  have hyfin : ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f g, IsPhaseRegular (etaBar B.r) f →
      IsPhaseRegular (etaBar B.r) g → ∀ a b : MI,
        YNormSq P.etaLow (B'.Dab Wt s a b (B'.nonlinColl Q s f g)) < ⊤ :=
    fun B' hB s hs f g hf hg a b => lt_of_le_of_lt
      (YNormSq_mono_lw (MacroStability.etaLow_le_etaBar_bs P) _)
      (Background.yfin_nonlinColl_bs Q Wt hB hs hf hg a b)
  obtain ⟨δm, Cmi, hδm, hCmi, hMic⟩ := H.low_micro_bound_lw hQ E hEta hν hk22 hgain hyfin
  obtain ⟨δ0, hδ0, hR01⟩ := H.exists_delta_R01
  obtain ⟨CA, hA⟩ := fixedPoint_A2_bound_bs H
  have hηl := MacroStability.etaLow_le_etaBar_bs P
  set η := P.etaLow with hηdef
  set k' := 2 * P.k + 2 with hk'
  have hk'e : Even k' := ⟨P.k + 1, by rw [hk']; ring⟩
  have hk'2 : 2 ≤ k' := by rw [hk']; omega
  have e2 : 2 * (P.k + 1) = k' := by rw [hk']; ring
  have e3 : 2 * (P.k + 1) + 1 = k' + 1 := by rw [hk']; ring
  have e6 : 2 * (P.k + 1 + 2) = 2 * P.k + 6 := by ring
  set ϖ2 := H.ϖ k' η with hϖ2
  set ϖ0 := H.ϖ (2 * P.k) η with hϖ0
  have hϖ20 : 0 < ϖ2 := H.ϖ_pos _ _
  have hϖ00 : 0 < ϖ0 := H.ϖ_pos _ _
  set ν := P.ν with hνdef
  have hν0 := P.ν_pos
  have hν1 := P.ν_le_one
  -- the constants
  obtain ⟨Ce2, hCe2⟩ := H.error (P.k + 1) η ⟨le_rfl, hηl⟩
  obtain ⟨Ce0, hCe0⟩ := H.error P.k η ⟨le_rfl, hηl⟩
  obtain ⟨Co3, hCo30, hCo3⟩ := XnNorm_odd_le_gen_lw Wt (P.k + 1) 2 (by norm_num) η
    (H.ϖ_pos (2 * (P.k + 1) + 1) η).le (H.ϖ_pos (2 * P.k + 6) η)
  obtain ⟨Co1, hCo10, hCo1⟩ := XnNorm_odd_le_bs Wt P.k η
    (H.ϖ_pos (2 * P.k + 1) η).le (H.ϖ_pos (2 * P.k + 6) η)
  obtain ⟨Cr2, hCr2⟩ := B.XnNorm_error_le Wt (P.k + 1) hηl (H.ϖ (2 * (P.k + 1)) η)
    B.r_lt_three_halves
  obtain ⟨Cr0, hCr0⟩ := B.XnNorm_error_le Wt P.k hηl ϖ0 B.r_lt_three_halves
  obtain ⟨Cx, hCx⟩ := B.cross_cancellation Q Wt hQ k' hk'e hk'2 hηl ν ϖ2 hν0 hν1 hϖ20
  obtain ⟨Cd, hCd⟩ := B.cross_dM Q Wt hQ k' hk'e hηl ν ϖ2 hν0 hν1 hϖ20
  obtain ⟨Cl, hCl⟩ := B.cross_micro_loss Q Wt hQ k' hk'e hηl ν (H.ϖ (k' + 1) η) hν0 hν1
    (H.ϖ_pos _ _)
  obtain ⟨Cc, hCc⟩ := B.cross_macro_loss Q Wt hQ (2 * P.k) (even_two_mul _) hηl ν ϖ0 hν0 hν1
    hϖ00
  have hCγ := E.Cγ_pos
  set u := E.Cγ / 24 with hu
  have hu0 : 0 < u := by positivity
  have hk1 : (1 : ℝ) ≤ kappa := by unfold kappa; norm_num
  have hk0 : (0 : ℝ) ≤ kappa := by unfold kappa; norm_num
  have hϖZ := H.ϖZ_pos
  set K1 := (2 * (|Cx| + |Cd|)) ^ 2 / (4 * u) with hK1
  set K3 := (2 * |Cl| * Co3 * |CA|) ^ 2 / (4 * u) with hK3
  set K0 := (2 * kappa * H.ϖZ * |Cc|) ^ 2 / (4 * u) with hK0
  set KB := 2 * kappa * (|Ce2| * Co3 * |CA| + |Cr2|) +
    2 * kappa * H.ϖZ * (|Ce0| * Co1 * |CA| + |Cr0|) with hKB
  refine ⟨min (min δm δ0) 1, 2 * u, Cmi + K1 + K3 + K0 + KB,
    lt_min (lt_min hδm hδ0) one_pos, by positivity, by positivity, ?_⟩
  intro δ hδ hδ1 hR B' W1hat hW hball T W1 Fm hsys s hs hboot
  have hδm' : δ < δm := lt_of_lt_of_le hδ1 ((min_le_left _ _).trans (min_le_left _ _))
  have hδ0' : δ < δ0 := lt_of_lt_of_le hδ1 ((min_le_left _ _).trans (min_le_right _ _))
  have hδle : δ ≤ 1 := (lt_of_lt_of_le hδ1 (min_le_right _ _)).le
  have hB : B.Sibling B' := ⟨rfl, rfl⟩
  have hR01' : H.R01 ≤ B'.R0 := hR01 δ hδ hδ0'
  have hs0 : 0 ≤ s := hs.1.le
  obtain ⟨hε0, hεδ, -, hRε⟩ := scale_facts_bs P hδ hδle hR hs0
  obtain ⟨Dm, hDm, hDmle⟩ := hMic δ hδ hδm' hR W1hat hW hball T W1 Fm hsys s hs hboot
  obtain ⟨hZder, hZle⟩ := H.low_macro_core_lw hQ hB hR01' hW hsys hs
  refine ⟨_, (hZder.const_mul kappa).add hDm, ?_⟩
  set ε := B'.eps Q δ s with hεdef
  have hε1 : ε ≤ 1 := hεδ.trans hδle
  have hpow : ∀ {a b : ℝ}, a ≤ b → ε ^ b ≤ ε ^ a := fun hab =>
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hab
  have hRpos : 0 ≤ B'.Rs s ^ (-B.r) := Real.rpow_nonneg (B'.Rs_pos s).le _
  have hRε1 : B'.Rs s ^ (-B.r) ≤ ε := hRε.trans (pow_le_of_le_one hε0.le hε1 two_ne_zero)
  -- the data at `s`
  have hFm : IsRegularFamily (etaBar B.r) Fm := hsys.2.1
  have hgl : IsPhaseRegular η (Fm s) := isPhaseRegular_mono_bs hηl (hFm.isPhaseRegular s)
  have hmic : B'.projMicro s (Fm s) = Fm s := (hsys.2.2.1 s ⟨hs0, hs.2⟩).1
  have hA2 := H.A2_solves W1hat hW
  set W2 := H.A2 W1hat s with hW2def
  have hW1 : IsMacroRegular (etaBar B.r) (W1 s) := (hsys.1.2.1 s).1
  have hW2 : IsMacroRegular (etaBar B.r) W2 := (hA2.1.2.1 s).1
  have hW1l : IsMacroRegular η (W1 s) := isMacroRegular_mono_bs hηl hW1
  have hW2l : IsMacroRegular η W2 := isMacroRegular_mono_bs hηl hW2
  -- the quantities
  set x2 := H.X k' η (W1 s) with hx2
  set x0 := H.X (2 * P.k) η (W1 s) with hx0
  set Nl := B'.YkNorm Wt s ν k' η (Fm s) with hNl
  set L := B'.YkLamNorm Q Wt s ν k' η (Fm s) with hL
  set Zs := H.ZNormSq (W1 s) with hZs
  have hx20 : 0 ≤ x2 := Real.sqrt_nonneg _
  have hx00 : 0 ≤ x0 := Real.sqrt_nonneg _
  have hL0 : 0 ≤ L := B'.YkLamNorm_nonneg_ml Q Wt _ _ _ _ _
  have hZ0 : 0 ≤ XnInner Wt (2 * P.k) η ϖ0 (W1 s) (W1 s) :=
    XnInner_self_nonneg_bs Wt _ _ hϖ00.le _
  have hZd : Zs = x2 ^ 2 + H.ϖZ * XnInner Wt (2 * P.k) η ϖ0 (W1 s) (W1 s) := by
    rw [hZs, hx2, H.X_sq_bs k' η (W1 s)]; rfl
  -- the bootstrap bounds: `x₂ ≤ 1`, `x₀ ≤ 1`
  obtain ⟨hb1, hb2, -⟩ := hboot
  have hε12 : ε ^ (1 - 2 * ell) ≤ 1 := Real.rpow_le_one hε0.le hε1 (by norm_num [ell])
  have hEl : kappa * Zs + Nl ^ 2 ≤ ε ^ (1 - 2 * ell) := hb1
  have hx21 : x2 ^ 2 ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hk1 (sq_nonneg x2)
    have h2 := mul_nonneg hk0 (mul_nonneg hϖZ.le hZ0)
    rw [hZd, mul_add] at hEl
    linarith [sq_nonneg Nl]
  have hx2le : x2 ≤ 1 := (pow_le_one_iff_of_nonneg hx20 two_ne_zero).1 hx21
  have hx01 : x0 ^ 2 ≤ 1 := hb2.trans (Real.rpow_le_one hε0.le hε1 (by norm_num))
  have hx0le : x0 ≤ 1 := (pow_le_one_iff_of_nonneg hx00 two_ne_zero).1 hx01
  -- `‖W₂‖_{X^{2k+3}}`, `‖W₂‖_{X^{2k+1}} ≲ ε^{2/3−ℓ} ≤ 1`
  have hA6 : H.X (2 * P.k + 6) η W2 ≤ |CA| := by
    have h := hA δ hδ hδle hR W1hat hW hball s hs0
    have h1 : ε ^ (2 / 3 - ell) ≤ 1 := Real.rpow_le_one hε0.le hε1 (by norm_num [ell])
    have h2 := Real.rpow_nonneg hε0.le (2 / 3 - ell)
    calc H.X (2 * P.k + 6) η W2 ≤ CA * ε ^ (2 / 3 - ell) := h
      _ ≤ |CA| * ε ^ (2 / 3 - ell) := mul_le_mul_of_nonneg_right (le_abs_self _) h2
      _ ≤ |CA| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |CA| := mul_one _
  have hA6' : H.X (2 * P.k + 6) η W2 ≤ |CA| * ε ^ (2 / 3 - ell) := by
    have h := hA δ hδ hδle hR W1hat hW hball s hs0
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hε0.le _))
  have hX3 : XnNorm Wt (k' + 1) η (H.ϖ (k' + 1) η) W2 ≤ Co3 * H.X (2 * P.k + 6) η W2 := by
    have h := hCo3 W2 hW2l
    rw [e3, e6] at h; exact h
  have hX30 : 0 ≤ XnNorm Wt (k' + 1) η (H.ϖ (k' + 1) η) W2 := Real.sqrt_nonneg _
  have hX10 : 0 ≤ XnNorm Wt (2 * P.k + 1) η (H.ϖ (2 * P.k + 1) η) W2 := Real.sqrt_nonneg _
  -- `(L_{E,s} − L_E)W₂` and the profile forcing
  set b2 := H.X k' η (H.LEs B' s W2 - H.LE W2) with hb2def
  set d2 := H.X k' η (B'.errorMacro s) with hd2def
  set b0 := H.X (2 * P.k) η (H.LEs B' s W2 - H.LE W2) with hb0def
  set d0 := H.X (2 * P.k) η (B'.errorMacro s) with hd0def
  have key : ∀ {c X M : ℝ}, 0 ≤ X → X ≤ M →
      c * B'.Rs s ^ (-B.r) * X ≤ |c| * ε * M := fun {c X M} hX hXM =>
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self c) hRpos) hX).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hRε1 (abs_nonneg _)) hXM hX
        (mul_nonneg (abs_nonneg _) hε0.le))
  have hb2 : b2 ≤ |Ce2| * Co3 * |CA| * ε := by
    have h := hCe2 B' hB s hs0 W2 hW2 (hA2.1.2.1 s).2
    rw [sub_self, zero_div, add_zero] at h
    refine h.trans ((key hX30 (hX3.trans (mul_le_mul_of_nonneg_left hA6 hCo30))).trans
      (le_of_eq (by ring)))
  have hb0 : b0 ≤ |Ce0| * Co1 * |CA| * ε := by
    have h := hCe0 B' hB s hs0 W2 hW2 (hA2.1.2.1 s).2
    rw [sub_self, zero_div, add_zero] at h
    refine h.trans ((key hX10 ((hCo1 W2 hW2l).trans (mul_le_mul_of_nonneg_left hA6 hCo10))).trans
      (le_of_eq (by ring)))
  have hd2 : d2 ≤ |Cr2| * ε := by
    have h := hCr2 B' hB s hs0
    rw [e2] at h
    exact h.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hRpos).trans
      (mul_le_mul_of_nonneg_left hRε1 (abs_nonneg _)))
  have hd0 : d0 ≤ |Cr0| * ε := by
    have h := hCr0 B' hB s hs0
    exact h.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hRpos).trans
      (mul_le_mul_of_nonneg_left hRε1 (abs_nonneg _)))
  have hb20 : 0 ≤ b2 := Real.sqrt_nonneg _
  have hd20 : 0 ≤ d2 := Real.sqrt_nonneg _
  have hb00 : 0 ≤ b0 := Real.sqrt_nonneg _
  have hd00 : 0 ≤ d0 := Real.sqrt_nonneg _
  have hBD : 2 * kappa * ((b2 + d2) * x2) + 2 * kappa * (H.ϖZ * ((b0 + d0) * x0)) ≤ KB * ε := by
    have h1 : (b2 + d2) * x2 ≤ (|Ce2| * Co3 * |CA| + |Cr2|) * ε := by
      calc (b2 + d2) * x2 ≤ (b2 + d2) * 1 := mul_le_mul_of_nonneg_left hx2le (by positivity)
        _ ≤ (|Ce2| * Co3 * |CA| * ε + |Cr2| * ε) := by rw [mul_one]; exact add_le_add hb2 hd2
        _ = _ := by ring
    have h0 : (b0 + d0) * x0 ≤ (|Ce0| * Co1 * |CA| + |Cr0|) * ε := by
      calc (b0 + d0) * x0 ≤ (b0 + d0) * 1 := mul_le_mul_of_nonneg_left hx0le (by positivity)
        _ ≤ (|Ce0| * Co1 * |CA| * ε + |Cr0| * ε) := by rw [mul_one]; exact add_le_add hb0 hd0
        _ = _ := by ring
    have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * kappa)
    have h0' := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ 2 * kappa * H.ϖZ)
    rw [hKB]
    have e : (2 * kappa * (|Ce2| * Co3 * |CA| + |Cr2|) +
        2 * kappa * H.ϖZ * (|Ce0| * Co1 * |CA| + |Cr0|)) * ε =
        2 * kappa * ((|Ce2| * Co3 * |CA| + |Cr2|) * ε) +
          2 * kappa * H.ϖZ * ((|Ce0| * Co1 * |CA| + |Cr0|) * ε) := by ring
    rw [e]
    have e' : 2 * kappa * (H.ϖZ * ((b0 + d0) * x0)) = 2 * kappa * H.ϖZ * ((b0 + d0) * x0) := by
      ring
    rw [e']
    linarith
  -- the cross terms (7.1a), (7.1b), (7.1d), (7.1c)
  set I2 := XnInner Wt k' η ϖ2 (W1 s) (B'.microForcing s (Fm s)) with hI2
  set I0 := XnInner Wt (2 * P.k) η ϖ0 (W1 s) (B'.microForcing s (Fm s)) with hI0
  set Z1 := B'.YkInner Wt s ν k' η (B'.projMicro s (freeTransport (B'.FM s (W1 s)))) (Fm s)
  set Z2 := B'.YkInner Wt s ν k' η (B'.projMicro s fun X V =>
    (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s (W1 s) X V) (Fm s)
  set Z3 := B'.YkInner Wt s ν k' η (B'.macroForcing s (B'.FM s W2)) (Fm s)
  have hx := hCx B' hB s hs0 (W1 s) hW1l (Fm s) hgl hmic
  have hy := hCd B' hB s hs0 (W1 s) hW1l (Fm s) hgl hmic
  have hz := hCl B' hB s hs0 W2 hW2l (Fm s) hgl hmic
  have hc := hCc B' hB s hs0 (W1 s) hW1l (Fm s) hgl hmic
  have hcross : 2 * (kappa * I2 - (Z1 + Z2)) ≤ (2 * (|Cx| + |Cd|)) * x2 * L := by
    have h1 : kappa * I2 - Z1 ≤ |Cx| * x2 * L :=
      (le_abs_self _).trans (hx.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) hx20) hL0))
    have h2 : -Z2 ≤ |Cd| * x2 * L :=
      (neg_le_abs _).trans (hy.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) hx20) hL0))
    linarith
  have hZ3 : -(2 * Z3) ≤ (2 * |Cl| * Co3 * |CA|) * ε ^ (2 / 3 - ell) * L := by
    have h1 : -Z3 ≤ |Cl| * L * (Co3 * (|CA| * ε ^ (2 / 3 - ell))) := by
      refine (neg_le_abs _).trans (hz.trans ?_)
      gcongr
      · exact le_abs_self _
      · exact hX3.trans (mul_le_mul_of_nonneg_left hA6' hCo30)
    have e : |Cl| * L * (Co3 * (|CA| * ε ^ (2 / 3 - ell))) =
        (|Cl| * Co3 * |CA|) * ε ^ (2 / 3 - ell) * L := by ring
    have e' : (2 * |Cl| * Co3 * |CA|) * ε ^ (2 / 3 - ell) * L =
        2 * ((|Cl| * Co3 * |CA|) * ε ^ (2 / 3 - ell) * L) := by ring
    rw [e] at h1; rw [e']
    linarith
  have hfin : B'.YkLamNormSq Q Wt s ν (2 * P.k + 1 + 1) η (Fm s) < ⊤ := by
    refine ENNReal.sum_lt_top.2 fun p _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    exact B'.YLamNormSq_lt_top_ml Q (B'.isPhaseRegular_Dab Wt hgl hs0 p.1 p.2) hs0
  have hLs := YkLamNorm_le_succ_bs B' Q Wt s hν0 hν1 (2 * P.k + 1) η hfin
  have hI0 : 2 * kappa * (H.ϖZ * I0) ≤ (2 * kappa * H.ϖZ * |Cc|) * x0 * L := by
    have hL1 : 0 ≤ B'.YkLamNorm Q Wt s ν (2 * P.k + 1) η (Fm s) :=
      B'.YkLamNorm_nonneg_ml Q Wt _ _ _ _ _
    have h1 : I0 ≤ |Cc| * L * x0 := by
      refine (le_abs_self _).trans (hc.trans ?_)
      have e : 2 * P.k + 1 + 1 = k' := by rw [hk']
      rw [e] at hLs
      calc Cc * B'.YkLamNorm Q Wt s ν (2 * P.k + 1) η (Fm s) * XnNorm Wt (2 * P.k) η ϖ0 (W1 s)
          ≤ |Cc| * B'.YkLamNorm Q Wt s ν (2 * P.k + 1) η (Fm s) * x0 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hL1) hx00
        _ ≤ |Cc| * L * x0 := by gcongr
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * kappa * H.ϖZ)
    have e : 2 * kappa * (H.ϖZ * I0) = 2 * kappa * H.ϖZ * I0 := by ring
    have e' : (2 * kappa * H.ϖZ * |Cc|) * x0 * L = 2 * kappa * H.ϖZ * (|Cc| * L * x0) := by ring
    rw [e, e']; exact h2
  -- Young
  have y1 := young_eps_half (C := 2 * (|Cx| + |Cd|)) (N := x2) (L := L)
      hu0 hε0
  have y3 := young_eps_half (C := 2 * |Cl| * Co3 * |CA|)
      (N := ε ^ (2 / 3 - ell)) (L := L) hu0 hε0
  have y0 := young_eps_half (C := 2 * kappa * H.ϖZ * |Cc|) (N := x0)
      (L := L) hu0 hε0
  have hN3 : (ε ^ (2 / 3 - ell)) ^ 2 ≤ 1 :=
    pow_le_one₀ (Real.rpow_nonneg hε0.le _)
      (Real.rpow_le_one hε0.le hε1 (by norm_num [ell]))
  have t1 : K1 * ε * x2 ^ 2 ≤ K1 * ε := by
    have := mul_le_mul_of_nonneg_left hx21 (by positivity : (0 : ℝ) ≤ K1 * ε); linarith
  have t3 : K3 * ε * (ε ^ (2 / 3 - ell)) ^ 2 ≤ K3 * ε := by
    have := mul_le_mul_of_nonneg_left hN3 (by positivity : (0 : ℝ) ≤ K3 * ε); linarith
  have t0 : K0 * ε * x0 ^ 2 ≤ K0 * ε := by
    have := mul_le_mul_of_nonneg_left hx01 (by positivity : (0 : ℝ) ≤ K0 * ε); linarith
  have eu : u / ε * L ^ 2 = u * (ε⁻¹ * L ^ 2) := by rw [div_eq_mul_inv]; ring
  rw [eu, ← hK1] at y1
  rw [eu, ← hK3] at y3
  rw [eu, ← hK0] at y0
  -- the rates
  have hlam : P.lam1 ≤ B.lamEta η := P.lam1_lt.le
  have hlam0 : 0 < P.lam1 := P.omega_pos.trans P.lam1_gt
  have hNl : -(4 * B.lamEta η) * Nl ^ 2 ≤ -(2 * P.lam1) * Nl ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hγ' : 5 * E.Cγ / 24 * (ε⁻¹ * L ^ 2) = 5 * u * (ε⁻¹ * L ^ 2) := by rw [hu]; ring
  rw [hγ'] at hDmle
  have hEL : H.energyLow B' s (W1 s) (Fm s) = kappa * Zs + Nl ^ 2 := rfl
  rw [hEL]
  have hS := mul_le_mul_of_nonneg_left hZle (by positivity : (0 : ℝ) ≤ 2 * kappa)
  have hL2 : 2 * u * (ε⁻¹ * L ^ 2) = 2 * u * (ε⁻¹ * L ^ 2) := rfl
  clear_value x2 x0 Nl L Zs I2 I0 Z1 Z2 Z3 b2 d2 b0 d0 ε
  linarith

end KineticTheory.Implosion
