import PDEResLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaLow.LowAux2
import PDEResLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaBar.BarMacro
import PDEResLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaBar.BarMicro
import PDEResLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaBar.BarNonlin

/-!
# Proposition 9.5: the common microscopic bound behind (9.58a) and (9.66)–(9.67)

Auxiliary file for `low_micro_bound_lw` (`LowMicro.lean`, `η = η_`) and `bar_micro_bound_bs`
(`BarMicroBound.lean`, `η = η̄`). BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang,
arXiv 2602.05981, §9.5.1, §9.5.3.

For a weight `η ∈ [η_, η̄]` at which Lemma 6.5's coercivity holds (`YCoerciveAt`),
`d/ds‖F̃_m‖²_{Y^{2k+2}_η} ≤ −4λ_η‖F̃_m‖²_{Y^{2k+2}_η} − 2⟨P_m[V·∇_X F̃_M], F̃_m⟩ −
2⟨P_m[(2d_M + d̃_M)F̃_M], F̃_m⟩ − (5C̄_γ/24)ε_s⁻¹‖F̃_m‖²_{Y^{2k+2}_{Λ,η}} + Cε_s`
(`F̃_M = F_M(W₁ + W₂)`, pairings in `Y^{2k+2}_η`), by Theorem 6.3 (6.8b) at `η` (micro-ness at `s`
only: `Lmic_estimate_loc'_bs`), the splitting along the micro equation (`bar_micro_split_bs`),
the nonlinear estimates (8.2) for `N(F̃_m, F̃_m)`, `N(F̃_M, F̃_m)` (`η₁ = η̄`, `η₂ = η`), (8.4a) for
`N(F̃_m, F̃_M)` (`η₁ = η`, `η₂ = η̄`), (8.4b) for `N(F̃_M, F̃_M)` (with
`‖F̃_M‖_{Y^{2k−2}_{η_}} ≲ ε_s^{2/3−ℓ}` and `‖F̃_M‖_{Y^{2k+2}_{η_}} ≲ ε_s^{1/2−ℓ}` from (9.45a),
(9.45b), (9.47a)), and (6.8e) for the error forcing.

* `Background.YkNorm_le_of_eta_le_mg`: `‖g‖_{Y^k_η}` is monotone in `η`;
* `micro_combine_mg`: the final bookkeeping (Young's inequality), over `ℝ`;
* `MacroStability.boot_norms_mg`: the bootstrap bounds as bounds on `W₁ + W₂` and `F̃_m`;
* `MacroStability.micro_bound_mg`: the bound.
-/

open MeasureTheory Real Set Finset Metric Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

/-- `‖g‖_{Y^k_η} ≤ ‖g‖_{Y^k_{η'}}` for `η ≤ η'`, `g` phase-regular at `η'` and `s ≥ 0`. -/
theorem Background.YkNorm_le_of_eta_le_mg (B' : Background) (Wt : SpatialWeight) {s : ℝ}
    (hs : 0 ≤ s) (ν : ℝ) (k : ℕ) {η η' : ℝ} (h : η ≤ η') {g : PhaseFn}
    (hg : IsPhaseRegular η' g) : B'.YkNorm Wt s ν k η g ≤ B'.YkNorm Wt s ν k η' g := by
  unfold Background.YkNorm Background.YkNormSq
  refine Real.sqrt_le_sqrt (ENNReal.toReal_mono ?_ ?_)
  · exact ENNReal.sum_ne_top.2 fun p _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (B'.YNormSq_Dab_lt_top_of_regular Wt hs hg p.1 p.2).ne
  · exact Finset.sum_le_sum fun p _ ↦ by gcongr; exact YNormSq_mono_lw h _

/-- **The final bookkeeping of the micro bound** (Young's inequality): from Theorem 6.3 along the
micro equation (`hL`, with `D = d/ds‖F̃_m‖²`, `N = ‖F̃_m‖`, `L = ‖F̃_m‖_Λ`), the smallness of the
three nonlinear pairings with an `F̃_m` factor (`hsmall`), the bound `hK` on `N(F̃_M, F̃_M)` and
the error forcing, and `N ≤ 1`:
`D ≤ −4λN² − 2Y₁ − 2Y₂ − (5c/24)ε⁻¹L² + (24K²/c + 2|C_m|)ε`. -/
theorem micro_combine_mg {c ε lam Cm K D Y1 Y2 N1 N2 N3 N4 Ye N L : ℝ} (hc : 0 < c)
    (hε : 0 < ε) (hN : N ^ 2 ≤ 1)
    (hL : -Y1 - Y2 + ε⁻¹ * (N1 + N2 + N3 + N4) - Ye ≥
      1 / 2 * D + (2 * lam - Cm * ε) * N ^ 2 + c / (6 * ε) * L ^ 2)
    (hsmall : |N1| + |N2| + |N3| ≤ c / 48 * L ^ 2) (hK : ε⁻¹ * |N4| + |Ye| ≤ K * L) :
    D ≤ -(4 * lam) * N ^ 2 - 2 * Y1 - 2 * Y2 - 5 * c / 24 * (ε⁻¹ * L ^ 2) +
      (24 * K ^ 2 / c + 2 * |Cm|) * ε := by
  have hε' := hε.ne'
  have hc' := hc.ne'
  have hεi : 0 ≤ ε⁻¹ := (inv_pos.2 hε).le
  have h1 : ε⁻¹ * (N1 + N2 + N3) ≤ ε⁻¹ * (c / 48 * L ^ 2) := mul_le_mul_of_nonneg_left
    (by linarith [le_abs_self N1, le_abs_self N2, le_abs_self N3]) hεi
  have h2 : ε⁻¹ * N4 ≤ ε⁻¹ * |N4| := mul_le_mul_of_nonneg_left (le_abs_self N4) hεi
  have h3 := young_eps_half (C := 2 * K) (N := 1) (L := L)
      (by positivity : 0 < c / 24) hε
  have e3 : (2 * K) ^ 2 / (4 * (c / 24)) * ε * 1 ^ 2 = 24 * K ^ 2 / c * ε := by
    field_simp; ring
  have e4 : c / 24 / ε * L ^ 2 = c / 24 * (ε⁻¹ * L ^ 2) := by rw [div_eq_mul_inv]; ring
  have e6 : c / (6 * ε) * L ^ 2 = c / 6 * (ε⁻¹ * L ^ 2) := by
    rw [div_mul_eq_mul_div, mul_comm 6 ε, ← div_div]; ring
  have hCm : Cm * ε * N ^ 2 ≤ |Cm| * ε := by
    have h := mul_le_mul_of_nonneg_left hN (mul_nonneg (abs_nonneg Cm) hε.le)
    have h' : Cm * ε * N ^ 2 ≤ |Cm| * ε * N ^ 2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) hε.le) (sq_nonneg _)
    linarith
  have hL2 : 0 ≤ c * (ε⁻¹ * L ^ 2) := mul_nonneg hc.le (mul_nonneg hεi (sq_nonneg _))
  linarith [neg_abs_le Ye]

namespace MacroStability

variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}

/-- **The bootstrap bounds as norm bounds** (BCGJVY (9.45), (9.47a)): under `BootAt` at `s ≥ 0`,
for `W = W₁ + W₂`: `‖W‖_{X^{2k+2}_{η_}} ≤ K_x ε_s^{1/2−ℓ}`, `‖W‖_{X^{2k}_{η_}} ≤ K₀ ε_s^{2/3−ℓ}`,
`‖W‖_{X^{2k+2}_{η̄}} ≤ δ^ℓ` and `‖F̃_m‖_{Y^{2k+2}_{η̄}} ≤ δ^ℓ`. -/
theorem boot_norms_mg (H : MacroStability B Q Wt P) :
    ∃ Kx K0 : ℝ, 0 ≤ Kx ∧ 0 ≤ K0 ∧ ∀ δ, 0 < δ → δ ≤ 1 → ∀ (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)),
      let B' := B.atScale Q δ hR
      ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1hat s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      ∀ (W1 : ℝ → MacroField) Fm s, 0 ≤ s → IsMacroRegular (etaBar B.r) (W1 s) →
      H.BootAt B' δ W1hat W1 Fm s →
      H.X (2 * P.k + 2) P.etaLow (W1 s + H.A2 W1hat s) ≤
          Kx * (B'.eps Q δ s) ^ (1 / 2 - ell) ∧
        H.X (2 * P.k) P.etaLow (W1 s + H.A2 W1hat s) ≤ K0 * (B'.eps Q δ s) ^ (2 / 3 - ell) ∧
        H.X (2 * P.k + 2) (etaBar B.r) (W1 s + H.A2 W1hat s) ≤ δ ^ ell ∧
        B'.YkNorm Wt s P.ν (2 * P.k + 2) (etaBar B.r) (Fm s) ≤ δ ^ ell := by
  set ηb := etaBar B.r with hηb
  set ηl := P.etaLow with hηl
  set k' := 2 * P.k + 2 with hk'
  have hηle : ηl ≤ ηb := etaLow_le_etaBar_bs P
  have hϖl0 : 0 < H.ϖ k' ηl := H.ϖ_pos _ _
  have e2 : 2 * (P.k + 1) = k' := by rw [hk']; ring
  have e6 : 2 * (P.k + 3) = 2 * P.k + 6 := by ring
  obtain ⟨CA, hA⟩ := fixedPoint_A2_bound_bs H
  obtain ⟨Cn, hCn0, hCn⟩ := XnNorm_even_le_bs Wt (P.k + 1) 2 ηl hϖl0.le
    (H.ϖ_pos (2 * P.k + 6) ηl)
  obtain ⟨Cz, hCz0, hCz⟩ := XnNorm_even_le_bs Wt P.k 3 ηl
    (H.ϖ_pos (2 * P.k) ηl).le (H.ϖ_pos (2 * P.k + 6) ηl)
  refine ⟨1 + Cn * |CA|, 1 + Cz * |CA|, by positivity, by positivity, ?_⟩
  intro δ hδ hδle hR
  dsimp only
  intro W1hat hW hball W1 Fm s hs0 hW1 hboot
  have hA6 := hA δ hδ hδle hR W1hat hW hball s hs0
  obtain ⟨hε0, hεδ, -, -⟩ := scale_facts_bs P hδ hδle hR hs0
  set B' := B.atScale Q δ hR with hB'
  set ε := B'.eps Q δ s with hεdef
  have hε1 : ε ≤ 1 := hεδ.trans hδle
  have hpow : ∀ {a b : ℝ}, a ≤ b → ε ^ b ≤ ε ^ a := fun hab ↦
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hab
  set W2 := H.A2 W1hat s with hW2def
  have hW2 : IsMacroRegular ηb W2 := ((H.A2_solves W1hat hW).1.2.1 s).1
  have hW1l : IsMacroRegular ηl (W1 s) := isMacroRegular_mono_bs hηle hW1
  have hW2l : IsMacroRegular ηl W2 := isMacroRegular_mono_bs hηle hW2
  set W := W1 s + W2 with hWdef
  obtain ⟨hb1, hb2, hb3⟩ := hboot
  set xb := H.X k' ηb W with hxb
  set Nb := B'.YkNorm Wt s P.ν k' ηb (Fm s) with hNb
  have hNb0 : 0 ≤ Nb := B'.YkNorm_nonneg_ml Wt _ _ _ _ _
  have hxb0 : 0 ≤ xb := Real.sqrt_nonneg _
  have hk1 : (1 : ℝ) ≤ kappa := by unfold kappa; norm_num
  have hk0 : (0 : ℝ) ≤ kappa := by unfold kappa; norm_num
  have hdl : 0 ≤ δ ^ ell := Real.rpow_nonneg hδ.le _
  have hd2 : δ ^ (2 * ell) = (δ ^ ell) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; ring_nf
  have hEb : kappa * xb ^ 2 + Nb ^ 2 ≤ δ ^ (2 * ell) := hb3
  have hNbd : Nb ≤ δ ^ ell := by
    have : Nb ^ 2 ≤ (δ ^ ell) ^ 2 := by
      rw [← hd2]
      have := mul_nonneg hk0 (sq_nonneg xb)
      linarith
    exact (pow_le_pow_iff_left₀ hNb0 hdl two_ne_zero).1 this
  have hxbd : xb ≤ δ ^ ell := by
    have : xb ^ 2 ≤ (δ ^ ell) ^ 2 := by
      rw [← hd2]
      have h1 := mul_le_mul_of_nonneg_right hk1 (sq_nonneg xb)
      have h2 := sq_nonneg Nb
      linarith
    exact (pow_le_pow_iff_left₀ hxb0 hdl two_ne_zero).1 this
  -- `‖W₁‖_{X^{2k+2}_{η_}} ≤ ε^{1/2−ℓ}` from `E_{k+1,η_} ≤ ε^{1−2ℓ}`
  have hX1 : H.X k' ηl (W1 s) ≤ ε ^ (1 / 2 - ell) := by
    have hZ0 : 0 ≤ XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (W1 s) (W1 s) :=
      XnInner_self_nonneg_bs Wt _ _ (H.ϖ_pos _ _).le _
    have hZd : H.ZNormSq (W1 s) = H.X k' ηl (W1 s) ^ 2 +
        H.ϖZ * XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (W1 s) (W1 s) := by
      rw [H.X_sq_bs k' ηl (W1 s)]; rfl
    have hEl : kappa * H.ZNormSq (W1 s) + B'.YkNorm Wt s P.ν k' ηl (Fm s) ^ 2 ≤
        ε ^ (1 - 2 * ell) := hb1
    have hZ : H.X k' ηl (W1 s) ^ 2 ≤ ε ^ (1 - 2 * ell) := by
      rw [hZd, mul_add] at hEl
      have h1 := mul_le_mul_of_nonneg_right hk1 (sq_nonneg (H.X k' ηl (W1 s)))
      have h2 := mul_nonneg hk0 (mul_nonneg H.ϖZ_pos.le hZ0)
      linarith [sq_nonneg (B'.YkNorm Wt s P.ν k' ηl (Fm s))]
    have hX0 : 0 ≤ H.X k' ηl (W1 s) := Real.sqrt_nonneg _
    have e : ε ^ (1 - 2 * ell) = (ε ^ (1 / 2 - ell)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; ring_nf
    rw [e] at hZ
    exact (pow_le_pow_iff_left₀ hX0 (Real.rpow_nonneg hε0.le _) two_ne_zero).1 hZ
  have hA6' : H.X (2 * P.k + 6) ηl W2 ≤ |CA| * ε ^ (2 / 3 - ell) :=
    hA6.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hε0.le _))
  have hXl : H.X k' ηl W ≤ (1 + Cn * |CA|) * ε ^ (1 / 2 - ell) := by
    have h1 : H.X k' ηl W ≤ H.X k' ηl (W1 s) + H.X k' ηl W2 := by
      have := XnNorm_add_le_bs Wt (P.k + 1) ηl hϖl0.le hW1l hW2l
      rw [e2] at this; exact this
    have h2 : H.X k' ηl W2 ≤ Cn * H.X (2 * P.k + 6) ηl W2 := by
      have := hCn W2 hW2l
      rw [e2, e6] at this; exact this
    have h3 : H.X (2 * P.k + 6) ηl W2 ≤ |CA| * ε ^ (1 / 2 - ell) :=
      hA6'.trans (mul_le_mul_of_nonneg_left (hpow (by norm_num [ell])) (abs_nonneg _))
    calc H.X k' ηl W ≤ ε ^ (1 / 2 - ell) + Cn * (|CA| * ε ^ (1 / 2 - ell)) :=
          h1.trans (add_le_add hX1 (h2.trans (mul_le_mul_of_nonneg_left h3 hCn0)))
      _ = _ := by ring
  -- `‖W‖_{X^{2k}_{η_}} ≲ ε^{2/3−ℓ}`
  have hx0 : H.X (2 * P.k) ηl (W1 s) ≤ ε ^ (2 / 3 - ell) := by
    have hx00 : 0 ≤ H.X (2 * P.k) ηl (W1 s) := Real.sqrt_nonneg _
    have e : ε ^ (4 / 3 : ℝ) = (ε ^ (2 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; ring_nf
    have h := hb2
    rw [e] at h
    exact ((pow_le_pow_iff_left₀ hx00 (Real.rpow_nonneg hε0.le _) two_ne_zero).1 h).trans
      (hpow (by norm_num [ell]))
  have hX0W : H.X (2 * P.k) ηl W ≤ (1 + Cz * |CA|) * ε ^ (2 / 3 - ell) := by
    have h1 := XnNorm_add_le_bs Wt P.k ηl (H.ϖ_pos (2 * P.k) ηl).le hW1l hW2l
    have h2 : H.X (2 * P.k) ηl W2 ≤ Cz * H.X (2 * P.k + 6) ηl W2 := by
      have := hCz W2 hW2l
      rw [e6] at this; exact this
    calc H.X (2 * P.k) ηl W ≤ ε ^ (2 / 3 - ell) + Cz * (|CA| * ε ^ (2 / 3 - ell)) :=
          h1.trans (add_le_add hx0 (h2.trans (mul_le_mul_of_nonneg_left hA6' hCz0)))
      _ = _ := by ring
  exact ⟨hXl, hX0W, hxbd, hNbd⟩

/-- Bound of `YF4` by `ε ^ (2 / 3 - ell)` (step in the proof of `micro_bound_mg`). -/
private theorem micro_bound_mg_hYF4 {H : MacroStability B Q Wt P} {ηl : ℝ} (hηl_def : ηl = P.etaLow)
    {k' : ℕ} (hk'_def : k' = 2 * P.k + 2) {ν : ℝ} (hν_def : ν = P.ν) (e4 : 2 * (P.k - 1) = k' - 4)
    (e4' : 2 * (P.k - 1 + 1) = 2 * P.k) {CF4 : ℝ} (hCF40 : 0 ≤ CF4)
    (hCF4 : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → ∀ (W : MacroField),
    IsMacroRegular ηl W → B'.YkNorm Wt s P.ν (k' - 4) ηl (B'.FM s W) ≤ CF4 * XnNorm Wt (k' - 4) ηl
    (H.ϖ (k' - 4) ηl) W) {Cn4 : ℝ} (hCn40 : 0 ≤ Cn4)
    (hCn4 : ∀ (W : MacroField), IsMacroRegular ηl W → XnNorm Wt (2 * (P.k - 1)) ηl (H.ϖ (2 * (P.k -
    1)) ηl) W ≤ Cn4 * XnNorm Wt (2 * (P.k - 1 + 1)) ηl (H.ϖ (2 * P.k) ηl) W) {K0 δ : ℝ}
    (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)) {B' : Background} (hB'_def : B' = B.atScale Q δ hR)
    (W1hat W1 : ℝ → MacroField) {s : ℝ} (hB : B.Sibling B') (hs0 : 0 ≤ s) {ε : ℝ}
    (hε_def : ε = B'.eps Q δ s) {W2 : MacroField} (hW2_def : W2 = H.A2 W1hat s) {W : MacroField}
    (hW_def : W = W1 s + W2) (hX0W : H.X (2 * P.k) ηl W ≤ K0 * ε ^ (2 / 3 - ell))
    (hWl : IsMacroRegular ηl (W1 s + W2)) {FMW : Vel 3 → Vel 3 → ℝ} (hFMW_def : FMW = B'.FM s W)
    {YF4 : ℝ} (hYF4_def : YF4 = B'.YkNorm Wt s ν (k' - 4) ηl FMW) :
    YF4 ≤ CF4 * Cn4 * K0 * ε ^ (2 / 3 - ell) := by
  subst hYF4_def hFMW_def hW_def hW2_def hε_def hB'_def hν_def hk'_def hηl_def
  set ηl : ℝ := P.etaLow with hηl_def
  set k' : ℕ := 2 * P.k + 2 with hk'_def
  set ν : ℝ := P.ν with hν_def
  set B' : Background := B.atScale Q δ hR with hB'_def
  set ε : ℝ := B'.eps Q δ s with hε_def
  set W2 : MacroField := H.A2 W1hat s with hW2_def
  set W : MacroField := W1 s + W2 with hW_def
  set FMW : Vel 3 → Vel 3 → ℝ := B'.FM s W with hFMW_def
  set YF4 : ℝ := B'.YkNorm Wt s ν (k' - 4) ηl FMW with hYF4_def
  have h1 := hCF4 B' hB s hs0 W hWl
  have h2 := hCn4 W hWl
  rw [e4, e4'] at h2
  calc YF4 ≤ CF4 * XnNorm Wt (k' - 4) ηl (H.ϖ (k' - 4) ηl) W := h1
    _ ≤ CF4 * (Cn4 * H.X (2 * P.k) ηl W) := by
        gcongr
        rw [← e4]; rw [← e4] at h2; exact h2
    _ ≤ CF4 * (Cn4 * (K0 * ε ^ (2 / 3 - ell))) := by gcongr
    _ = _ := by ring

/-- Bound of the third nonlinear term `N3` by `δ ^ ell * Lb ^ 2` (step in the proof of
`micro_bound_mg`). -/
private theorem micro_bound_mg_i3 (H : MacroStability B Q Wt P) {η ηb : ℝ}
    (hηb_def : ηb = etaBar B.r) {k' : ℕ} (hk'_def : k' = 2 * P.k + 2) {ν : ℝ} (hν_def : ν = P.ν)
    {C1 : ℝ}
    (hC1 : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → ∀ (f g h : PhaseFn),
    IsPhaseRegular ηb f → IsPhaseRegular η g → IsPhaseRegular η h → |B'.YkInner Wt s ν k' η
    (B'.nonlinColl Q s f g) h| ≤ C1 * B'.YkNorm Wt s ν (max k' 22) ηb f * B'.YkLamNorm Q Wt s ν k' η
    g * B'.YkLamNorm Q Wt s ν k' η h) {CF δ : ℝ} (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)) {B' : Background}
    (hB'_def : B' = B.atScale Q δ hR) (W1hat W1 : ℝ → MacroField) {Fm : ℝ → PhaseFn} {s : ℝ}
    (hB : B.Sibling B') (hs0 : 0 ≤ s) (hgη : IsPhaseRegular η (Fm s)) {W2 : MacroField}
    (hW2_def : W2 = H.A2 W1hat s) {W : MacroField} (hW_def : W = W1 s + W2)
    {FMW : Vel 3 → Vel 3 → ℝ} (hFMW_def : FMW = B'.FM s W) (hFMr : IsPhaseRegular ηb FMW) {Lb : ℝ}
    (hLb_def : Lb = B'.YkLamNorm Q Wt s ν k' η (Fm s)) (hLb0 : 0 ≤ Lb) {N3 : ℝ}
    (hN3_def : N3 = B'.YkInner Wt s ν k' η (B'.nonlinColl Q s FMW (Fm s)) (Fm s))
    (hmax : max k' 22 = k') {YF : ℝ} (hYF_def : YF = B'.YkNorm Wt s ν k' ηb FMW) (hYF0 : 0 ≤ YF)
    (hYFd : YF ≤ CF * δ ^ ell) : |N3| ≤ |C1| * CF * δ ^ ell * Lb ^ 2 := by
  subst hYF_def hN3_def hLb_def hFMW_def hW_def hW2_def hB'_def hν_def hk'_def hηb_def
  set ηb : ℝ := etaBar B.r with hηb_def
  set k' : ℕ := 2 * P.k + 2 with hk'_def
  set ν : ℝ := P.ν with hν_def
  set B' : Background := B.atScale Q δ hR with hB'_def
  set W2 : MacroField := H.A2 W1hat s with hW2_def
  set W : MacroField := W1 s + W2 with hW_def
  set FMW : Vel 3 → Vel 3 → ℝ := B'.FM s W with hFMW_def
  set Lb : ℝ := B'.YkLamNorm Q Wt s ν k' η (Fm s) with hLb_def
  set N3 : ℝ := B'.YkInner Wt s ν k' η (B'.nonlinColl Q s FMW (Fm s)) (Fm s) with hN3_def
  set YF : ℝ := B'.YkNorm Wt s ν k' ηb FMW with hYF_def
  have h := hC1 B' hB s hs0 FMW (Fm s) (Fm s) hFMr hgη hgη
  rw [hmax] at h
  calc |N3| ≤ C1 * YF * Lb * Lb := h
    _ ≤ |C1| * YF * Lb * Lb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) hYF0) hLb0) hLb0
    _ = (|C1| * Lb ^ 2) * YF := by ring
    _ ≤ (|C1| * Lb ^ 2) * (CF * δ ^ ell) :=
        mul_le_mul_of_nonneg_left hYFd (mul_nonneg (abs_nonneg _) (sq_nonneg _))
    _ = _ := by ring

/-- Bound of the fourth nonlinear term `N4` by `ε * (b * Lb)` (step in the proof of
`micro_bound_mg`). -/
private theorem micro_bound_mg_hN4 {E : B.CollisionYEstimates Q Wt} (H : MacroStability B Q Wt P)
    {η ηl : ℝ} (hηl_def : ηl = P.etaLow) (hEta : E.etaLow = P.etaLow) {k' : ℕ}
    (hk'_def : k' = 2 * P.k + 2) {ν : ℝ} (hν_def : ν = P.ν) {C4 : ℝ}
    (hC4 : ∀ (B' : Background), B.Sibling B' → ∀ (s : ℝ), 0 ≤ s → ∀ (f g h : PhaseFn),
    IsPhaseRegular E.etaLow f → IsPhaseRegular E.etaLow g → IsPhaseRegular η h → B'.projMacro s g =
    g → |B'.YkInner Wt s ν k' η (B'.nonlinColl Q s f g) h| ≤ C4 * (B'.YkNorm Wt s ν (k' - 4)
    E.etaLow f * B'.YkNorm Wt s ν k' E.etaLow g + B'.YkNorm Wt s ν k' E.etaLow f * B'.YkNorm Wt s ν
    (k' - 4) E.etaLow g) * B'.YkLamNorm Q Wt s ν k' η h) {CFl CF4 Cn4 Kx K0 b : ℝ}
    (hb : b = 2 * |C4| * (CF4 * Cn4 * K0) * (CFl * Kx)) {δ : ℝ} (hR : 1 ≤ δ ^ (-ellR Q.γ B.r))
    {B' : Background} (hB'_def : B' = B.atScale Q δ hR) (W1hat W1 : ℝ → MacroField)
    {Fm : ℝ → PhaseFn} {s : ℝ} (hB : B.Sibling B') (hs0 : 0 ≤ s) {ε : ℝ} (hε_def : ε = B'.eps Q δ s)
    (hgη : IsPhaseRegular η (Fm s)) {W2 : MacroField} (hW2_def : W2 = H.A2 W1hat s) {W : MacroField}
    (hW_def : W = W1 s + W2) {FMW : Vel 3 → Vel 3 → ℝ} (hFMW_def : FMW = B'.FM s W)
    (hFMl : IsPhaseRegular ηl FMW) (hmac : B'.projMacro s FMW = FMW) {Lb : ℝ}
    (hLb_def : Lb = B'.YkLamNorm Q Wt s ν k' η (Fm s)) (hLb0 : 0 ≤ Lb) {N4 : ℝ}
    (hN4_def : N4 = B'.YkInner Wt s ν k' η (B'.nonlinColl Q s FMW FMW) (Fm s)) {YFl : ℝ}
    (hYFl_def : YFl = B'.YkNorm Wt s ν k' ηl FMW) {YF4 : ℝ}
    (hYF4_def : YF4 = B'.YkNorm Wt s ν (k' - 4) ηl FMW) (hYFl0 : 0 ≤ YFl) (hYF40 : 0 ≤ YF4)
    (hp : YF4 * YFl ≤ CF4 * Cn4 * K0 * (CFl * Kx) * ε) : |N4| ≤ ε * (b * Lb) := by
  subst hYF4_def hYFl_def hN4_def hLb_def hFMW_def hW_def hW2_def hε_def hB'_def hb hν_def hk'_def
      hηl_def
  set ηl : ℝ := P.etaLow with hηl_def
  set k' : ℕ := 2 * P.k + 2 with hk'_def
  set ν : ℝ := P.ν with hν_def
  set b : ℝ := 2 * |C4| * (CF4 * Cn4 * K0) * (CFl * Kx) with hb
  set B' : Background := B.atScale Q δ hR with hB'_def
  set ε : ℝ := B'.eps Q δ s with hε_def
  set W2 : MacroField := H.A2 W1hat s with hW2_def
  set W : MacroField := W1 s + W2 with hW_def
  set FMW : Vel 3 → Vel 3 → ℝ := B'.FM s W with hFMW_def
  set Lb : ℝ := B'.YkLamNorm Q Wt s ν k' η (Fm s) with hLb_def
  set N4 : ℝ := B'.YkInner Wt s ν k' η (B'.nonlinColl Q s FMW FMW) (Fm s) with hN4_def
  set YFl : ℝ := B'.YkNorm Wt s ν k' ηl FMW with hYFl_def
  set YF4 : ℝ := B'.YkNorm Wt s ν (k' - 4) ηl FMW with hYF4_def
  have hFMe : IsPhaseRegular E.etaLow FMW := by rw [hEta]; exact hFMl
  have h := hC4 B' hB s hs0 FMW FMW (Fm s) hFMe hFMe hgη hmac
  rw [hEta] at h
  calc |N4| ≤ C4 * (YF4 * YFl + YFl * YF4) * Lb := h
    _ = C4 * (2 * (YF4 * YFl)) * Lb := by ring
    _ ≤ |C4| * (2 * (YF4 * YFl)) * Lb := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _)
          (mul_nonneg zero_le_two (mul_nonneg hYF40 hYFl0))) hLb0
    _ ≤ |C4| * (2 * (CF4 * Cn4 * K0 * (CFl * Kx) * ε)) * Lb := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) hLb0
    _ = ε * (b * Lb) := by rw [hb]; ring

/-- **The common micro bound** (BCGJVY §9.5.1 and §9.5.3, `I_{L,m,1}`, `I_{N,η}`, `I_{E,m,η}`) at
a weight `η ∈ [η_, η̄]` with Lemma 6.5's coercivity `hY`: under the hypotheses of
`boot_low_deriv_bs` / `boot_bar_deriv_bs`,
`d/ds‖F̃_m‖²_{Y^{2k+2}_η} ≤ −4λ_η‖F̃_m‖²_{Y^{2k+2}_η} − 2⟨P_m[V·∇_X F̃_M], F̃_m⟩ −
2⟨P_m[(2d_M + d̃_M)F̃_M], F̃_m⟩ − (5C̄_γ/24)ε_s⁻¹‖F̃_m‖²_{Y^{2k+2}_{Λ,η}} + Cε_s`
(pairings in `Y^{2k+2}_η`, `F̃_M = F_M(W₁ + W₂)`). -/
theorem micro_bound_mg (hQ : TransportAdmissible Q B.r) (E : B.CollisionYEstimates Q Wt)
    (H : MacroStability B Q Wt P) (hEta : E.etaLow = P.etaLow) {η : ℝ} (hηl : P.etaLow ≤ η)
    (hηb : η ≤ etaBar B.r) (hY : B.YCoerciveAt Q Wt E.Cγ P.ν (2 * P.k + 2) η)
    (hk22 : 22 ≤ 2 * P.k + 2) (hgain : Q.gain ≤ 6) :
    ∃ δ₁ C : ℝ, 0 < δ₁ ∧ 0 ≤ C ∧ ∀ δ, 0 < δ → δ < δ₁ →
      ∀ (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)),
      let B' := B.atScale Q δ hR
      ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1hat s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      ∀ (T : ℝ) W1 Fm, H.IsSystemOn B' δ W1hat W1 Fm T → ∀ s ∈ Ioo 0 T,
      H.BootAt B' δ W1hat W1 Fm s →
      ∃ D, HasDerivAt (fun τ ↦ B'.YkNorm Wt τ P.ν (2 * P.k + 2) η (Fm τ) ^ 2) D s ∧
        D ≤ -(4 * B.lamEta η) * B'.YkNorm Wt s P.ν (2 * P.k + 2) η (Fm s) ^ 2 -
            2 * B'.YkInner Wt s P.ν (2 * P.k + 2) η
              (B'.projMicro s (freeTransport (B'.FM s (W1 s + H.A2 W1hat s)))) (Fm s) -
            2 * B'.YkInner Wt s P.ν (2 * P.k + 2) η (B'.projMicro s fun X V ↦
              (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s (W1 s + H.A2 W1hat s) X V)
              (Fm s) -
            5 * E.Cγ / 24 * ((B'.eps Q δ s)⁻¹ *
              B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) η (Fm s) ^ 2) +
            C * B'.eps Q δ s := by
  set ηb := etaBar B.r with hηbdef
  set ηl := P.etaLow with hηldef
  set k' := 2 * P.k + 2 with hk'
  set ν := P.ν with hνdef
  have hν0 := P.ν_pos
  have hν1 := P.ν_le_one
  have hηle : ηl ≤ ηb := etaLow_le_etaBar_bs P
  have hk10 : 10 ≤ P.k := by omega
  have hk'e : Even k' := ⟨P.k + 1, by rw [hk']; ring⟩
  have hk4e : Even (k' - 4) := ⟨P.k - 1, by rw [hk']; omega⟩
  have e4 : 2 * (P.k - 1) = k' - 4 := by rw [hk']; omega
  have e4' : 2 * (P.k - 1 + 1) = 2 * P.k := by omega
  have hCγ := E.Cγ_pos
  -- the constants
  obtain ⟨Cm, hCm⟩ := B.Lmic_estimate_loc'_bs Q Wt hQ hgain hCγ hν0 hν1 k' hY
  obtain ⟨Ce, hCe⟩ := B.error_estimate Q Wt hQ B.r_lt_three_halves k' hηb ν hν0.le hν1
  have memb : ηb ∈ Icc E.etaLow ηb := ⟨E.etaLow_lt.le, le_rfl⟩
  have mem : η ∈ Icc E.etaLow ηb := ⟨hEta ▸ hηl, hηb⟩
  obtain ⟨C1, hC1⟩ := E.nonlinear ν hν0 hν1 k' η ηb η mem memb mem (by rw [add_comm])
  obtain ⟨C3, hC3⟩ := E.nonlinear_macro ν hν0 hν1 k' η η ηb hk22 mem mem memb le_rfl
  obtain ⟨C4, hC4⟩ := E.nonlinear_macro' ν hν0 hν1 k' η hk22 mem
  obtain ⟨CF, hCF0, hCF⟩ := Background.CrossAux.YkNorm_FM_le_even B Wt hν0 hk'e ηb
    (H.ϖ k' ηb) (H.ϖ_pos _ _)
  obtain ⟨CFl, hCFl0, hCFl⟩ := Background.CrossAux.YkNorm_FM_le_even B Wt hν0 hk'e ηl
    (H.ϖ k' ηl) (H.ϖ_pos _ _)
  obtain ⟨CF4, hCF40, hCF4⟩ := Background.CrossAux.YkNorm_FM_le_even B Wt hν0 hk4e ηl
    (H.ϖ (k' - 4) ηl) (H.ϖ_pos _ _)
  obtain ⟨Cn4, hCn40, hCn4⟩ := XnNorm_even_le_bs Wt (P.k - 1) 1 ηl
    (H.ϖ_pos (2 * (P.k - 1)) ηl).le (H.ϖ_pos (2 * P.k) ηl)
  obtain ⟨Kx, K0, hKx0, hK00, hbn⟩ := boot_norms_mg H
  set b := 2 * |C4| * (CF4 * Cn4 * K0) * (CFl * Kx) with hb
  set KN := |C1| + (|C1| + |C3|) * CF with hKN
  obtain ⟨d1, hd1, hd1'⟩ := exists_small_rpow_bs (A := 12 * KN / E.Cγ) (p := ell)
    (by positivity) (by norm_num [ell])
  refine ⟨min d1 1, 24 * (b + |Ce|) ^ 2 / E.Cγ + 2 * |Cm|, lt_min hd1 one_pos,
    by positivity, ?_⟩
  intro δ hδ hδ1 hR B' W1hat hW hball T W1 Fm hsys s hs hboot
  have hδd : δ < d1 := lt_of_lt_of_le hδ1 (min_le_left _ _)
  have hδle : δ ≤ 1 := (lt_of_lt_of_le hδ1 (min_le_right _ _)).le
  have hB : B.Sibling B' := ⟨rfl, rfl⟩
  have hs0 : 0 ≤ s := hs.1.le
  have hW1 : IsMacroRegular ηb (W1 s) := (hsys.1.2.1 s).1
  obtain ⟨hε0, hεδ, -, -⟩ := scale_facts_bs P hδ hδle hR hs0
  set ε := B'.eps Q δ s with hεdef
  have hε1 : ε ≤ 1 := hεδ.trans hδle
  obtain ⟨hXl, hX0W, hxbd, hNbd⟩ : H.X k' ηl (W1 s + H.A2 W1hat s) ≤ Kx * ε ^ (1 / 2 - ell) ∧
      H.X (2 * P.k) ηl (W1 s + H.A2 W1hat s) ≤ K0 * ε ^ (2 / 3 - ell) ∧
      H.X k' ηb (W1 s + H.A2 W1hat s) ≤ δ ^ ell ∧ B'.YkNorm Wt s ν k' ηb (Fm s) ≤ δ ^ ell :=
    hbn δ hδ hδle hR W1hat hW hball W1 Fm s hs0 hW1 hboot
  -- the data at `s`
  have hFm : IsRegularFamily ηb Fm := hsys.2.1
  have hFmη : IsRegularFamily η Fm := hFm.mono_bs hηb
  have hg : IsPhaseRegular ηb (Fm s) := hFm.isPhaseRegular s
  have hgη : IsPhaseRegular η (Fm s) := hFmη.isPhaseRegular s
  have hmic : B'.projMicro s (Fm s) = Fm s := (hsys.2.2.1 s ⟨hs0, hs.2⟩).1
  set W2 := H.A2 W1hat s with hW2def
  have hW2 : IsMacroRegular ηb W2 := ((H.A2_solves W1hat hW).1.2.1 s).1
  have hWs : IsMacroRegular ηb (W1 s + W2) := Background.isMacroRegular_add_bs hW1 hW2
  have hWl : IsMacroRegular ηl (W1 s + W2) := isMacroRegular_mono_bs hηle hWs
  have hWη : IsMacroRegular η (W1 s + W2) := isMacroRegular_mono_bs hηb hWs
  set W := W1 s + W2 with hWdef
  set FMW := B'.FM s W with hFMW
  have hFMr : IsPhaseRegular ηb FMW := (B'.isRegularFamily_FM_rf hWs).isPhaseRegular s
  have hFMl : IsPhaseRegular ηl FMW := (B'.isRegularFamily_FM_rf hWl).isPhaseRegular s
  have hmac : B'.projMacro s FMW = FMW := B'.projMacro_FM_bs s W
  -- the nonlinear pieces
  have hsl : ∀ X, IsSchwartzFn (fun V ↦ √(B'.M1 s X V) * Fm s X V) :=
    B'.isSchwartzFn_sqrtM1_mul_of_phaseRegular_bs Wt hg hs0
  have hslM : ∀ X, IsSchwartzFn (fun V ↦ √(B'.M1 s X V) * FMW X V) := fun X ↦
    B'.isSchwartzFn_sqrtM1_mul s X (B'.isSchwartzFn_FM_rm s W X)
  have ylin : ∀ {f g : PhaseFn}, IsPhaseRegular ηb f → IsPhaseRegular ηb g →
      Background.YLin B' Wt s η (B'.nonlinColl Q s f g) := fun hf hg' ↦
    have h := Background.nonlinColl_ylin_bs Q Wt hs0 hf hg'
    ⟨h.1, fun a b ↦ lt_of_le_of_lt (YNormSq_mono_lw hηb _) (h.2 a b)⟩
  have hsplit := bar_micro_split_bs Q Wt hB hs0 ν k' hηb hgη hWη (hsys.2.2.2.1 s hs).2
    ⟨ylin hg hg, ylin hg hFMr, ylin hFMr hg, ylin hFMr hFMr⟩
    (B'.nonlinColl_add_add_bs Q s hsl hslM)
  -- Theorem 6.3 at `η`
  have hL := hCm B' hB δ hδ Fm hFmη s hs.1 hmic hε1
  rw [hsplit] at hL
  refine ⟨_, hasDerivAt_YkNorm_sq_bs B' Wt hFmη hs.1 hν0 k', ?_⟩
  set Nb := B'.YkNorm Wt s ν k' ηb (Fm s) with hNb
  set Lb := B'.YkLamNorm Q Wt s ν k' η (Fm s) with hLb
  have hNb0 : 0 ≤ Nb := B'.YkNorm_nonneg_ml Wt _ _ _ _ _
  have hLb0 : 0 ≤ Lb := B'.YkLamNorm_nonneg_ml Q Wt _ _ _ _ _
  set N1 := B'.YkInner Wt s ν k' η (B'.nonlinColl Q s (Fm s) (Fm s)) (Fm s)
  set N2 := B'.YkInner Wt s ν k' η (B'.nonlinColl Q s (Fm s) FMW) (Fm s)
  set N3 := B'.YkInner Wt s ν k' η (B'.nonlinColl Q s FMW (Fm s)) (Fm s)
  set N4 := B'.YkInner Wt s ν k' η (B'.nonlinColl Q s FMW FMW) (Fm s)
  set Ye := B'.YkInner Wt s ν k' η (B'.errorForcing s) (Fm s)
  -- `‖F̃_m‖_{Y_η} ≤ 1`
  have hN : B'.YkNorm Wt s ν k' η (Fm s) ^ 2 ≤ 1 := pow_le_one₀
    (B'.YkNorm_nonneg_ml Wt _ _ _ _ _) ((B'.YkNorm_le_of_eta_le_mg Wt hs0 ν k' hηb hg).trans
      (hNbd.trans (Real.rpow_le_one hδ.le hδle (by norm_num [ell]))))
  -- the nonlinear bounds
  have hmax : max k' 22 = k' := max_eq_left hk22
  set YF := B'.YkNorm Wt s ν k' ηb FMW with hYFdef
  set YFl := B'.YkNorm Wt s ν k' ηl FMW with hYFldef
  set YF4 := B'.YkNorm Wt s ν (k' - 4) ηl FMW with hYF4def
  have hYF0 : 0 ≤ YF := B'.YkNorm_nonneg_ml Wt _ _ _ _ _
  have hYFl0 : 0 ≤ YFl := B'.YkNorm_nonneg_ml Wt _ _ _ _ _
  have hYF40 : 0 ≤ YF4 := B'.YkNorm_nonneg_ml Wt _ _ _ _ _
  have hYFd : YF ≤ CF * δ ^ ell :=
    (hCF B' hB s hs0 W hWs).trans (mul_le_mul_of_nonneg_left hxbd hCF0)
  have hYFl : YFl ≤ CFl * Kx * ε ^ (1 / 2 - ell) := by
    rw [mul_assoc]
    exact (hCFl B' hB s hs0 W hWl).trans (mul_le_mul_of_nonneg_left hXl hCFl0)
  have hYF4 : YF4 ≤ CF4 * Cn4 * K0 * ε ^ (2 / 3 - ell) := micro_bound_mg_hYF4 rfl rfl rfl e4 e4'
      hCF40 hCF4 hCn40 hCn4 hR rfl W1hat W1 hB hs0 rfl rfl rfl hX0W hWl rfl rfl
  -- (i) the three pairings with an `F̃_m` factor are small
  have hKNd : KN * δ ^ ell ≤ E.Cγ / 48 := by
    have h := hd1' δ hδ hδd
    have e : KN * δ ^ ell = E.Cγ / 12 * (12 * KN / E.Cγ * δ ^ ell) := by field_simp
    rw [e]
    have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ E.Cγ / 12)
    linarith
  have hC10 := abs_nonneg C1
  have hC30 := abs_nonneg C3
  have i1 : |N1| ≤ |C1| * δ ^ ell * Lb ^ 2 := by
    have h := hC1 B' hB s hs0 (Fm s) (Fm s) (Fm s) hg hgη hgη
    rw [hmax] at h
    calc |N1| ≤ C1 * Nb * Lb * Lb := h
      _ ≤ |C1| * Nb * Lb * Lb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) hNb0) hLb0) hLb0
      _ = (|C1| * Lb ^ 2) * Nb := by ring
      _ ≤ (|C1| * Lb ^ 2) * δ ^ ell :=
          mul_le_mul_of_nonneg_left hNbd (mul_nonneg (abs_nonneg _) (sq_nonneg _))
      _ = _ := by ring
  have i3 : |N3| ≤ |C1| * CF * δ ^ ell * Lb ^ 2 := micro_bound_mg_i3 H rfl rfl rfl hC1 hR rfl W1hat
      W1 hB hs0 hgη rfl rfl rfl hFMr rfl hLb0 rfl hmax rfl hYF0 hYFd
  have i2 : |N2| ≤ |C3| * CF * δ ^ ell * Lb ^ 2 := by
    calc |N2| ≤ C3 * Lb * YF * Lb := hC3 B' hB s hs0 (Fm s) FMW (Fm s) hgη hFMr hgη hmac
      _ ≤ |C3| * Lb * YF * Lb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) hLb0) hYF0) hLb0
      _ = (|C3| * Lb ^ 2) * YF := by ring
      _ ≤ (|C3| * Lb ^ 2) * (CF * δ ^ ell) :=
          mul_le_mul_of_nonneg_left hYFd (mul_nonneg (abs_nonneg _) (sq_nonneg _))
      _ = _ := by ring
  have hsmall : |N1| + |N2| + |N3| ≤ E.Cγ / 48 * Lb ^ 2 := by
    have e : KN * δ ^ ell * Lb ^ 2 = |C1| * δ ^ ell * Lb ^ 2 + |C3| * CF * δ ^ ell * Lb ^ 2 +
        |C1| * CF * δ ^ ell * Lb ^ 2 := by rw [hKN]; ring
    have h2 : KN * δ ^ ell * Lb ^ 2 ≤ E.Cγ / 48 * Lb ^ 2 :=
      mul_le_mul_of_nonneg_right hKNd (sq_nonneg _)
    linarith
  -- (ii) the macro–macro term and the error forcing
  have hεε : ε ^ (2 / 3 - ell) * ε ^ (1 / 2 - ell) ≤ ε := by
    rw [← Real.rpow_add hε0]
    calc ε ^ (2 / 3 - ell + (1 / 2 - ell)) ≤ ε ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num [ell])
      _ = ε := Real.rpow_one ε
  have hp : YF4 * YFl ≤ CF4 * Cn4 * K0 * (CFl * Kx) * ε := by
    calc YF4 * YFl ≤ (CF4 * Cn4 * K0 * ε ^ (2 / 3 - ell)) * (CFl * Kx * ε ^ (1 / 2 - ell)) :=
          mul_le_mul hYF4 hYFl hYFl0 (mul_nonneg (by positivity) (Real.rpow_nonneg hε0.le _))
      _ = CF4 * Cn4 * K0 * (CFl * Kx) * (ε ^ (2 / 3 - ell) * ε ^ (1 / 2 - ell)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hεε (by positivity)
  have hN4 : |N4| ≤ ε * (b * Lb) := micro_bound_mg_hN4 H rfl hEta rfl rfl hC4 hb hR rfl W1hat W1 hB
      hs0 rfl hgη rfl rfl rfl hFMl hmac rfl hLb0 rfl rfl rfl hYFl0 hYF40 hp
  have hK : ε⁻¹ * |N4| + |Ye| ≤ (b + |Ce|) * Lb := by
    have h1 : ε⁻¹ * |N4| ≤ b * Lb := by
      calc ε⁻¹ * |N4| ≤ ε⁻¹ * (ε * (b * Lb)) :=
            mul_le_mul_of_nonneg_left hN4 (inv_pos.2 hε0).le
        _ = b * Lb := inv_mul_cancel_left₀ hε0.ne' _
    have h2 : |Ye| ≤ |Ce| * Lb := (hCe B' hB s hs0 (Fm s) hgη).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) hLb0)
    linarith
  exact micro_combine_mg hCγ hε0 hN hL hsmall hK

end MacroStability

end KineticTheory.Implosion
