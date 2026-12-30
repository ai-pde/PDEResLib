import PDEResLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaLow.Prop95Low
import PDEResLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaBar.Prop95Bar

/-!
# Proposition 9.5: the bootstrap (BCGJVY §9.5)

Part of `KineticTheory/Implosion/Bootstrap/All.lean`. The proof of Proposition 9.5 on `[0, T)`
(`prop95_on_bs`, used as `fixedPoint_invariant_on` in `FixedPoint.lean`) from three pointwise
differential inequalities. Split 2026-11-17 into:

* `Prop95Base.lean`: the sibling at scale `δ` (`atScale`), `R₀ ≥ R₀₁` for small `δ`, the `W₂`
  bound (9.47a), generic and scalar lemmas, continuity of the energies, `BootAt`;
* `Prop95Low.lean`: `boot_low_deriv_bs` ((9.58a), proved, W14-C25);
* `Prop95Bar.lean`: `boot_bar_deriv_bs` ((9.66)–(9.68), proved, W14-C23; it uses (8.4b), the field
  `nonlinear_macro'`);
* here: `boot_mix_deriv_bs` ((9.61a), proved, from `MacroStability.mix_deriv_core_bs` in
  `Prop95Aux.lean`, with the regularity of `L_{E,s}` derived from `macro_identity` in
  `LEsRegular.lean`), the initial bounds (9.48), (9.63) (`boot_initial_bs`), and the continuity
  argument (`prop95_on_bs`).
-/

open MeasureTheory Real Set Finset Metric Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion


variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}

/-! ### The `X^{2k}_{η_}` differential inequality (BCGJVY §9.5.2) -/

/-- **The `X^{2k}_{η_}` differential inequality** (BCGJVY (9.61a)): under the hypotheses
of `boot_low_deriv_bs`, `d/ds ‖W₁‖²_{X^{2k}_{η_}} ≤ −2λ₁‖W₁‖²_{X^{2k}_{η_}} +
C(ε_s² + ‖F̃_m‖_{Y^{2k+2}_{Λ,η_}})‖W₁‖_{X^{2k}_{η_}}`.

Route (§9.5.2): `hasDerivAt_XnInner_even` and the `W₁` equation; `coercive_low` ((4.18) in
`X^{2k}_{η_}`, rate `λ₁`); (7.1c) for `(I₁, I₂, −I₂)(F̃_m)` (with `‖·‖_{Y^{2k+1}_Λ} ≤
‖·‖_{Y^{2k+2}_Λ}`, `ν ≤ 1`); `error` with (9.47a) and `R_s^{−r} ≤ ε_s²` for `(L_{E,s} − L_E)W₂`;
(A.6) for the profile error. The nestedness `‖W₂‖_{X^{2k+1}_{η_}} ≲ ‖W₂‖_{X^{2k+6}_{η_}}`
(`XnNorm_odd_le_bs`), the bilinearity of `⟨·,·⟩_{X^{2k}}` and the regularity of `L_{E,s}W₁`,
`L_{E,s}W₂` (`MacroStability.LEs_isMacroRegular_bs`, from `macro_identity`) and of `L_E W₂`
(from `A2_solves`) are in `Prop95Aux.lean`, `LEsRegular.lean`. `R_s^{−r} = ε_s^{1/ω} ≤ ε_s²` uses
`ω < 1/7` (from the window (9.6)). -/
theorem boot_mix_deriv_bs (hQ : TransportAdmissible Q B.r) (E : B.CollisionYEstimates Q Wt)
    (H : MacroStability B Q Wt P) (hEta : E.etaLow = P.etaLow) (hν : P.NuAdmissible Wt E.Cγ)
    (hk22 : 22 ≤ 2 * P.k + 2) (hgain : Q.gain ≤ 6) :
    ∃ δ₁ C : ℝ, 0 < δ₁ ∧ 0 ≤ C ∧ ∀ δ, 0 < δ → δ < δ₁ → ∀ (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)),
      let B' := B.atScale Q δ hR
      ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1hat s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      ∀ (T : ℝ) W1 Fm, H.IsSystemOn B' δ W1hat W1 Fm T → ∀ s ∈ Ioo 0 T,
      H.BootAt B' δ W1hat W1 Fm s →
      ∃ D, HasDerivAt (fun τ ↦ H.X (2 * P.k) P.etaLow (W1 τ) ^ 2) D s ∧
        D ≤ -(2 * P.lam1) * H.X (2 * P.k) P.etaLow (W1 s) ^ 2 +
          C * ((B'.eps Q δ s) ^ 2 + B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) P.etaLow (Fm s)) *
            H.X (2 * P.k) P.etaLow (W1 s) := by
  have _ := hEta; have _ := hν; have _ := hk22; have _ := hgain
  obtain ⟨δ0, hδ0, hR01⟩ := H.exists_delta_R01
  obtain ⟨CA, hA⟩ := fixedPoint_A2_bound_bs H
  have hηl := MacroStability.etaLow_le_etaBar_bs P
  obtain ⟨Ce, hCe⟩ := H.error P.k P.etaLow ⟨le_rfl, hηl⟩
  obtain ⟨Cn, hCn0, hCn⟩ := XnNorm_odd_le_bs Wt P.k P.etaLow
    (H.ϖ_pos (2 * P.k + 1) P.etaLow).le (H.ϖ_pos (2 * P.k + 6) P.etaLow)
  obtain ⟨Cr, hCr⟩ := B.XnNorm_error_le Wt P.k hηl (H.ϖ (2 * P.k) P.etaLow)
    B.r_lt_three_halves
  obtain ⟨Cc, hCc⟩ := B.cross_macro_loss Q Wt hQ (2 * P.k) (even_two_mul _) hηl P.ν
    (H.ϖ (2 * P.k) P.etaLow) P.ν_pos P.ν_le_one (H.ϖ_pos _ _).le
  set w := omega Q.γ B.r with hwdef
  have hw0 : 0 < w := P.omega_pos
  have hr0 : 0 < B.r := by linarith [B.P.one_lt_r]
  have hw7 : w < 1 / 7 := by
    have h1 := P.etaLow_gt; have h2 := P.etaLow_lt
    have : 4 * w * B.r < (1 + w) * B.r / 2 := h1.trans h2
    nlinarith
  refine ⟨min δ0 1, 2 * (|Ce| * Cn * |CA| + |Cr| + |Cc|), lt_min hδ0 one_pos, by positivity, ?_⟩
  intro δ hδ hδ1 hR B' W1hat hW hball T W1 Fm hsys s hs _
  have hδ0' : δ < δ0 := lt_of_lt_of_le hδ1 (min_le_left _ _)
  have hδle : δ ≤ 1 := (lt_of_lt_of_le hδ1 (min_le_right _ _)).le
  have hB : B.Sibling B' := ⟨rfl, rfl⟩
  have hR01' : H.R01 ≤ B'.R0 := hR01 δ hδ hδ0'
  have hs0 : 0 ≤ s := hs.1.le
  obtain ⟨hder, hle⟩ := H.mix_deriv_core_bs hQ hB hR01' hW hsys hs
  refine ⟨_, hder, ?_⟩
  -- notation
  set η := P.etaLow
  set ε := B'.eps Q δ s with hεdef
  have heps : ε = δ * exp (-(w * s)) := rfl
  have hε0 : 0 < ε := by rw [heps]; positivity
  have hε1 : ε ≤ 1 := by
    rw [heps]
    exact (mul_le_of_le_one_right hδ.le (exp_le_one_iff.2 (by nlinarith))).trans hδle
  set x := H.X (2 * P.k) η (W1 s) with hxdef
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  set L := B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) η (Fm s) with hLdef
  have hL0 : 0 ≤ L := B'.YkLamNorm_nonneg_ml Q Wt _ _ _ _ _
  -- `R_s^{−r} = ε_s^{1/ω}`, so `R_s^{−r} ≤ ε_s²` and `R_s^{−r} ε_s^{2/3−ℓ} ≤ ε_s²`
  have hRs : B'.Rs s = ε ^ (-ellR Q.γ B.r) := by
    change δ ^ (-ellR Q.γ B.r) * Real.exp (s / B.r) = _
    rw [heps]; exact Rs_eq_eps_rpow hδ.le hw0.ne' s
  have hRr : B'.Rs s ^ (-B.r) = ε ^ (1 / w) := by
    rw [hRs, ← Real.rpow_mul hε0.le]
    congr 1
    unfold ellR; rw [← hwdef]; field_simp
  have hw1 : 4 / 3 + ell ≤ 1 / w := by
    rw [le_div_iff₀ hw0, show ell = 1 / 10000 from rfl]; nlinarith
  have hpow : ∀ {a b : ℝ}, a ≤ b → ε ^ b ≤ ε ^ a := fun hab ↦
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hab
  have hε2 : ε ^ (2 : ℝ) = ε ^ 2 := by norm_cast
  have hRs1 : B'.Rs s ^ (-B.r) ≤ ε ^ 2 := by
    have hw2 : (2 : ℝ) ≤ 1 / w := by rw [le_div_iff₀ hw0]; linarith
    rw [hRr, ← hε2]; exact hpow hw2
  have hRs2 : B'.Rs s ^ (-B.r) * ε ^ (2 / 3 - ell) ≤ ε ^ 2 := by
    rw [hRr, ← Real.rpow_add hε0, ← hε2]
    exact hpow (by linarith)
  -- the bound on `(L_{E,s} − L_E)W₂`
  have hA2 := H.A2_solves W1hat hW
  set W2 := H.A2 W1hat s
  have hW2 : IsMacroRegular (etaBar B.r) W2 := (hA2.1.2.1 s).1
  have hW2l : IsMacroRegular η W2 := isMacroRegular_mono_bs hηl hW2
  have hB1 := hCe B' hB s hs0 W2 hW2 (hA2.1.2.1 s).2
  rw [sub_self, zero_div, add_zero] at hB1
  have hodd := hCn W2 hW2l
  have hA6 : H.X (2 * P.k + 6) η W2 ≤ CA * ε ^ (2 / 3 - ell) :=
    hA δ hδ hδle hR W1hat hW hball s hs0
  have hX6 : XnNorm Wt (2 * P.k + 6) η (H.ϖ (2 * P.k + 6) η) W2 ≤ |CA| * ε ^ (2 / 3 - ell) :=
    hA6.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hRpos : 0 ≤ B'.Rs s ^ (-B.r) := Real.rpow_nonneg (B'.Rs_pos s).le _
  have hodd0 : 0 ≤ XnNorm Wt (2 * P.k + 1) η (H.ϖ (2 * P.k + 1) η) W2 := Real.sqrt_nonneg _
  have hXB : H.X (2 * P.k) η (H.LEs B' s W2 - H.LE W2) ≤ |Ce| * Cn * |CA| * ε ^ 2 := by
    calc H.X (2 * P.k) η (H.LEs B' s W2 - H.LE W2)
        ≤ Ce * B'.Rs s ^ (-B.r) * XnNorm Wt (2 * P.k + 1) η (H.ϖ (2 * P.k + 1) η) W2 := hB1
      _ ≤ |Ce| * (B'.Rs s ^ (-B.r) * XnNorm Wt (2 * P.k + 1) η (H.ϖ (2 * P.k + 1) η) W2) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hRpos)
            hodd0
      _ ≤ |Ce| * (B'.Rs s ^ (-B.r) * (Cn * (|CA| * ε ^ (2 / 3 - ell)))) := by
          gcongr
          exact hodd.trans (mul_le_mul_of_nonneg_left hX6 hCn0)
      _ = |Ce| * Cn * |CA| * (B'.Rs s ^ (-B.r) * ε ^ (2 / 3 - ell)) := by ring
      _ ≤ |Ce| * Cn * |CA| * ε ^ 2 := by gcongr
  -- the profile forcing
  have hXD : H.X (2 * P.k) η (B'.errorMacro s) ≤ |Cr| * ε ^ 2 := by
    have h := hCr B' hB s hs0
    calc H.X (2 * P.k) η (B'.errorMacro s) ≤ Cr * B'.Rs s ^ (-B.r) := h
      _ ≤ |Cr| * B'.Rs s ^ (-B.r) := mul_le_mul_of_nonneg_right (le_abs_self _) hRpos
      _ ≤ |Cr| * ε ^ 2 := by gcongr
  -- the micro forcing (7.1c)
  have hrr : B'.r = B.r := rfl
  have hFm : IsRegularFamily (etaBar B.r) Fm := hsys.2.1
  have hFms : IsPhaseRegular η (Fm s) := isPhaseRegular_mono_bs hηl (hFm.isPhaseRegular s)
  have hmic := (hsys.2.2.1 s ⟨hs0, hs.2⟩).1
  have hW1l : IsMacroRegular η (W1 s) := isMacroRegular_mono_bs hηl (hsys.1.2.1 s).1
  have hC1 := hCc B' hB s hs0 (W1 s) hW1l (Fm s) hFms hmic
  have hfin : B'.YkLamNormSq Q Wt s P.ν (2 * P.k + 1 + 1) η (Fm s) < ⊤ := by
    refine ENNReal.sum_lt_top.2 fun p _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    exact B'.YLamNormSq_lt_top_ml Q (B'.isPhaseRegular_Dab Wt hFms hs0 p.1 p.2) hs0
  have hLs := YkLamNorm_le_succ_bs B' Q Wt s P.ν_pos P.ν_le_one (2 * P.k + 1) η hfin.ne
  have hCf : XnInner Wt (2 * P.k) η (H.ϖ (2 * P.k) η) (W1 s) (B'.microForcing s (Fm s)) ≤
      |Cc| * L * x := by
    have hL1 : 0 ≤ B'.YkLamNorm Q Wt s P.ν (2 * P.k + 1) η (Fm s) :=
      B'.YkLamNorm_nonneg_ml Q Wt _ _ _ _ _
    refine (le_abs_self _).trans (hC1.trans ?_)
    have e : 2 * P.k + 1 + 1 = 2 * P.k + 2 := by ring
    rw [e] at hLs
    calc Cc * B'.YkLamNorm Q Wt s P.ν (2 * P.k + 1) η (Fm s) * XnNorm Wt (2 * P.k) η
          (H.ϖ (2 * P.k) η) (W1 s)
        ≤ |Cc| * B'.YkLamNorm Q Wt s P.ν (2 * P.k + 1) η (Fm s) * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hL1) hx0
      _ ≤ |Cc| * L * x := by gcongr
  -- combine
  have hXBD := add_le_add hXB hXD
  have hprod := mul_le_mul_of_nonneg_right hXBD hx0
  have hε2' : 0 ≤ ε ^ 2 := sq_nonneg _
  have ha0 : 0 ≤ |Ce| * Cn * |CA| + |Cr| := by positivity
  have p1 : 0 ≤ (|Ce| * Cn * |CA| + |Cr|) * L * x := by positivity
  have p2 : 0 ≤ |Cc| * ε ^ 2 * x := by positivity
  have e1 : (|Ce| * Cn * |CA| * ε ^ 2 + |Cr| * ε ^ 2) * x =
      (|Ce| * Cn * |CA| + |Cr|) * ε ^ 2 * x := by ring
  have e2 : 2 * (|Ce| * Cn * |CA| + |Cr| + |Cc|) * (ε ^ 2 + L) * x =
      2 * ((|Ce| * Cn * |CA| + |Cr|) * ε ^ 2 * x) + 2 * (|Cc| * L * x) +
        2 * ((|Ce| * Cn * |CA| + |Cr|) * L * x) + 2 * (|Cc| * ε ^ 2 * x) := by ring
  rw [e1] at hprod
  rw [e2]
  linarith

/-! ### The initial bounds and the continuity argument -/

/-- **The initial bounds** (BCGJVY (9.48), (9.63)): from (9.10) (`InitialSmall`) and
`A2_initial`, `E_{k+1,η_}(0) ≤ C₀δ`, `‖W₁(0)‖²_{X^{2k}_{η_}} ≤ δ^{4/3+2ℓ}` and
`E_{k+1,η̄}(W₁(0) + W₂(0), F̃_m(0)) ≤ C_I δ^{4ℓ}`. -/
theorem boot_initial_bs (H : MacroStability B Q Wt P) :
    ∃ C₀ CI : ℝ, 0 ≤ C₀ ∧ 0 ≤ CI ∧ ∀ δ, 0 < δ → δ ≤ 1 → ∀ B' : Background,
      ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1hat s) ≤
        (δ * Real.exp (-(omega Q.γ B.r * s))) ^ (2 / 3 : ℝ)) →
      ∀ W1in Fmin, IsMacroRegular (etaBar B.r) W1in → H.InitialSmall B' δ W1in Fmin →
        H.energyLow B' 0 W1in Fmin ≤ C₀ * δ ∧
        H.X (2 * P.k) P.etaLow W1in ^ 2 ≤ δ ^ (4 / 3 + 2 * ell) ∧
        H.energyBar B' 0 (W1in + H.A2 W1hat 0) Fmin ≤ CI * δ ^ (4 * ell) := by
  obtain ⟨CA, hCA⟩ := H.A2_initial (2 * P.k + 2)
  have hk : kappa = 5 / 3 := rfl
  have hϖZ := H.ϖZ_pos
  refine ⟨kappa * (1 + H.ϖZ), 2 * kappa * (1 + CA ^ 2), by rw [hk]; positivity,
    by rw [hk]; positivity, ?_⟩
  intro δ hδ hδ1 B' W1hat hW hball W1in Fmin hreg ⟨h1, h2, h3⟩
  have hsq : ∀ {p : ℝ}, (δ ^ p) ^ 2 = δ ^ (2 * p) := fun {p} ↦ by
    rw [← Real.rpow_mul_natCast hδ.le, mul_comm]; norm_num
  have hx2 : 0 ≤ H.X (2 * P.k + 2) P.etaLow W1in := Real.sqrt_nonneg _
  have hy : 0 ≤ B'.YkNorm Wt 0 P.ν (2 * P.k + 2) P.etaLow Fmin := B'.YkNorm_nonneg_ml Wt _ _ _ _ _
  have hx0 : 0 ≤ H.X (2 * P.k) P.etaLow W1in := Real.sqrt_nonneg _
  have hx0sq : H.X (2 * P.k) P.etaLow W1in ^ 2 ≤ δ ^ (4 / 3 + 2 * ell) := by
    have := pow_le_pow_left₀ hx0 h3.le 2
    rw [hsq, show 2 * (2 / 3 + ell) = 4 / 3 + 2 * ell by ring] at this
    exact this
  have hδ43 : δ ^ (4 / 3 + 2 * ell) ≤ δ := by
    calc _ ≤ δ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num [ell])
      _ = δ := Real.rpow_one δ
  refine ⟨?_, hx0sq, ?_⟩
  · have hEL : H.energyLow B' 0 W1in Fmin = kappa * (H.X (2 * P.k + 2) P.etaLow W1in ^ 2 +
        H.ϖZ * H.X (2 * P.k) P.etaLow W1in ^ 2) +
          B'.YkNorm Wt 0 P.ν (2 * P.k + 2) P.etaLow Fmin ^ 2 := by
      rw [H.X_sq_bs, H.X_sq_bs]; rfl
    rw [hEL]
    have hs := pow_le_pow_left₀ (add_nonneg hx2 hy) h1.le 2
    rw [hsq, show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hs
    have h0 := mul_le_mul_of_nonneg_left (hx0sq.trans hδ43) hϖZ.le
    rw [hk] at *
    nlinarith
  · have hA2reg : IsMacroRegular (etaBar B.r) (H.A2 W1hat 0) := ((H.A2_solves W1hat hW).1.2.1 0).1
    have htri : H.X (2 * P.k + 2) (etaBar B.r) (W1in + H.A2 W1hat 0) ≤
        H.X (2 * P.k + 2) (etaBar B.r) W1in + H.X (2 * P.k + 2) (etaBar B.r) (H.A2 W1hat 0) :=
      XnNorm_add_le_bs Wt (P.k + 1) (etaBar B.r) (H.ϖ_pos (2 * P.k + 2) (etaBar B.r)).le hreg
        hA2reg
    have hb := hCA δ hδ hδ1 W1hat hW hball
    have hb' : H.X (2 * P.k + 2) (etaBar B.r) (H.A2 W1hat 0) ≤ CA * δ ^ (2 / 3 : ℝ) := hb
    set a := H.X (2 * P.k + 2) (etaBar B.r) W1in
    set b := H.X (2 * P.k + 2) (etaBar B.r) (H.A2 W1hat 0)
    set z := H.X (2 * P.k + 2) (etaBar B.r) (W1in + H.A2 W1hat 0)
    set yb := B'.YkNorm Wt 0 P.ν (2 * P.k + 2) (etaBar B.r) Fmin
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have hz0 : 0 ≤ z := Real.sqrt_nonneg _
    have hyb : 0 ≤ yb := B'.YkNorm_nonneg_ml Wt _ _ _ _ _
    have hz2 : z ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have hb2 : b ^ 2 ≤ CA ^ 2 * δ ^ (4 / 3 : ℝ) := by
      have := pow_le_pow_left₀ hb0 hb' 2
      rw [mul_pow, hsq, show (2 : ℝ) * (2 / 3) = 4 / 3 by norm_num] at this
      exact this
    have hay := pow_le_pow_left₀ (add_nonneg ha0 hyb) h2.le 2
    rw [hsq, show 2 * (2 * ell) = 4 * ell by ring] at hay
    have h43 : δ ^ (4 / 3 : ℝ) ≤ δ ^ (4 * ell) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num [ell])
    have hEB : H.energyBar B' 0 (W1in + H.A2 W1hat 0) Fmin = kappa * z ^ 2 + yb ^ 2 := rfl
    rw [hEB, hk]
    have hCA2 : CA ^ 2 * δ ^ (4 / 3 : ℝ) ≤ CA ^ 2 * δ ^ (4 * ell) :=
      mul_le_mul_of_nonneg_left h43 (sq_nonneg _)
    nlinarith [mul_nonneg ha0 hyb]

/-- The two forcing terms of (9.67): `ε_s^{1/2} ≤ δ^{1/2}e^{−ρs}` and
`R_s^{−r+1} ≤ δ^{ℓ_r(r−1)}e^{−ρs}` for `R₀ = δ^{−ℓ_r}`, `ρ ≤ min(ω/2, (r − 1)/r)`, `s ≥ 0`. -/
theorem boot_forcing_le_bs {δ w r l ρ s : ℝ} (hδ : 0 < δ) (hr : r ≠ 0) (hs : 0 ≤ s)
    (hρw : ρ ≤ w / 2) (hρr : ρ ≤ (r - 1) / r) :
    (δ * exp (-(w * s))) ^ (1 / 2 : ℝ) ≤ δ ^ (1 / 2 : ℝ) * exp (-(ρ * s)) ∧
      (δ ^ (-l) * exp (s / r)) ^ (-r + 1) ≤ δ ^ (l * (r - 1)) * exp (-(ρ * s)) := by
  constructor
  · rw [Real.mul_rpow hδ.le (exp_pos _).le, ← Real.exp_mul]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    nlinarith
  · rw [Real.mul_rpow (by positivity) (exp_pos _).le, ← Real.exp_mul, ← Real.rpow_mul hδ.le]
    have e : -l * (-r + 1) = l * (r - 1) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    have : s / r * (-r + 1) = -((r - 1) / r * s) := by field_simp; ring
    rw [this]
    nlinarith

/-- The initial value of the energy at `η̄` plus the forcing contribution `B₀ / ρ` is at most
`(3/8) δ^{2ℓ}` (step in the proof of `prop95_on_bs`). -/
private theorem prop95_on_bs_hEBfin {H : MacroStability B Q Wt P} {CB CI w : ℝ}
    (hw_def : w = omega Q.γ B.r) {ρ : ℝ} (hρ_def : ρ = min (w / 2) ((B.r - 1) / B.r)) {l : ℝ}
    (hl_def : l = ellR Q.γ B.r) {p : ℝ} (hp_def : p = l * (B.r - 1)) {d3 : ℝ}
    (hd3' : ∀ (δ : ℝ), 0 < δ → δ < d3 → 2 * CI * δ ^ (2 * ell) ≤ 1 / 4) {d4 : ℝ}
    (hd4' : ∀ (δ : ℝ), 0 < δ → δ < d4 → 2 * (CB / ρ) * δ ^ (1 / 2 - 2 * ell) ≤ 1 / 4) {d5 : ℝ}
    (hd5' : ∀ (δ : ℝ), 0 < δ → δ < d5 → 2 * (CB / ρ) * δ ^ p ≤ 1 / 4) {δ : ℝ} (hδ : 0 < δ)
    (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)) {B' : Background} (hB'_def : B' = B.atScale Q δ hR)
    {W1hat W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} (hd3'' : δ < d3) (hd4'' : δ < d4)
    (hd5'' : δ < d5) {EB : ℝ → ℝ}
    (hEB_def : EB = fun τ ↦ H.energyBar B' τ (W1 τ + H.A2 W1hat τ) (Fm τ))
    (hEB0 : H.energyBar B' 0 (W1 0 + H.A2 W1hat 0) (Fm 0) ≤ CI * δ ^ (4 * ell)) {B₀ : ℝ}
    (hB₀ : B₀ = CB * (δ ^ (1 / 2 : ℝ) + δ ^ (2 * ell + p))) : EB 0 + B₀ / ρ ≤ 3 / 8 * δ ^ (2 * ell)
    := by
  subst hB₀ hEB_def hB'_def hp_def hl_def hρ_def hw_def
  set w : ℝ := omega Q.γ B.r with hw_def
  set ρ : ℝ := min (w / 2) ((B.r - 1) / B.r) with hρ_def
  set l : ℝ := ellR Q.γ B.r with hl_def
  set p : ℝ := l * (B.r - 1) with hp_def
  set B' : Background := B.atScale Q δ hR with hB'_def
  set EB : ℝ → ℝ := fun τ ↦ H.energyBar B' τ (W1 τ + H.A2 W1hat τ) (Fm τ) with hEB_def
  set B₀ : ℝ := CB * (δ ^ (1 / 2 : ℝ) + δ ^ (2 * ell + p)) with hB₀
  have h3 := hd3' δ hδ hd3''
  have h4 := hd4' δ hδ hd4''
  have h5 := hd5' δ hδ hd5''
  have e1 : δ ^ (4 * ell) = δ ^ (2 * ell) * δ ^ (2 * ell) := by
    rw [← Real.rpow_add hδ]; ring_nf
  have e2 : δ ^ (1 / 2 : ℝ) = δ ^ (1 / 2 - 2 * ell) * δ ^ (2 * ell) := by
    rw [← Real.rpow_add hδ]; ring_nf
  have e3 : δ ^ (2 * ell + p) = δ ^ p * δ ^ (2 * ell) := by
    rw [← Real.rpow_add hδ]; ring_nf
  have hd := Real.rpow_pos_of_pos hδ (2 * ell)
  have hB0e : B₀ / ρ = (CB / ρ * δ ^ (1 / 2 - 2 * ell) + CB / ρ * δ ^ p) * δ ^ (2 * ell) := by
    rw [hB₀, e2, e3]; ring
  rw [hB0e]
  have hEB0' : EB 0 ≤ CI * δ ^ (2 * ell) * δ ^ (2 * ell) := by
    rw [mul_assoc, ← e1]; exact hEB0
  have i1 : CI * δ ^ (2 * ell) * δ ^ (2 * ell) ≤ 1 / 8 * δ ^ (2 * ell) :=
    mul_le_mul_of_nonneg_right (by linarith) hd.le
  have i2 : (CB / ρ * δ ^ (1 / 2 - 2 * ell) + CB / ρ * δ ^ p) * δ ^ (2 * ell) ≤
      (1 / 8 + 1 / 8) * δ ^ (2 * ell) := mul_le_mul_of_nonneg_right (by linarith) hd.le
  linarith

/-- The initial value of the energy at `η_low`, with the weighted macroscopic norm, is at most
`(C₀ + 1) δ` (step in the proof of `prop95_on_bs`). -/
private theorem prop95_on_bs_hinit' {H : MacroStability B Q Wt P} {C₀ a : ℝ}
    (hadef : a = 1 / 3 + 2 * ell) {δ : ℝ} (hδ : 0 < δ) (hR : 1 ≤ δ ^ (-ellR Q.γ B.r))
    {B' : Background} (hB'_def : B' = B.atScale Q δ hR) {W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn}
    {EL : ℝ → ℝ} (hEL_def : EL = fun τ ↦ H.energyLow B' τ (W1 τ) (Fm τ)) {x : ℝ → ℝ}
    (hx_def : x = fun τ ↦ H.X (2 * P.k) P.etaLow (W1 τ))
    (hEL0 : H.energyLow B' 0 (W1 0) (Fm 0) ≤ C₀ * δ)
    (hx0 : H.X (2 * P.k) P.etaLow (W1 0) ^ 2 ≤ δ ^ (4 / 3 + 2 * ell)) :
    EL 0 + δ ^ (-a) * x 0 ^ 2 ≤ (C₀ + 1) * δ := by
  subst hx_def hEL_def hB'_def hadef
  set a : ℝ := 1 / 3 + 2 * ell with hadef
  set B' : Background := B.atScale Q δ hR with hB'_def
  set EL : ℝ → ℝ := fun τ ↦ H.energyLow B' τ (W1 τ) (Fm τ) with hEL_def
  set x : ℝ → ℝ := fun τ ↦ H.X (2 * P.k) P.etaLow (W1 τ) with hx_def
  have e : δ ^ (-a) * δ ^ (4 / 3 + 2 * ell) = δ := by
    rw [← Real.rpow_add hδ, hadef, show -(1 / 3 + 2 * ell) + (4 / 3 + 2 * ell) = 1 by ring,
      Real.rpow_one]
  have h0 : EL 0 ≤ C₀ * δ := hEL0
  have hx0' : x 0 ^ 2 ≤ δ ^ (4 / 3 + 2 * ell) := hx0
  have := mul_le_mul_of_nonneg_left hx0' (Real.rpow_pos_of_pos hδ (-a)).le
  rw [e] at this
  linarith

/-- The bootstrap quantity `f` is continuous on `[0, t]` (step in the proof of `prop95_on_bs`). -/
private theorem prop95_on_bs_hfc {H : MacroStability B Q Wt P} {δ : ℝ} (hδ : 0 < δ)
    (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)) {B' : Background} (hB'_def : B' = B.atScale Q δ hR)
    {W1hat W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} (hεpos : ∀ τ, 0 < B'.eps Q δ τ) {EL : ℝ → ℝ}
    (hEL_def : EL = fun τ ↦ H.energyLow B' τ (W1 τ) (Fm τ)) {x : ℝ → ℝ}
    (hx_def : x = fun τ ↦ H.X (2 * P.k) P.etaLow (W1 τ)) {EB : ℝ → ℝ}
    (hEB_def : EB = fun τ ↦ H.energyBar B' τ (W1 τ + H.A2 W1hat τ) (Fm τ))
    (hcEL : ContinuousOn (fun τ ↦ H.energyLow B' τ (W1 τ) (Fm τ)) (Set.Ici 0))
    (hcx : Continuous fun τ ↦ H.X (2 * P.k) P.etaLow (W1 τ))
    (hcEB : ContinuousOn (fun τ ↦ H.energyBar B' τ (W1 τ + H.A2 W1hat τ) (Fm τ)) (Set.Ici 0))
    {f : ℝ → ℝ}
    (hf_def : f = fun τ ↦ max (max (EL τ / B'.eps Q δ τ ^ (1 - 2 * ell)) (x τ ^ 2 / B'.eps Q δ τ ^
    (4 / 3 : ℝ))) (EB τ / δ ^ (2 * ell))) (hεc : ∀ q : ℝ, Continuous fun τ ↦ B'.eps Q δ τ ^ q)
    (t : ℝ) : ContinuousOn f (Icc 0 t) := by
  subst hf_def hEB_def hx_def hEL_def hB'_def
  set B' : Background := B.atScale Q δ hR with hB'_def
  set EL : ℝ → ℝ := fun τ ↦ H.energyLow B' τ (W1 τ) (Fm τ) with hEL_def
  set x : ℝ → ℝ := fun τ ↦ H.X (2 * P.k) P.etaLow (W1 τ) with hx_def
  set EB : ℝ → ℝ := fun τ ↦ H.energyBar B' τ (W1 τ + H.A2 W1hat τ) (Fm τ) with hEB_def
  set f : ℝ → ℝ := fun τ ↦
    max (max (EL τ / B'.eps Q δ τ ^ (1 - 2 * ell)) (x τ ^ 2 / B'.eps Q δ τ ^ (4
      / 3 : ℝ))) (EB τ / δ ^ (2 * ell)) with hf_def
  refine ContinuousOn.sup (ContinuousOn.sup ?_ ?_) ?_
  · exact (hcEL.mono Icc_subset_Ici_self).div (hεc _).continuousOn fun τ _ ↦
      (Real.rpow_pos_of_pos (hεpos τ) _).ne'
  · exact (hcx.pow 2).continuousOn.div (hεc _).continuousOn fun τ _ ↦
      (Real.rpow_pos_of_pos (hεpos τ) _).ne'
  · exact (hcEB.mono Icc_subset_Ici_self).div continuousOn_const fun τ _ ↦
      (Real.rpow_pos_of_pos hδ _).ne'

/-- The bootstrap quantity `f` is at most `1` at the initial time (step in the proof of
`prop95_on_bs`). -/
private theorem prop95_on_bs_hf0 {H : MacroStability B Q Wt P} {CL : ℝ} (hCL : 0 ≤ CL) {CM : ℝ}
    (hCM : 0 ≤ CM) {C₀ CI : ℝ} (hell : (0 : ℝ) < ell) {w : ℝ}
    (hw_def : w = omega Q.γ B.r) {lam : ℝ} (hlam_def : lam = P.lam1) {a : ℝ}
    (hadef : a = 1 / 3 + 2 * ell) (ha1 : a ≤ 1 / 2) {μ : ℝ} (hμ_def : μ = (2 * lam - a * w - w) / 2)
    (hμ0 : 0 < μ) {KM : ℝ} (hKM : KM = C₀ + 1 + (CL + CM) / μ) {d3 : ℝ}
    (hd3' : ∀ (δ : ℝ), 0 < δ → δ < d3 → 2 * CI * δ ^ (2 * ell) ≤ 1 / 4) {δ : ℝ} (hδ : 0 < δ)
    (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)) {B' : Background} (hB'_def : B' = B.atScale Q δ hR)
    {W1hat W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} (hd3'' : δ < d3) (hδ1 : δ ≤ 1)
    (hε0 : B'.eps Q δ 0 = δ) {EL : ℝ → ℝ} (hEL_def : EL = fun τ ↦ H.energyLow B' τ (W1 τ) (Fm τ))
    {x : ℝ → ℝ} (hx_def : x = fun τ ↦ H.X (2 * P.k) P.etaLow (W1 τ)) {EB : ℝ → ℝ}
    (hEB_def : EB = fun τ ↦ H.energyBar B' τ (W1 τ + H.A2 W1hat τ) (Fm τ))
    (hEL0 : H.energyLow B' 0 (W1 0) (Fm 0) ≤ C₀ * δ)
    (hx0 : H.X (2 * P.k) P.etaLow (W1 0) ^ 2 ≤ δ ^ (4 / 3 + 2 * ell))
    (hEB0 : H.energyBar B' 0 (W1 0 + H.A2 W1hat 0) (Fm 0) ≤ CI * δ ^ (4 * ell))
    (hKMs : ∀ τ, 0 ≤ τ → KM * B'.eps Q δ τ ^ (2 * ell) ≤ 1 / 8) {f : ℝ → ℝ}
    (hf_def : f = fun τ ↦ max (max (EL τ / B'.eps Q δ τ ^ (1 - 2 * ell)) (x τ ^ 2 / B'.eps Q δ τ ^
    (4 / 3 : ℝ))) (EB τ / δ ^ (2 * ell))) : f 0 ≤ 1 := by
  subst hf_def hEB_def hx_def hEL_def hB'_def hKM hμ_def hadef hlam_def hw_def
  set w : ℝ := omega Q.γ B.r with hw_def
  set lam : ℝ := P.lam1 with hlam_def
  set a : ℝ := 1 / 3 + 2 * ell with hadef
  set μ : ℝ := (2 * lam - a * w - w) / 2 with hμ_def
  set KM : ℝ := C₀ + 1 + (CL + CM) / μ with hKM
  set B' : Background := B.atScale Q δ hR with hB'_def
  set EL : ℝ → ℝ := fun τ ↦ H.energyLow B' τ (W1 τ) (Fm τ) with hEL_def
  set x : ℝ → ℝ := fun τ ↦ H.X (2 * P.k) P.etaLow (W1 τ) with hx_def
  set EB : ℝ → ℝ := fun τ ↦ H.energyBar B' τ (W1 τ + H.A2 W1hat τ) (Fm τ) with hEB_def
  set f : ℝ → ℝ := fun τ ↦
    max (max (EL τ / B'.eps Q δ τ ^ (1 - 2 * ell)) (x τ ^ 2 / B'.eps Q δ τ ^ (4
      / 3 : ℝ))) (EB τ / δ ^ (2 * ell)) with hf_def
  have hK0 := hKMs 0 le_rfl
  rw [hε0] at hK0
  have hCI : CI * δ ^ (2 * ell) ≤ 1 / 8 := by
    have hd3 := hd3' δ hδ hd3''
    linarith only [hd3]
  have hdp := Real.rpow_pos_of_pos hδ (2 * ell)
  have hdl1 : δ ^ (2 * ell) ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by positivity)
  refine max_le (max_le ?_ ?_) ?_
  · rw [hε0, div_le_one (Real.rpow_pos_of_pos hδ _)]
    have e : δ = δ ^ (2 * ell) * δ ^ (1 - 2 * ell) := by
      rw [← Real.rpow_add hδ]; norm_num
    have hC : C₀ ≤ KM := by
      rw [hKM]; have : 0 ≤ (CL + CM) / μ := by positivity
      linarith
    have h1 : EL 0 ≤ C₀ * δ := hEL0
    have h2 : C₀ * δ ^ (2 * ell) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hC hdp.le).trans (hK0.trans (by norm_num))
    calc EL 0 ≤ C₀ * δ := h1
      _ = C₀ * δ ^ (2 * ell) * δ ^ (1 - 2 * ell) := by rw [mul_assoc, ← e]
      _ ≤ 1 * δ ^ (1 - 2 * ell) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hδ _).le
      _ = δ ^ (1 - 2 * ell) := one_mul _
  · rw [hε0, div_le_one (Real.rpow_pos_of_pos hδ _)]
    have e : δ ^ (4 / 3 + 2 * ell) = δ ^ (2 * ell) * δ ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_add hδ]; ring_nf
    have h1 : x 0 ^ 2 ≤ δ ^ (4 / 3 + 2 * ell) := hx0
    rw [e] at h1
    exact h1.trans (mul_le_of_le_one_left (Real.rpow_pos_of_pos hδ (4 / 3 : ℝ)).le hdl1)
  · rw [div_le_one hdp]
    have e : δ ^ (4 * ell) = δ ^ (2 * ell) * δ ^ (2 * ell) := by
      rw [← Real.rpow_add hδ]; ring_nf
    have h1 : EB 0 ≤ CI * δ ^ (4 * ell) := hEB0
    rw [e, ← mul_assoc] at h1
    exact h1.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (hCI.trans (by norm_num : (1 / 8 : ℝ) ≤ 1)) hdp.le)

/-- The macroscopic part of the bootstrap quantity is at most `1/2` (step in the proof of
`prop95_on_bs`). -/
private theorem prop95_on_bs_step2 (H : MacroStability B Q Wt P) (CL CM C₀ : ℝ) {w : ℝ}
    (hw_def : w = omega Q.γ B.r) {lam : ℝ} (hlam_def : lam = P.lam1) {a : ℝ}
    (hadef : a = (1 / 3 : ℝ) + (2 : ℝ) * ell) {μ : ℝ}
    (hμ_def : μ = ((2 : ℝ) * lam - a * w - w) / (2 : ℝ)) {KM : ℝ}
    (hKM_def : KM = C₀ + (1 : ℝ) + (CL + CM) / μ) {δ : ℝ} (hR : (1 : ℝ) ≤ δ ^ (-ellR Q.γ B.r))
    {B' : Background} (hB'_def : B' = B.atScale Q δ hR) (W1 : ℝ → MacroField) (Fm : ℝ → PhaseFn)
    {EL : ℝ → ℝ} (hEL_def : EL = fun (τ : ℝ) ↦ H.energyLow B' τ (W1 τ) (Fm τ)) {x : ℝ → ℝ}
    (hx_def : x = fun (τ : ℝ) ↦ H.X ((2 : ℕ) * P.k) P.etaLow (W1 τ))
    (hq : ∀ (τ : ℝ), δ ^ (-a) * rexp (a * w * τ) = B'.eps Q δ τ ^ (-a)) {s : ℝ}
    (hm : EL s + δ ^ (-a) * rexp (a * w * s) * x s ^ (2 : ℕ) ≤ KM * B'.eps Q δ s)
    (hεs : (0 : ℝ) < B'.eps Q δ s) (hK : KM * B'.eps Q δ s ^ ((2 : ℝ) * ell) ≤ (1 / 8 : ℝ)) :
    x s ^ (2 : ℕ) / B'.eps Q δ s ^ (4 / 3 : ℝ) ≤ (1 / 2 : ℝ) := by
  subst hx_def hEL_def hB'_def hKM_def hμ_def hadef hlam_def hw_def
  set w : ℝ := omega Q.γ B.r with hw_def
  set lam : ℝ := P.lam1 with hlam_def
  set a : ℝ := (1 / 3 : ℝ) + (2 : ℝ) * ell with hadef
  set μ : ℝ := ((2 : ℝ) * lam - a * w - w) / (2 : ℝ) with hμ_def
  set KM : ℝ := C₀ + (1 : ℝ) + (CL + CM) / μ with hKM_def
  set B' : Background := B.atScale Q δ hR with hB'_def
  set EL : ℝ → ℝ := fun (τ : ℝ) ↦ H.energyLow B' τ (W1 τ) (Fm τ) with hEL_def
  set x : ℝ → ℝ := fun (τ : ℝ) ↦ H.X ((2 : ℕ) * P.k) P.etaLow (W1 τ) with hx_def
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hεs _)]
  have hEL0' : 0 ≤ EL s := H.energyLow_nonneg_bs _ _ _ _
  have h1 : B'.eps Q δ s ^ (-a) * x s ^ 2 ≤ KM * B'.eps Q δ s := by
    rw [← hq]
    exact (le_add_of_nonneg_left hEL0').trans hm
  have e : B'.eps Q δ s ^ a * B'.eps Q δ s ^ (-a) = 1 := by
    rw [← Real.rpow_add hεs]; simp
  have e2 : B'.eps Q δ s ^ a * B'.eps Q δ s =
      B'.eps Q δ s ^ (2 * ell) * B'.eps Q δ s ^ (4 / 3 : ℝ) := by
    have i1 : B'.eps Q δ s ^ a * B'.eps Q δ s = B'.eps Q δ s ^ (a + 1) := by
      rw [Real.rpow_add hεs a 1, Real.rpow_one]
    rw [i1, ← Real.rpow_add hεs]
    congr 1; rw [hadef]; ring
  have h3 : x s ^ 2 ≤ 1 / 8 * B'.eps Q δ s ^ (4 / 3 : ℝ) := by
    calc x s ^ 2 = B'.eps Q δ s ^ a * (B'.eps Q δ s ^ (-a) * x s ^ 2) := by
          rw [← mul_assoc, e, one_mul]
      _ ≤ B'.eps Q δ s ^ a * (KM * B'.eps Q δ s) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hεs a).le
      _ = KM * B'.eps Q δ s ^ (2 * ell) * B'.eps Q δ s ^ (4 / 3 : ℝ) := by
          rw [mul_assoc, ← e2]; ring
      _ ≤ 1 / 8 * B'.eps Q δ s ^ (4 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right hK (Real.rpow_pos_of_pos hεs _).le
  exact h3.trans (mul_le_mul_of_nonneg_right (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2)
    (Real.rpow_pos_of_pos hεs (4 / 3 : ℝ)).le)

/-- The macroscopic norm at `η_low` is at most a constant times `δ^ℓ ε_s^{2/3}` (step in the proof
of `prop95_on_bs`). -/
private theorem prop95_on_bs_step3 (H : MacroStability B Q Wt P) (CL CM : ℝ) {cB CA : ℝ} (C₀ : ℝ)
    (hell : (0 : ℝ) < ell) {w : ℝ} (hw_def : w = omega Q.γ B.r) {lam : ℝ} (hlam_def : lam = P.lam1)
    {a : ℝ} (hadef : a = (1 / 3 : ℝ) + (2 : ℝ) * ell) {μ : ℝ}
    (hμ_def : μ = ((2 : ℝ) * lam - a * w - w) / (2 : ℝ)) {KM : ℝ}
    (hKM_def : KM = C₀ + (1 : ℝ) + (CL + CM) / μ) (hKM0 : (0 : ℝ) ≤ KM) {δ : ℝ} (hδ : (0 : ℝ) < δ)
    (hR : (1 : ℝ) ≤ δ ^ (-ellR Q.γ B.r)) {B' : Background} (hB'_def : B' = B.atScale Q δ hR) {T : ℝ}
    (W1 : ℝ → MacroField) (Fm : ℝ → PhaseFn) (hεδ : ∀ (τ : ℝ), (0 : ℝ) ≤ τ → B'.eps Q δ τ ≤ δ)
    {EL : ℝ → ℝ} (hEL_def : EL = fun (τ : ℝ) ↦ H.energyLow B' τ (W1 τ) (Fm τ)) {x : ℝ → ℝ}
    (hx_def : x = fun (τ : ℝ) ↦ H.X ((2 : ℕ) * P.k) P.etaLow (W1 τ))
    (hq : ∀ (τ : ℝ), δ ^ (-a) * rexp (a * w * τ) = B'.eps Q δ τ ^ (-a)) {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) T)
    (hm : EL s + δ ^ (-a) * rexp (a * w * s) * x s ^ (2 : ℕ) ≤ KM * B'.eps Q δ s)
    (hεs : (0 : ℝ) < B'.eps Q δ s)
    (hC2 : √KM ≤ max (max CA (0 : ℝ)) (max (√KM) ((1 : ℝ) / ((2 : ℝ) * cB)))) : H.X ((2 : ℕ) * P.k)
    P.etaLow (W1 s) ≤ max (max CA (0 : ℝ)) (max (√KM) ((1 : ℝ) / ((2 : ℝ) * cB))) * δ ^ ell * B'.eps
    Q δ s ^ (2 / 3 : ℝ) := by
  subst hx_def hEL_def hB'_def hKM_def hμ_def hadef hlam_def hw_def
  set w : ℝ := omega Q.γ B.r with hw_def
  set lam : ℝ := P.lam1 with hlam_def
  set a : ℝ := (1 / 3 : ℝ) + (2 : ℝ) * ell with hadef
  set μ : ℝ := ((2 : ℝ) * lam - a * w - w) / (2 : ℝ) with hμ_def
  set KM : ℝ := C₀ + (1 : ℝ) + (CL + CM) / μ with hKM_def
  set B' : Background := B.atScale Q δ hR with hB'_def
  set EL : ℝ → ℝ := fun (τ : ℝ) ↦ H.energyLow B' τ (W1 τ) (Fm τ) with hEL_def
  set x : ℝ → ℝ := fun (τ : ℝ) ↦ H.X ((2 : ℕ) * P.k) P.etaLow (W1 τ) with hx_def
  -- `‖W₁‖_{X^{2k}} ≤ √K_M ε_s^{2/3+ℓ} ≤ C δ^ℓ ε_s^{2/3}`
  have h1 : B'.eps Q δ s ^ (-a) * x s ^ 2 ≤ KM * B'.eps Q δ s := by
    rw [← hq]; linarith [H.energyLow_nonneg_bs B' s (W1 s) (Fm s)]
  have e : B'.eps Q δ s ^ a * B'.eps Q δ s ^ (-a) = 1 := by
    rw [← Real.rpow_add hεs]; simp
  have e2 : B'.eps Q δ s ^ a * B'.eps Q δ s =
      B'.eps Q δ s ^ (2 * ell) * B'.eps Q δ s ^ (4 / 3 : ℝ) := by
    have i1 : B'.eps Q δ s ^ a * B'.eps Q δ s = B'.eps Q δ s ^ (a + 1) := by
      rw [Real.rpow_add hεs a 1, Real.rpow_one]
    rw [i1, ← Real.rpow_add hεs]
    congr 1; rw [hadef]; ring
  have hx2 : x s ^ 2 ≤ KM * δ ^ (2 * ell) * B'.eps Q δ s ^ (4 / 3 : ℝ) := by
    have hl := Real.rpow_le_rpow hεs.le (hεδ s hs.1) (by positivity : (0 : ℝ) ≤ 2 * ell)
    calc x s ^ 2 = B'.eps Q δ s ^ a * (B'.eps Q δ s ^ (-a) * x s ^ 2) := by
          rw [← mul_assoc, e, one_mul]
      _ ≤ B'.eps Q δ s ^ a * (KM * B'.eps Q δ s) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hεs a).le
      _ = KM * B'.eps Q δ s ^ (2 * ell) * B'.eps Q δ s ^ (4 / 3 : ℝ) := by
          rw [mul_assoc, ← e2]; ring
      _ ≤ KM * δ ^ (2 * ell) * B'.eps Q δ s ^ (4 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hKM0)
            (Real.rpow_pos_of_pos hεs _).le
  have hR0 : 0 ≤ √KM * δ ^ ell * B'.eps Q δ s ^ (2 / 3 : ℝ) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hδ _).le)
      (Real.rpow_pos_of_pos hεs _).le
  have hRsq : (√KM * δ ^ ell * B'.eps Q δ s ^ (2 / 3 : ℝ)) ^ 2 =
      KM * δ ^ (2 * ell) * B'.eps Q δ s ^ (4 / 3 : ℝ) := by
    have e1 : ell * ((2 : ℕ) : ℝ) = 2 * ell := by push_cast; ring
    have e2 : (2 / 3 : ℝ) * ((2 : ℕ) : ℝ) = 4 / 3 := by push_cast; ring
    rw [mul_pow, mul_pow, Real.sq_sqrt hKM0, ← Real.rpow_mul_natCast hδ.le,
      ← Real.rpow_mul_natCast hεs.le, e1, e2]
  have hxs : x s ≤ √KM * δ ^ ell * B'.eps Q δ s ^ (2 / 3 : ℝ) := by
    rw [← hRsq] at hx2
    exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) hR0 two_ne_zero).1 hx2
  exact hxs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2
    (Real.rpow_pos_of_pos hδ _).le) (Real.rpow_pos_of_pos hεs _).le)

/-- The time integral of the dissipation at `η̄` is at most a constant times `δ^{2ℓ}` (step in the
proof of `prop95_on_bs`). -/
private theorem prop95_on_bs_step4 {cB : ℝ}
    (hcB : 0 < cB) {CA : ℝ} {KM ρ : ℝ} {δ : ℝ} (hδ : 0 < δ)
    {EB DB : ℝ → ℝ} {B₀ : ℝ} (hEBfin : EB 0 + B₀ / ρ ≤ 3 / 8 * δ ^ (2 * ell)) {s : ℝ}
    (hint : cB * ∫ τ in 0..s, DB τ ≤ EB 0 + B₀ / ρ)
    (hC3 : 1 / (2 * cB) ≤ max (max CA 0) (max (√KM) (1 / (2 * cB)))) :
    intervalIntegral DB 0 s volume ≤ max (max CA 0) (max (√KM) (1 / (2 * cB))) * δ ^ (2 * ell) := by
  have h := hint.trans hEBfin
  have hdp := Real.rpow_pos_of_pos hδ (2 * ell)
  have e : cB * (1 / (2 * cB) * δ ^ (2 * ell)) = 1 / 2 * δ ^ (2 * ell) := by
    field_simp
  have h' : cB * ∫ τ in (0 : ℝ)..s, DB τ ≤ cB * (1 / (2 * cB) * δ ^ (2 * ell)) := by
    rw [e]; linarith only [h, hdp]
  have hcB' := le_of_mul_le_mul_left h' hcB
  have h5 : ∫ τ in (0 : ℝ)..s, DB τ ≤
      max (max CA 0) (max (√KM) (1 / (2 * cB))) * δ ^ (2 * ell) :=
    hcB'.trans (mul_le_mul_of_nonneg_right hC3 hdp.le)
  exact h5

/-- The differential inequality of the energy at `η̄`: dissipation `-c_B D_B` and exponentially
decaying forcing (step in the proof of `prop95_on_bs`). -/
private theorem prop95_on_bs_final13 {H : MacroStability B Q Wt P} {δB cB CB : ℝ}
    (hCB : (0 : ℝ) ≤ CB) (hBar : ∀ (δ : ℝ), (0 : ℝ) < δ → δ < δB → ∀ (hR : (1 : ℝ) ≤ δ ^ (-ellR Q.γ
    B.r)),
    have B' := B.atScale Q δ hR;
    ∀ (W1hat : ℝ → MacroField), IsMacroFamily (etaBar B.r) W1hat → (∀ (s : ℝ), (0 : ℝ) ≤ s → H.X ((2
    : ℕ) * P.k) P.etaLow (W1hat s) < B'.eps Q δ s ^ (2 / 3 : ℝ)) → ∀ (T : ℝ) (W1 : ℝ → MacroField)
    (Fm : ℝ → PhaseFn), H.IsSystemOn B' δ W1hat W1 Fm T → ∀ s ∈ Set.Ioo (0 : ℝ) T, H.BootAt B' δ
    W1hat W1 Fm s → ∃ (D : ℝ), HasDerivAt (fun (τ : ℝ) ↦ H.energyBar B' τ (W1 τ + H.A2 W1hat τ) (Fm
    τ)) D s ∧ D ≤ -cB * ((B'.eps Q δ s)⁻¹ * B'.YkLamNorm Q Wt s P.ν ((2 : ℕ) * P.k + (2 : ℕ))
    (etaBar B.r) (Fm s) ^ (2 : ℕ)) + CB * B'.eps Q δ s ^ (1 / 2 : ℝ) + CB * B'.Rs s ^ (-B.r + (1 :
    ℝ)) * δ ^ ((2 : ℝ) * ell)) (hr0 : B.r ≠ (0 : ℝ)) {w : ℝ} (hw_def : w = omega Q.γ B.r) {ρ : ℝ}
    (hρ_def : ρ = min (w / (2 : ℝ)) ((B.r - (1 : ℝ)) / B.r)) {l : ℝ} (hl_def : l = ellR Q.γ B.r)
    {p : ℝ} (hp_def : p = l * (B.r - (1 : ℝ))) {δ : ℝ} (hδ : (0 : ℝ) < δ)
    (hR : (1 : ℝ) ≤ δ ^ (-ellR Q.γ B.r)) {B' : Background} (hB'_def : B' = B.atScale Q δ hR)
    {W1hat : ℝ → MacroField} (hW : IsMacroFamily (etaBar B.r) W1hat)
    (hball : ∀ (s : ℝ), (0 : ℝ) ≤ s → H.X ((2 : ℕ) * P.k) P.etaLow (W1hat s) < B'.eps Q δ s ^ (2 / 3
    : ℝ)) {T : ℝ} {W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} (hsys : H.IsSystemOn B' δ W1hat W1 Fm T)
    (hδB' : δ < δB) (heps : ∀ (τ : ℝ), B'.eps Q δ τ = δ * rexp (-(w * τ))) {EB : ℝ → ℝ}
    (hEB_def : EB = fun (τ : ℝ) ↦ H.energyBar B' τ (W1 τ + H.A2 W1hat τ) (Fm τ)) {DB : ℝ → ℝ}
    (hDB_def : DB = fun (τ : ℝ) ↦ (B'.eps Q δ τ)⁻¹ * B'.YkLamNorm Q Wt τ P.ν ((2 : ℕ) * P.k + (2 :
    ℕ)) (etaBar B.r) (Fm τ) ^ (2 : ℕ)) {B₀ : ℝ}
    (hB₀ : B₀ = CB * (δ ^ (1 / 2 : ℝ) + δ ^ ((2 : ℝ) * ell + p))) {t : ℝ}
    (hIoo : ∀ s ∈ Set.Ioo (0 : ℝ) t, s ∈ Set.Ioo (0 : ℝ) T)
    (hbI : ∀ s ∈ Set.Ioo (0 : ℝ) t, H.BootAt B' δ W1hat W1 Fm s) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) t) :
    HasDerivAt EB (deriv EB s) s ∧ deriv EB s ≤ -cB * DB s + B₀ * rexp (-(ρ * s)) := by
  subst hB₀ hDB_def hEB_def hB'_def hp_def hl_def hρ_def hw_def
  set w : ℝ := omega Q.γ B.r with hw_def
  set ρ : ℝ := min (w / (2 : ℝ)) ((B.r - (1 : ℝ)) / B.r) with hρ_def
  set l : ℝ := ellR Q.γ B.r with hl_def
  set p : ℝ := l * (B.r - (1 : ℝ)) with hp_def
  set B' : Background := B.atScale Q δ hR with hB'_def
  set EB : ℝ → ℝ := fun (τ : ℝ) ↦ H.energyBar B' τ (W1 τ + H.A2 W1hat τ) (Fm τ) with hEB_def
  set DB : ℝ → ℝ := fun (τ : ℝ) ↦
    (B'.eps Q δ τ)⁻¹ * B'.YkLamNorm Q Wt τ P.ν ((2 : ℕ) * P.k + (2 : ℕ))
      (etaBar B.r) (Fm τ) ^ (2 : ℕ) with hDB_def
  set B₀ : ℝ := CB * (δ ^ (1 / 2 : ℝ) + δ ^ ((2 : ℝ) * ell + p)) with hB₀
  obtain ⟨D, hD, hDle⟩ := hBar δ hδ hδB' hR W1hat hW hball T W1 Fm hsys s (hIoo s hs)
    (hbI s hs)
  rw [hD.deriv]
  refine ⟨hD, hDle.trans ?_⟩
  obtain ⟨hf1, hf2⟩ := boot_forcing_le_bs (w := w) (l := l) hδ hr0 hs.1.le (min_le_left _ _)
    (min_le_right _ _)
  have hRs : B'.Rs s = δ ^ (-l) * exp (s / B.r) := rfl
  have hεh : (B'.eps Q δ s) ^ (1 / 2 : ℝ) ≤ δ ^ (1 / 2 : ℝ) * exp (-(ρ * s)) := by
    rw [heps]; exact hf1
  have hR' : B'.Rs s ^ (-B.r + 1) * δ ^ (2 * ell) ≤
      δ ^ (2 * ell + p) * exp (-(ρ * s)) := by
    rw [hRs, Real.rpow_add hδ]
    have := mul_le_mul_of_nonneg_right hf2 (Real.rpow_pos_of_pos hδ (2 * ell)).le
    linarith
  have e : B₀ * exp (-(ρ * s)) = CB * (δ ^ (1 / 2 : ℝ) * exp (-(ρ * s))) +
      CB * (δ ^ (2 * ell + p) * exp (-(ρ * s))) := by rw [hB₀]; ring
  rw [e]
  have i1 := mul_le_mul_of_nonneg_left hεh hCB
  have i2 := mul_le_mul_of_nonneg_left hR' hCB
  change -cB * ((B'.eps Q δ s)⁻¹ *
        B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) (etaBar B.r) (Fm s) ^ 2) +
      CB * (B'.eps Q δ s) ^ (1 / 2 : ℝ) + CB * B'.Rs s ^ (-B.r + 1) * δ ^ (2 * ell) ≤
    -cB * ((B'.eps Q δ s)⁻¹ *
        B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) (etaBar B.r) (Fm s) ^ 2) +
      (CB * (δ ^ (1 / 2 : ℝ) * exp (-(ρ * s))) + CB * (δ ^ (2 * ell + p) * exp (-(ρ * s))))
  linear_combination i1 + i2

/-- The derivative of a function satisfies a bound that some derivative satisfies. -/
private theorem hasDerivAt_deriv_and_le_bs {f : ℝ → ℝ} {s c : ℝ}
    (h : ∃ D, HasDerivAt f D s ∧ D ≤ c) : HasDerivAt f (deriv f s) s ∧ deriv f s ≤ c := by
  obtain ⟨D, hD, hDle⟩ := h
  rw [hD.deriv]
  exact ⟨hD, hDle⟩

/-- `a < c` if `a / c ≤ 1/2`, `c > 0`. -/
private theorem lt_of_div_le_half_bs {a c : ℝ} (hc : 0 < c) (h : a / c ≤ 1 / 2) : a < c := by
  rw [div_le_iff₀ hc] at h
  linarith

/-- The right side of the Grönwall bound of the mixed energy is at most `K_M ε_s`, where
`K_M = C₀ + 1 + C / μ` and `ε_s = δ e^{-ws}`. -/
private theorem exp_mul_add_le_mul_exp_bs {δ w μ C₀ C s e κ : ℝ} (hδ : 0 ≤ δ) (hμ : μ = κ)
    (hμ0 : 0 ≤ μ) (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀) (he : e ≤ (C₀ + 1) * δ) :
    exp (-((w + κ) * s)) * e + C * δ / (w + κ - w) * exp (-(w * s)) ≤
      (C₀ + 1 + C / μ) * (δ * exp (-(w * s))) := by
  subst hμ
  have hexp : exp (-((w + μ) * s)) ≤ exp (-(w * s)) :=
    exp_le_exp.2 (by linarith [mul_nonneg hμ0 hs])
  have h1 : exp (-((w + μ) * s)) * e ≤ exp (-(w * s)) * ((C₀ + 1) * δ) :=
    (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right hexp (by positivity))
  rw [add_sub_cancel_left]
  refine (add_le_add h1 le_rfl).trans_eq ?_
  ring

/-- **BCGJVY Proposition 9.5 on `[0, T)`** (the statement of `fixedPoint_invariant_on`), proved
from the pointwise differential inequalities `boot_low_deriv_bs` ((9.58a)), `boot_mix_deriv_bs`
((9.61a)), `boot_bar_deriv_bs` ((9.66)–(9.68)), the initial bounds `boot_initial_bs`, the
continuity of the energies `boot_continuous_bs`, the Grönwall lemmas `add_rpow_mul_exp_mul_sq_le_bs`
((9.61)–(9.65), giving also (9.58b)) and `dissip_integrate_bs` ((9.69)), and the continuity
argument `bootstrap_bs` for
`f = max(E_{k+1,η_}/ε_s^{1−2ℓ}, ‖W₁‖²_{X^{2k}_{η_}}/ε_s^{4/3}, E_{k+1,η̄}/δ^{2ℓ})` on every
`[0, t] ⊂ [0, T)`. -/
theorem prop95_on_bs (hQ : TransportAdmissible Q B.r) (E : B.CollisionYEstimates Q Wt)
    (H : MacroStability B Q Wt P) (hEta : E.etaLow = P.etaLow) (hν : P.NuAdmissible Wt E.Cγ)
    (hk22 : 22 ≤ 2 * P.k + 2) (hgain : Q.gain ≤ 6) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ < δ₀ → ∀ (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)),
      let B' := B.atScale Q δ hR
      ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1hat s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      ∀ (T : ℝ) W1 Fm, H.IsSystemOn B' δ W1hat W1 Fm T → H.InitialSmall B' δ (W1 0) (Fm 0) →
      ∀ s ∈ Ico 0 T,
        H.X (2 * P.k + 6) P.etaLow (H.A2 W1hat s) ≤ C * (B'.eps Q δ s) ^ (2 / 3 - ell) ∧
        H.X (2 * P.k) P.etaLow (W1 s) ≤ C * δ ^ ell * (B'.eps Q δ s) ^ (2 / 3 : ℝ) ∧
        H.energyLow B' s (W1 s) (Fm s) < (B'.eps Q δ s) ^ (1 - 2 * ell) ∧
        H.energyBar B' s (W1 s + H.A2 W1hat s) (Fm s) < δ ^ (2 * ell) ∧
        ∫ τ in (0 : ℝ)..s, (B'.eps Q δ τ)⁻¹ *
          B'.YkLamNorm Q Wt τ P.ν (2 * P.k + 2) (etaBar B.r) (Fm τ) ^ 2 ≤ C * δ ^ (2 * ell) := by
  obtain ⟨δL, cL, CL, hδL, hcL, hCL, hL⟩ := boot_low_deriv_bs hQ E H hEta hν hk22 hgain
  obtain ⟨δM, CM, hδM, hCM, hM⟩ := boot_mix_deriv_bs hQ E H hEta hν hk22 hgain
  obtain ⟨δB, cB, CB, hδB, hcB, hCB, hBar⟩ := boot_bar_deriv_bs hQ E H hEta hν hk22 hgain
  obtain ⟨CA, hA⟩ := fixedPoint_A2_bound_bs H
  obtain ⟨C₀, CI, hC₀, hCI, hinit0⟩ := boot_initial_bs H
  have hw0 : 0 < omega Q.γ B.r := P.omega_pos
  have hlam : omega Q.γ B.r < P.lam1 := P.lam1_gt
  have hr1 : 1 < B.r := B.P.one_lt_r
  have hr0 : 0 < B.r := by linarith
  have hell : (0 : ℝ) < ell := by norm_num [ell]
  set w := omega Q.γ B.r with hwdef
  set lam := P.lam1 with hlamdef
  set a : ℝ := 1 / 3 + 2 * ell with hadef
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 2 := by rw [hadef]; norm_num [ell]
  set μ := (2 * lam - a * w - w) / 2 with hμ
  have hμ0 : 0 < μ := by rw [hμ]; nlinarith
  set KM := C₀ + 1 + (CL + CM) / μ with hKM
  have hKM0 : 0 ≤ KM := by positivity
  set ρ := min (w / 2) ((B.r - 1) / B.r) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (div_pos (by linarith) hr0)
  let l := ellR Q.γ B.r
  have hl0 : 0 < l := div_pos (one_div_pos.2 hr0) hw0
  set p := l * (B.r - 1) with hp
  have hp0 : 0 < p := mul_pos hl0 (by linarith)
  obtain ⟨d1, hd1, hd1'⟩ := exists_small_rpow_bs (A := CM ^ 2 / (4 * cL) / μ) (p := 1 - a)
    (by positivity) (by linarith)
  obtain ⟨d2, hd2, hd2'⟩ := exists_small_rpow_bs (A := 2 * KM) (p := 2 * ell) (by positivity)
    (by positivity)
  obtain ⟨d3, hd3, hd3'⟩ := exists_small_rpow_bs (A := 2 * CI) (p := 2 * ell) (by positivity)
    (by positivity)
  obtain ⟨d4, hd4, hd4'⟩ := exists_small_rpow_bs (A := 2 * (CB / ρ)) (p := 1 / 2 - 2 * ell)
    (by positivity) (by norm_num [ell])
  obtain ⟨d5, hd5, hd5'⟩ := exists_small_rpow_bs (A := 2 * (CB / ρ)) (p := p) (by positivity)
    hp0
  refine ⟨min (min (min δL δM) (min δB 1)) (min (min d1 d2) (min d3 (min d4 d5))),
    max (max CA 0) (max (√KM) (1 / (2 * cB))),
    lt_min (lt_min (lt_min hδL hδM) (lt_min hδB one_pos))
      (lt_min (lt_min hd1 hd2) (lt_min hd3 (lt_min hd4 hd5))), ?_⟩
  intro δ hδ hδ0 hR B' W1hat hW hball T W1 Fm hsys hinit
  simp only [lt_min_iff] at hδ0
  obtain ⟨⟨⟨hδL', hδM'⟩, hδB', hδ1'⟩, ⟨hd1'', hd2''⟩, hd3'', hd4'', hd5''⟩ := hδ0
  have hδ1 : δ ≤ 1 := hδ1'.le
  have hB : B.Sibling B' := ⟨rfl, rfl⟩
  have heps : ∀ τ, B'.eps Q δ τ = δ * exp (-(w * τ)) := fun τ ↦ rfl
  have hεpos : ∀ τ, 0 < B'.eps Q δ τ := fun τ ↦ by rw [heps]; positivity
  have hεδ : ∀ τ, 0 ≤ τ → B'.eps Q δ τ ≤ δ := fun τ hτ ↦ by
    rw [heps]
    exact mul_le_of_le_one_right hδ.le (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hw0.le hτ)))
  have hε0 : B'.eps Q δ 0 = δ := by rw [heps]; simp
  -- the quantities
  set EL : ℝ → ℝ := fun τ ↦ H.energyLow B' τ (W1 τ) (Fm τ) with hELd
  set x : ℝ → ℝ := fun τ ↦ H.X (2 * P.k) P.etaLow (W1 τ) with hxd
  set EB : ℝ → ℝ := fun τ ↦ H.energyBar B' τ (W1 τ + H.A2 W1hat τ) (Fm τ) with hEBd
  set L : ℝ → ℝ := fun τ ↦ B'.YkLamNorm Q Wt τ P.ν (2 * P.k + 2) P.etaLow (Fm τ) with hLd
  set DB : ℝ → ℝ := fun τ ↦ (B'.eps Q δ τ)⁻¹ *
    B'.YkLamNorm Q Wt τ P.ν (2 * P.k + 2) (etaBar B.r) (Fm τ) ^ 2 with hDBd
  obtain ⟨hcEL, hcx, hcEB⟩ := H.boot_continuous_bs hB hW hsys
  obtain ⟨hEL0, hx0, hEB0⟩ := hinit0 δ hδ hδ1 B' W1hat hW (fun s hs ↦ (hball s hs).le) (W1 0)
    (Fm 0) ((hsys.1.2.1 0).1) hinit
  set B₀ := CB * (δ ^ (1 / 2 : ℝ) + δ ^ (2 * ell + p)) with hB₀
  have hB₀0 : 0 ≤ B₀ := by positivity
  -- smallness consequences
  have hsmall : CM ^ 2 / (4 * cL) * δ ^ (1 - a) ≤ (2 * lam - a * w - w) / 2 := by
    have h := hd1' δ hδ hd1''
    rw [div_mul_eq_mul_div, div_le_iff₀ hμ0] at h
    rw [← hμ]; linarith
  have hKMs : ∀ τ, 0 ≤ τ → KM * B'.eps Q δ τ ^ (2 * ell) ≤ 1 / 8 := fun τ hτ ↦ by
    have h1 := Real.rpow_le_rpow (hεpos τ).le (hεδ τ hτ) (by positivity : (0:ℝ) ≤ 2 * ell)
    have h2 := hd2' δ hδ hd2''
    calc KM * B'.eps Q δ τ ^ (2 * ell) ≤ KM * δ ^ (2 * ell) := mul_le_mul_of_nonneg_left h1 hKM0
      _ ≤ 1 / 8 := by linarith
  have hEBfin : EB 0 + B₀ / ρ ≤ 3 / 8 * δ ^ (2 * ell) := prop95_on_bs_hEBfin rfl rfl rfl rfl hd3'
      hd4' hd5' hδ hR rfl hd3'' hd4'' hd5'' rfl hEB0 hB₀ (w := w) (ρ := ρ) (l := l) (p := p) (B' :=
      B') (EB := EB)
  have hq : ∀ τ, δ ^ (-a) * exp (a * w * τ) = B'.eps Q δ τ ^ (-a) := fun τ ↦ by
    rw [heps, Real.mul_rpow hδ.le (exp_pos _).le, ← Real.exp_mul,
      show -(w * τ) * -a = a * w * τ by ring]
  -- the improvement of the bootstrap assumptions on `[0, t]`
  have himpr : ∀ t, 0 ≤ t → t < T → (∀ s ∈ Icc 0 t, H.BootAt B' δ W1hat W1 Fm s) →
      ∀ s ∈ Icc 0 t, EL s + δ ^ (-a) * exp (a * w * s) * x s ^ 2 ≤ KM * B'.eps Q δ s ∧
        EB s ≤ EB 0 + B₀ / ρ ∧ cB * ∫ τ in (0 : ℝ)..s, DB τ ≤ EB 0 + B₀ / ρ := by
    intro t ht0 htT hboot
    have hIoo : ∀ s ∈ Ioo 0 t, s ∈ Ioo 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans htT⟩
    have hbI : ∀ s ∈ Ioo 0 t, H.BootAt B' δ W1hat W1 Fm s := fun s hs ↦
      hboot s ⟨hs.1.le, hs.2.le⟩
    have hdL : ∀ s ∈ Ioo 0 t, HasDerivAt EL (deriv EL s) s ∧ deriv EL s ≤
        -(2 * lam) * EL s - cL * (B'.eps Q δ s)⁻¹ * L s ^ 2 + CL * B'.eps Q δ s := by
      exact fun s hs ↦ hasDerivAt_deriv_and_le_bs
        (hL δ hδ hδL' hR W1hat hW hball T W1 Fm hsys s (hIoo s hs) (hbI s hs))
    have hdM : ∀ s ∈ Ioo 0 t, HasDerivAt (fun τ ↦ x τ ^ 2) (deriv (fun τ ↦ x τ ^ 2) s) s ∧
        deriv (fun τ ↦ x τ ^ 2) s ≤ -(2 * lam) * x s ^ 2 +
          CM * ((B'.eps Q δ s) ^ 2 + L s) * x s := by
      exact fun s hs ↦ hasDerivAt_deriv_and_le_bs
        (hM δ hδ hδM' hR W1hat hW hball T W1 Fm hsys s (hIoo s hs) (hbI s hs))
    have hdB : ∀ s ∈ Ioo 0 t, HasDerivAt EB (deriv EB s) s ∧
        deriv EB s ≤ -cB * DB s + B₀ * exp (-(ρ * s)) := by
      intro s hs
      exact prop95_on_bs_final13 hCB hBar hr0.ne' rfl rfl rfl rfl hδ hR rfl hW hball hsys
        hδB' heps rfl
          rfl hB₀ hIoo hbI hs (w := w) (ρ := ρ) (l := l) (p := p) (B' := B') (EB := EB) (DB := DB)
    have hmix := add_rpow_mul_exp_mul_sq_le_bs (EL := EL) (EL' := deriv EL) (x := x)
      (X0' := deriv (fun τ ↦ x τ ^ 2)) (L := L) (t := t) hδ hδ1 hw0 ha0 ha1 hlam hcL hCL hCM
      hsmall (hcEL.mono Icc_subset_Ici_self) hcx.continuousOn (fun s hs ↦ (hdL s hs).1)
      (fun s hs ↦ (hdM s hs).1) (fun s hs ↦ (hdL s hs).2) (fun s hs ↦ (hdM s hs).2)
      (fun s _ ↦ H.energyLow_nonneg_bs _ _ _ _) (fun s _ ↦ Real.sqrt_nonneg _)
      (fun s hs ↦ (hbI s hs).2.1)
    have hdis := dissip_integrate_bs (E := EB) (E' := deriv EB) (D := DB) (t := t) hρ0 hB₀0 hcB
      (hcEB.mono Icc_subset_Ici_self) (fun s hs ↦ (hdB s hs).1) (fun s hs ↦ (hdB s hs).2)
      (fun s hs ↦ mul_nonneg (inv_pos.2 (hεpos s)).le (sq_nonneg _))
      (fun s _ ↦ H.energyBar_nonneg_bs _ _ _ _)
    intro s hs
    refine ⟨?_, (hdis s hs).1, (hdis s hs).2⟩
    have hinit' : EL 0 + δ ^ (-a) * x 0 ^ 2 ≤ (C₀ + 1) * δ := prop95_on_bs_hinit' hadef hδ hR rfl
        rfl rfl hEL0 hx0 (B' := B') (EL := EL) (x := x)
    exact (hmix s hs).trans (exp_mul_add_le_mul_exp_bs hδ.le hμ hμ0.le hs.1 hC₀ hinit')
  -- the bootstrap functional
  set f : ℝ → ℝ := fun τ ↦ max (max (EL τ / B'.eps Q δ τ ^ (1 - 2 * ell))
    (x τ ^ 2 / B'.eps Q δ τ ^ (4 / 3 : ℝ))) (EB τ / δ ^ (2 * ell)) with hfd
  have hεc : ∀ q : ℝ, Continuous fun τ ↦ B'.eps Q δ τ ^ q := fun q ↦ by
    simp only [heps]
    exact (continuous_const.mul (continuous_exp.comp (continuous_const.mul
      continuous_id).neg)).rpow_const fun τ ↦ Or.inl (mul_pos hδ (exp_pos _)).ne'
  have hfBoot : ∀ s, f s ≤ 1 → H.BootAt B' δ W1hat W1 Fm s := by
    intro s hf
    have h1 := (le_max_left _ _).trans ((le_max_left _ _).trans hf)
    have h2 := (le_max_right _ _).trans ((le_max_left _ _).trans hf)
    have h3 := (le_max_right _ _).trans hf
    exact ⟨(div_le_one (Real.rpow_pos_of_pos (hεpos s) _)).1 h1,
      (div_le_one (Real.rpow_pos_of_pos (hεpos s) _)).1 h2,
      (div_le_one (Real.rpow_pos_of_pos hδ _)).1 h3⟩
  have hgood : ∀ t, 0 ≤ t → t < T → ∀ s ∈ Icc 0 t, f s ≤ 1 / 2 := by
    intro t ht0 htT
    have hfc : ContinuousOn f (Icc 0 t) := prop95_on_bs_hfc hδ hR rfl hεpos rfl rfl rfl hcEL hcx
        hcEB rfl hεc t (B' := B') (EL := EL) (x := x) (EB := EB) (f := f)
    have hf0 : f 0 ≤ 1 := prop95_on_bs_hf0 hCL hCM hell rfl rfl hadef ha1 rfl hμ0 hKM hd3'
        hδ hR rfl hd3'' hδ1 hε0 rfl rfl rfl hEL0 hx0 hEB0 hKMs rfl (w := w) (lam := lam) (μ := μ)
        (B' := B') (EL := EL) (x := x) (EB := EB) (f := f)
    refine bootstrap_bs hfc hf0 fun t' ht' hle s hs ↦ ?_
    have hb := himpr t' ht'.1 (ht'.2.trans_lt htT) fun s hs ↦ hfBoot s (hle s hs)
    obtain ⟨hm, heb, -⟩ := hb s hs
    have hεs := hεpos s
    have hK := hKMs s hs.1
    have hqx : 0 ≤ δ ^ (-a) * exp (a * w * s) * x s ^ 2 := by positivity
    refine max_le (max_le ?_ ?_) ?_
    · rw [div_le_iff₀ (Real.rpow_pos_of_pos hεs _)]
      have e : B'.eps Q δ s = B'.eps Q δ s ^ (2 * ell) * B'.eps Q δ s ^ (1 - 2 * ell) := by
        rw [← Real.rpow_add hεs]; norm_num
      have h1 : EL s ≤ KM * B'.eps Q δ s := (le_add_of_nonneg_right hqx).trans hm
      rw [e, ← mul_assoc] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hK.trans (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2))
        (Real.rpow_pos_of_pos hεs (1 - 2 * ell)).le)
    · exact prop95_on_bs_step2 H CL CM C₀ rfl rfl hadef rfl rfl hR rfl W1 Fm rfl rfl hq hm hεs hK (w
        := w) (lam := lam) (μ := μ) (KM := KM) (B' := B') (EL := EL) (x := x)
    · rw [div_le_iff₀ (Real.rpow_pos_of_pos hδ _)]
      exact heb.trans (hEBfin.trans (mul_le_mul_of_nonneg_right (by norm_num : (3 / 8 : ℝ) ≤ 1 / 2)
        (Real.rpow_pos_of_pos hδ (2 * ell)).le))
  -- conclusions
  intro s hs
  have hf := hgood s hs.1 hs.2 s ⟨hs.1, le_rfl⟩
  have hboot : ∀ τ ∈ Icc 0 s, H.BootAt B' δ W1hat W1 Fm τ := fun τ hτ ↦
    hfBoot τ ((hgood s hs.1 hs.2 τ hτ).trans (by norm_num))
  obtain ⟨hm, -, hint⟩ := himpr s hs.1 hs.2 hboot s ⟨hs.1, le_rfl⟩
  have hεs := hεpos s
  have hC1 : CA ≤ max (max CA 0) (max (√KM) (1 / (2 * cB))) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : √KM ≤ max (max CA 0) (max (√KM) (1 / (2 * cB))) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hC3 : 1 / (2 * cB) ≤ max (max CA 0) (max (√KM) (1 / (2 * cB))) :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hA δ hδ hδ1 hR W1hat hW hball s hs.1).trans
      (mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hεs.le _))
  · exact prop95_on_bs_step3 H CL CM C₀ hell rfl rfl hadef rfl rfl hKM0 hδ hR rfl W1 Fm hεδ rfl rfl
      hq hs hm hεs hC2 (w := w) (lam := lam) (μ := μ) (KM := KM) (B' := B') (EL := EL) (x := x)
  · exact lt_of_div_le_half_bs (Real.rpow_pos_of_pos hεs _)
      ((le_max_left _ _).trans ((le_max_left _ _).trans hf))
  · exact lt_of_div_le_half_bs (Real.rpow_pos_of_pos hδ _) ((le_max_right _ _).trans hf)
  · exact prop95_on_bs_step4 hcB hδ hEBfin hint hC3

end KineticTheory.Implosion
