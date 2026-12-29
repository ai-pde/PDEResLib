import PDEResLib.KineticTheory.Implosion.Bootstrap.Prop96.DiffNonlin
import PDEResLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaBar.BarMacro

/-!
# The differential inequalities of the difference system (BCGJVY (9.80)–(9.81))

Part of `KineticTheory/Implosion/Bootstrap.lean`. Pointwise at `s > 0`, for the difference
`(W₁_Δ, F̃_{Δ,m})` of two solutions of (9.39) (`MacroStability.DiffSystem`) at the sibling
`B' = B.atScale Q δ hR`:

* `MacroStability.diff_mix_deriv_df` ((9.81)): `d/ds‖W₁_Δ‖²_{X^{2k}_{η_}} ≤ −2λ₁x² + C₂ε²xm + C₂Lx`
  (`x = ‖W₁_Δ‖_{X^{2k}_{η_}}`, `m = ‖W₂_Δ‖_{X^{2k+6}_{η_}}`, `L = ‖F̃_{Δ,m}‖_{Y^{2k+2}_{Λ,η_}}`);
* `MacroStability.diff_low_deriv_df` ((9.80)): `d/ds E_{k+1,Δ} ≤ −2λ₁E − (c/ε)L² + KG(E + m²) +
  Kε^{−2ℓ}(x² + m²)` with `G = ε⁻¹(‖F̃ᵃ_m‖² + ‖F̃ᵇ_m‖²)_{Y^{2k+2}_{Λ,η̄}} + ε^{1/3−4ℓ}` (9.78),
  given the bounds (9.70) of the two solutions at `s`.

These are the hypotheses `hX'`, `hE'` of `emix_deriv_df` (`DiffLyapunov.lean`).
-/

open MeasureTheory Real Set Finset Filter
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion


variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}

namespace MacroStability

/-- **(9.81)**: the `X^{2k}_{η_}` inequality for the difference system (no profile error). -/
theorem diff_mix_deriv_df (hQ : TransportAdmissible Q B.r) (H : MacroStability B Q Wt P) :
    ∃ δ₁ C2 : ℝ, 0 < δ₁ ∧ 0 ≤ C2 ∧ ∀ δ, 0 < δ → δ < δ₁ → ∀ (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)),
      let B' := B.atScale Q δ hR
      ∀ (Wa Wb W1a W1b : ℝ → MacroField) (Fma Fmb : ℝ → PhaseFn),
      H.DiffSystem B' δ Wa Wb W1a W1b Fma Fmb → ∀ s, 0 < s →
      ∃ D, HasDerivAt (fun τ ↦ H.X (2 * P.k) P.etaLow (W1a τ - W1b τ) ^ 2) D s ∧
        D ≤ -(2 * P.lam1) * H.X (2 * P.k) P.etaLow (W1a s - W1b s) ^ 2 +
          C2 * (B'.eps Q δ s) ^ 2 * H.X (2 * P.k) P.etaLow (W1a s - W1b s) *
            H.X (2 * P.k + 6) P.etaLow (H.A2 Wa s - H.A2 Wb s) +
          C2 * B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) P.etaLow
            (fun Y U ↦ Fma s Y U - Fmb s Y U) * H.X (2 * P.k) P.etaLow (W1a s - W1b s) := by
  obtain ⟨δ0, hδ0, hR01⟩ := H.exists_delta_R01
  have hηl := etaLow_le_etaBar_bs P
  obtain ⟨Ce, hCe⟩ := H.error P.k P.etaLow ⟨le_rfl, hηl⟩
  obtain ⟨Cn, hCn0, hCn⟩ := XnNorm_odd_le_bs Wt P.k P.etaLow
    (H.ϖ_pos (2 * P.k + 1) P.etaLow).le (H.ϖ_pos (2 * P.k + 6) P.etaLow)
  obtain ⟨Cc, hCc⟩ := B.cross_macro_loss Q Wt hQ (2 * P.k) (even_two_mul _) hηl P.ν
    (H.ϖ (2 * P.k) P.etaLow) P.ν_pos P.ν_le_one (H.ϖ_pos _ _)
  refine ⟨min δ0 1, 2 * (|Ce| * Cn + |Cc|), lt_min hδ0 one_pos, by positivity, ?_⟩
  intro δ hδ hδ1 hR B' Wa Wb W1a W1b Fma Fmb hD s hs
  have hδ0' : δ < δ0 := lt_of_lt_of_le hδ1 (min_le_left _ _)
  have hδle : δ ≤ 1 := (lt_of_lt_of_le hδ1 (min_le_right _ _)).le
  have hB : B.Sibling B' := ⟨rfl, rfl⟩
  obtain ⟨hε0, -, -, hRε⟩ := scale_facts_bs P hδ hδle hR hs.le
  obtain ⟨hder, hle⟩ := H.diff_mix_core_df hQ hB (hR01 δ hδ hδ0') hD hs
  refine ⟨_, hder, ?_⟩
  set η := P.etaLow
  set ε := B'.eps Q δ s
  -- the data
  set W1 := W1a s - W1b s with hW1
  set W2 := H.A2 Wa s - H.A2 Wb s with hW2
  set g : PhaseFn := fun Y U ↦ Fma s Y U - Fmb s Y U with hg
  have hW1r : IsMacroRegular η W1 := isMacroRegular_mono_bs hηl (hD.family.2.1 s).1
  have hW2r : IsMacroRegular η W2 := isMacroRegular_mono_bs hηl (hD.W2_regular s).1
  have hgl : IsPhaseRegular η g := isPhaseRegular_mono_bs hηl (hD.regular.isPhaseRegular s)
  have hmic : B'.projMicro s g = g := hD.micro s hs.le
  set x := H.X (2 * P.k) η W1 with hx
  set m := H.X (2 * P.k + 6) η W2 with hm
  set L := B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) η g with hL
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hL0 : 0 ≤ L := B'.YkLamNorm_nonneg_ml Q Wt _ _ _ _ _
  have hRpos : 0 ≤ B'.Rs s ^ (-B.r) := Real.rpow_nonneg (B'.Rs_pos s).le _
  -- `(L_{E,s} − L_E)W₂_Δ`
  have hb0 : H.X (2 * P.k) η (H.LEs B' s W2 - H.LE W2) ≤ |Ce| * Cn * ε ^ 2 * m := by
    have h := hCe B' hB s hs.le W2 (hD.W2_regular s).1 (hD.W2_regular s).2
    rw [sub_self, zero_div, add_zero] at h
    have h1 := hCn W2 hW2r
    have h10 : 0 ≤ XnNorm Wt (2 * P.k + 1) η (H.ϖ (2 * P.k + 1) η) W2 := Real.sqrt_nonneg _
    calc H.X (2 * P.k) η (H.LEs B' s W2 - H.LE W2)
        ≤ Ce * B'.Rs s ^ (-B.r) * XnNorm Wt (2 * P.k + 1) η (H.ϖ (2 * P.k + 1) η) W2 := h
      _ ≤ |Ce| * ε ^ 2 * (Cn * m) := by
          apply mul_le_mul (mul_le_mul (le_abs_self _) hRε hRpos (abs_nonneg _)) h1 h10
          positivity
      _ = |Ce| * Cn * ε ^ 2 * m := by ring
  -- the cross term (7.1c)
  have hc := hCc B' hB s hs.le W1 hW1r g hgl hmic
  have hfin : B'.YkLamNormSq Q Wt s P.ν (2 * P.k + 1 + 1) η g < ⊤ := by
    refine ENNReal.sum_lt_top.2 fun p _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    exact B'.YLamNormSq_lt_top_ml Q (B'.isPhaseRegular_Dab Wt hgl hs.le p.1 p.2) hs.le
  have hLs := YkLamNorm_le_succ_bs B' Q Wt s P.ν_pos P.ν_le_one (2 * P.k + 1) η hfin
  have hI0 : XnInner Wt (2 * P.k) η (H.ϖ (2 * P.k) η) W1 (B'.microForcing s g) ≤ |Cc| * L * x := by
    have hL1 : 0 ≤ B'.YkLamNorm Q Wt s P.ν (2 * P.k + 1) η g :=
      B'.YkLamNorm_nonneg_ml Q Wt _ _ _ _ _
    refine (le_abs_self _).trans (hc.trans ?_)
    calc Cc * B'.YkLamNorm Q Wt s P.ν (2 * P.k + 1) η g * XnNorm Wt (2 * P.k) η
          (H.ϖ (2 * P.k) η) W1 ≤ |Cc| * B'.YkLamNorm Q Wt s P.ν (2 * P.k + 1) η g * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hL1) hx0
      _ ≤ |Cc| * L * x := by gcongr
  have hb0x := mul_le_mul_of_nonneg_right hb0 hx0
  have e1 : 2 * (|Ce| * Cn + |Cc|) * ε ^ 2 * x * m =
      2 * (|Ce| * Cn * ε ^ 2 * m * x) + 2 * (|Cc| * ε ^ 2 * x * m) := by ring
  have e2 : 2 * (|Ce| * Cn + |Cc|) * L * x = 2 * (|Cc| * L * x) + 2 * (|Ce| * Cn * L * x) := by
    ring
  have p1 : 0 ≤ |Cc| * ε ^ 2 * x * m := by positivity
  have p2 : 0 ≤ |Ce| * Cn * L * x := by positivity
  rw [e1, e2]
  linarith

/-- The scalar bookkeeping of `diff_low_deriv_df` ((9.74)–(9.80)): the macro identity (`hZle`),
the micro identity (`hYle`), the bounds of `(L_{E,s} − L_E)W₂_Δ` (`hb2`, `hb0`), of the cross terms
(`h1`–`h3`, `h0`) and of the nonlinear term (`hY`) combine, by Young, to
`κ·2I + D ≤ −2λ₁E − 5u ε⁻¹L² + K G (E + m²) + K e (x² + m²)` (`e = ε^{−2ℓ}`). -/
theorem diff_low_scalar_df {κ ϖZ l1 lη u ε G e2l Es Zs Nd L x2 x m cx cd cl cc c2 c0 Ky Cm Iq2
    Iq0 Dm I2 I0 Z1 Z2 Z3 b2 b0 Nn Pn : ℝ}
    (hk1 : 1 ≤ κ) (hϖZ : 0 ≤ ϖZ) (hl1 : 0 < l1) (hl : l1 ≤ lη) (hu : 0 < u) (hε : 0 < ε)
    (hεG : ε ≤ G) (hεe : ε ≤ e2l) (hEs : Es = κ * Zs + Nd ^ 2) (hZd : Zs = x2 ^ 2 + ϖZ * x ^ 2)
    (hx2 : 0 ≤ x2) (hx : 0 ≤ x) (_hm : 0 ≤ m) (_hL : 0 ≤ L) (_hNd : 0 ≤ Nd)
    (hcx : 0 ≤ cx) (hcd : 0 ≤ cd) (hcl : 0 ≤ cl) (hcc : 0 ≤ cc) (hc2 : 0 ≤ c2) (hc0 : 0 ≤ c0)
    (_hKy : 0 ≤ Ky)
    (hZle : Iq2 + ϖZ * Iq0 ≤ -l1 * Zs + b2 * x2 + ϖZ * (b0 * x) + I2 + ϖZ * I0)
    (hYle : 1 / 2 * Dm + (2 * lη - Cm * ε) * Nd ^ 2 + 5 * u * (ε⁻¹ * L ^ 2) ≤
      -(Z1 + Z2 + Z3) + ε⁻¹ * Nn)
    (hb2 : b2 ≤ c2 * ε * m) (hb0 : b0 ≤ c0 * ε * m)
    (h1 : κ * I2 - Z1 ≤ cx * x2 * L) (h2 : -Z2 ≤ cd * x2 * L) (h3 : -Z3 ≤ cl * m * L)
    (h0 : I0 ≤ cc * x * L) (hN : Nn ≤ Pn)
    (hY : ε⁻¹ * Pn ≤ 2 * u * (ε⁻¹ * L ^ 2) + Ky * (G * (Es + m ^ 2) + e2l * (x ^ 2 + m ^ 2))) :
    κ * (2 * (Iq2 + ϖZ * Iq0)) + Dm ≤ -(2 * l1) * Es - 5 * u * (ε⁻¹ * L ^ 2) +
      (2 * Ky + 3 / (4 * u) * ((2 * (cx + cd)) ^ 2 + (2 * cl) ^ 2 + (2 * κ * ϖZ * cc) ^ 2) +
        2 * κ * c2 + 2 * κ * ϖZ * c0 + 2 * |Cm|) * G * (Es + m ^ 2) +
      (2 * Ky + 3 / (4 * u) * ((2 * (cx + cd)) ^ 2 + (2 * cl) ^ 2 + (2 * κ * ϖZ * cc) ^ 2) +
        2 * κ * c2 + 2 * κ * ϖZ * c0 + 2 * |Cm|) * e2l * (x ^ 2 + m ^ 2) := by
  have hκ0 : 0 ≤ κ := by linarith
  have hεi : 0 < ε⁻¹ := inv_pos.2 hε
  have hG0 : 0 ≤ G := hε.le.trans hεG
  have he0 : 0 ≤ e2l := hε.le.trans hεe
  have hZ0 : 0 ≤ Zs := by rw [hZd]; positivity
  have hx2E : x2 ^ 2 ≤ Es := by
    have h1 : x2 ^ 2 ≤ Zs := by rw [hZd]; have := mul_nonneg hϖZ (sq_nonneg x); linarith
    have h2 : Zs ≤ κ * Zs := le_mul_of_one_le_left hZ0 hk1
    rw [hEs]; have := sq_nonneg Nd; linarith
  have hNdE : Nd ^ 2 ≤ Es := by rw [hEs]; have := mul_nonneg hκ0 hZ0; linarith
  have hEs0 : 0 ≤ Es := (sq_nonneg Nd).trans hNdE
  -- Young for the `L`-terms
  obtain ⟨a1, ha1⟩ : ∃ a, a = 2 * (cx + cd) := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a, a = 2 * cl := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ a, a = 2 * κ * ϖZ * cc := ⟨_, rfl⟩
  rw [← ha1, ← ha2, ← ha3]
  have ha10 : 0 ≤ a1 := by rw [ha1]; positivity
  have ha20 : 0 ≤ a2 := by rw [ha2]; positivity
  have ha30 : 0 ≤ a3 := by rw [ha3]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = a1 * x2 + a2 * m + a3 * x := ⟨_, rfl⟩
  have hyA := young_eps_half (C := 1) (N := A) (L := L) hu hε
  have hA2 : A ^ 2 ≤ 3 * ((a1 * x2) ^ 2 + (a2 * m) ^ 2 + (a3 * x) ^ 2) := by
    have := sq_nonneg (a1 * x2 - a2 * m)
    have := sq_nonneg (a1 * x2 - a3 * x)
    have := sq_nonneg (a2 * m - a3 * x)
    rw [hA]; linarith
  have hA2' : (a1 * x2) ^ 2 ≤ a1 ^ 2 * Es := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left hx2E (sq_nonneg _)
  have hq1 : 1 ^ 2 / (4 * u) * ε * A ^ 2 ≤ 3 / (4 * u) * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) *
      (G * (Es + m ^ 2) + e2l * (x ^ 2 + m ^ 2)) := by
    have hk : 0 ≤ 1 / (4 * u) * ε := by positivity
    have s1 : A ^ 2 ≤ 3 * (a1 ^ 2 * Es + a2 ^ 2 * m ^ 2 + a3 ^ 2 * x ^ 2) := by
      have e : (a2 * m) ^ 2 = a2 ^ 2 * m ^ 2 := by ring
      have e' : (a3 * x) ^ 2 = a3 ^ 2 * x ^ 2 := by ring
      rw [e, e'] at hA2; linarith
    have s2 : ε * (a1 ^ 2 * Es + a2 ^ 2 * m ^ 2 + a3 ^ 2 * x ^ 2) ≤
        (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (G * (Es + m ^ 2) + e2l * (x ^ 2 + m ^ 2)) := by
      have t1 := mul_le_mul_of_nonneg_right hεG (mul_nonneg (sq_nonneg a1) hEs0)
      have t2 := mul_le_mul_of_nonneg_right hεG (mul_nonneg (sq_nonneg a2) (sq_nonneg m))
      have t3 := mul_le_mul_of_nonneg_right hεe (mul_nonneg (sq_nonneg a3) (sq_nonneg x))
      have p1 : 0 ≤ (a2 ^ 2 + a3 ^ 2) * (G * Es) := by positivity
      have p2 : 0 ≤ (a1 ^ 2 + a3 ^ 2) * (G * m ^ 2) := by positivity
      have p3 : 0 ≤ (a1 ^ 2 + a2 ^ 2) * (e2l * x ^ 2) := by positivity
      have p4 : 0 ≤ (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (e2l * m ^ 2) := by positivity
      linarith
    have t1 := mul_le_mul_of_nonneg_left s1 hk
    have t2 := mul_le_mul_of_nonneg_left s2 (by positivity : (0 : ℝ) ≤ 3 / (4 * u))
    have e : 1 ^ 2 / (4 * u) * ε * A ^ 2 = 1 / (4 * u) * ε * A ^ 2 := by ring
    have e2 : 1 / (4 * u) * ε * (3 * (a1 ^ 2 * Es + a2 ^ 2 * m ^ 2 + a3 ^ 2 * x ^ 2)) =
        3 / (4 * u) * (ε * (a1 ^ 2 * Es + a2 ^ 2 * m ^ 2 + a3 ^ 2 * x ^ 2)) := by ring
    rw [e]
    calc 1 / (4 * u) * ε * A ^ 2
        ≤ 1 / (4 * u) * ε * (3 * (a1 ^ 2 * Es + a2 ^ 2 * m ^ 2 + a3 ^ 2 * x ^ 2)) := t1
      _ = _ := e2
      _ ≤ _ := t2
      _ = _ := by ring
  have eu : u / ε * L ^ 2 = u * (ε⁻¹ * L ^ 2) := by rw [div_eq_mul_inv]; ring
  rw [eu] at hyA
  -- the `(L_{E,s} − L_E)W₂` terms
  have hq2 : 2 * κ * (b2 * x2) ≤ 2 * κ * c2 * (G * (Es + m ^ 2)) := by
    have t1 : b2 * x2 ≤ c2 * ε * m * x2 := mul_le_mul_of_nonneg_right hb2 hx2
    have t2 : 2 * (m * x2) ≤ m ^ 2 + Es := by
      have := sq_nonneg (m - x2); linarith
    have t3 : ε * (m ^ 2 + Es) ≤ G * (Es + m ^ 2) := by
      have := mul_le_mul_of_nonneg_right hεG (by positivity : (0 : ℝ) ≤ m ^ 2 + Es); linarith
    have t4 : 2 * (c2 * ε * m * x2) ≤ c2 * (G * (Es + m ^ 2)) := by
      have := mul_le_mul_of_nonneg_left t2 (mul_nonneg hc2 hε.le)
      have := mul_le_mul_of_nonneg_left t3 hc2
      linarith
    have := mul_le_mul_of_nonneg_left t1 hκ0
    have := mul_le_mul_of_nonneg_left t4 hκ0
    have : 0 ≤ κ * (c2 * (G * (Es + m ^ 2))) := by positivity
    linarith
  have hq0 : 2 * κ * (ϖZ * (b0 * x)) ≤
      2 * κ * ϖZ * c0 * (G * (Es + m ^ 2) + e2l * (x ^ 2 + m ^ 2)) := by
    have t1 : b0 * x ≤ c0 * ε * m * x := mul_le_mul_of_nonneg_right hb0 hx
    have t2 : 2 * (m * x) ≤ m ^ 2 + x ^ 2 := by have := sq_nonneg (m - x); linarith
    have t3 : ε * (m ^ 2 + x ^ 2) ≤ G * (Es + m ^ 2) + e2l * (x ^ 2 + m ^ 2) := by
      have s1 := mul_le_mul_of_nonneg_right hεe (by positivity : (0 : ℝ) ≤ x ^ 2 + m ^ 2)
      have : 0 ≤ G * (Es + m ^ 2) := by positivity
      linarith
    have t4 : 2 * (c0 * ε * m * x) ≤ c0 * (G * (Es + m ^ 2) + e2l * (x ^ 2 + m ^ 2)) := by
      have := mul_le_mul_of_nonneg_left t2 (mul_nonneg hc0 hε.le)
      have := mul_le_mul_of_nonneg_left t3 hc0
      linarith
    have hkϖ : 0 ≤ κ * ϖZ := mul_nonneg hκ0 hϖZ
    have := mul_le_mul_of_nonneg_left t1 hkϖ
    have := mul_le_mul_of_nonneg_left t4 hkϖ
    have : 0 ≤ κ * ϖZ * (c0 * (G * (Es + m ^ 2) + e2l * (x ^ 2 + m ^ 2))) := by positivity
    linarith
  -- the `C ε` term of Theorem 6.3
  have hqm : 2 * (Cm * ε * Nd ^ 2) ≤ 2 * |Cm| * (G * (Es + m ^ 2)) := by
    have h0 : 0 ≤ ε * Nd ^ 2 := by positivity
    have t1 : Cm * (ε * Nd ^ 2) ≤ |Cm| * (ε * Nd ^ 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self Cm) h0
    have t2 : ε * Nd ^ 2 ≤ G * (Es + m ^ 2) := by
      have := mul_le_mul hεG hNdE (sq_nonneg _) hG0
      have : 0 ≤ G * m ^ 2 := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left t2 (abs_nonneg Cm)
    linarith
  -- the rates
  have hrate : -(4 * lη) * Nd ^ 2 ≤ -(2 * l1) * Nd ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hEl : l1 * Es = l1 * (κ * Zs) + l1 * Nd ^ 2 := by rw [hEs]; ring
  have hNN := mul_le_mul_of_nonneg_left hN hεi.le
  have hκZ : κ * (l1 * Zs) = l1 * (κ * Zs) := by ring
  have hc0' : κ * (ϖZ * I0) ≤ κ * (ϖZ * (cc * x * L)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0 hϖZ) hκ0
  have hAL : A * L = a1 * x2 * L + a2 * m * L + a3 * x * L := by rw [hA]; ring
  have hcr : 2 * (κ * I2 - Z1) + 2 * (-Z2) + 2 * (-Z3) + 2 * (κ * (ϖZ * I0)) ≤ A * L := by
    rw [hAL, ha1, ha2, ha3]
    have e : 2 * (κ * (ϖZ * (cc * x * L))) = 2 * κ * ϖZ * cc * x * L := by ring
    linarith
  have hGE : 0 ≤ G * (Es + m ^ 2) := by positivity
  have heE : 0 ≤ e2l * (x ^ 2 + m ^ 2) := by positivity
  have hfin : (2 * Ky + 3 / (4 * u) * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) + 2 * κ * c2 + 2 * κ * ϖZ * c0 +
      2 * |Cm|) * G * (Es + m ^ 2) + (2 * Ky + 3 / (4 * u) * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) +
      2 * κ * c2 + 2 * κ * ϖZ * c0 + 2 * |Cm|) * e2l * (x ^ 2 + m ^ 2) =
      2 * Ky * (G * (Es + m ^ 2) + e2l * (x ^ 2 + m ^ 2)) +
      3 / (4 * u) * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (G * (Es + m ^ 2) + e2l * (x ^ 2 + m ^ 2)) +
      2 * κ * c2 * (G * (Es + m ^ 2)) + 2 * κ * c2 * (e2l * (x ^ 2 + m ^ 2)) +
      2 * κ * ϖZ * c0 * (G * (Es + m ^ 2) + e2l * (x ^ 2 + m ^ 2)) +
      2 * |Cm| * (G * (Es + m ^ 2)) + 2 * |Cm| * (e2l * (x ^ 2 + m ^ 2)) := by ring
  have p1 : 0 ≤ 2 * κ * c2 * (e2l * (x ^ 2 + m ^ 2)) := by positivity
  have p2 : 0 ≤ 2 * |Cm| * (e2l * (x ^ 2 + m ^ 2)) := by positivity
  have hS := mul_le_mul_of_nonneg_left hZle (by positivity : (0 : ℝ) ≤ 2 * κ)
  linarith [hS, hYle, hcr, hyA, hq1, hq2, hq0, hqm, hrate, hNN, hY, p1, p2, hEl, hfin]

/-- The error of the profile operators: `‖(L_{E,s} − L_E)W‖ ≤ C ε ‖W‖_{X^{2k+6}_{η_}}` in the two
norms of the energy, if `R_s^{-r} ≤ ε`. -/
private theorem exists_X_LEs_sub_LE_le (H : MacroStability B Q Wt P) :
    ∃ c2 c0 : ℝ, 0 ≤ c2 ∧ 0 ≤ c0 ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ ε, 0 < ε →
      B'.Rs s ^ (-B.r) ≤ ε → ∀ W, IsMacroRegular (etaBar B.r) W → IsRadialMacro W →
      H.X (2 * P.k + 2) P.etaLow (H.LEs B' s W - H.LE W) ≤ c2 * ε * H.X (2 * P.k + 6) P.etaLow W ∧
      H.X (2 * P.k) P.etaLow (H.LEs B' s W - H.LE W) ≤ c0 * ε * H.X (2 * P.k + 6) P.etaLow W := by
  have hηl := etaLow_le_etaBar_bs P
  obtain ⟨Ce2, hCe2⟩ := H.error (P.k + 1) P.etaLow ⟨le_rfl, hηl⟩
  obtain ⟨Ce0, hCe0⟩ := H.error P.k P.etaLow ⟨le_rfl, hηl⟩
  obtain ⟨Co3, hCo30, hCo3⟩ := XnNorm_odd_le_gen_lw Wt (P.k + 1) 2 (by norm_num) P.etaLow
    (H.ϖ_pos (2 * (P.k + 1) + 1) P.etaLow).le (H.ϖ_pos (2 * P.k + 6) P.etaLow)
  obtain ⟨Co1, hCo10, hCo1⟩ := XnNorm_odd_le_bs Wt P.k P.etaLow
    (H.ϖ_pos (2 * P.k + 1) P.etaLow).le (H.ϖ_pos (2 * P.k + 6) P.etaLow)
  refine ⟨|Ce2| * Co3, |Ce0| * Co1, by positivity, by positivity,
    fun B' hB s hs ε hε hR W hW hWr ↦ ?_⟩
  have hRpos : 0 ≤ B'.Rs s ^ (-B.r) := Real.rpow_nonneg (B'.Rs_pos s).le _
  have key : ∀ {c C a x m : ℝ}, 0 ≤ x → x ≤ C * m → a ≤ c * B'.Rs s ^ (-B.r) * x →
      a ≤ |c| * C * ε * m := fun {c C a x m} hx hxm ha ↦ by
    calc a ≤ c * B'.Rs s ^ (-B.r) * x := ha
      _ ≤ |c| * ε * (C * m) :=
          mul_le_mul (mul_le_mul (le_abs_self _) hR hRpos (abs_nonneg _)) hxm hx
            (mul_nonneg (abs_nonneg _) hε.le)
      _ = _ := by ring
  have hWl := isMacroRegular_mono_bs hηl hW
  have h2 := hCe2 B' hB s hs W hW hWr
  have h0 := hCe0 B' hB s hs W hW hWr
  rw [sub_self, zero_div, add_zero] at h2 h0
  exact ⟨key (Real.sqrt_nonneg _) (hCo3 W hWl) h2, key (Real.sqrt_nonneg _) (hCo1 W hWl) h0⟩

/-- **The cross terms**: the pairing of the micro equation with the macroscopic forcing of
`W₁ + W₂` splits into `Z₁ + Z₂ + Z₃`, where `Z₁` cancels the pairing of `W₁` with the microscopic
forcing up to terms bounded by the dissipation. -/
private theorem exists_cross_terms_le (hQ : TransportAdmissible Q B.r)
    (H : MacroStability B Q Wt P) :
    ∃ cx cd cl cc : ℝ, 0 ≤ cx ∧ 0 ≤ cd ∧ 0 ≤ cl ∧ 0 ≤ cc ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
      ∀ W1 W2, IsMacroRegular P.etaLow W1 → IsMacroRegular P.etaLow W2 →
      ∀ g, IsPhaseRegular P.etaLow g → B'.projMicro s g = g → ∃ Z1 Z2 Z3 : ℝ,
        B'.YkInner Wt s P.ν (2 * P.k + 2) P.etaLow (B'.macroForcing s (B'.FM s (W1 + W2))) g =
          Z1 + Z2 + Z3 ∧
        kappa * XnInner Wt (2 * P.k + 2) P.etaLow (H.ϖ (2 * P.k + 2) P.etaLow) W1
          (B'.microForcing s g) - Z1 ≤ cx * H.X (2 * P.k + 2) P.etaLow W1 *
            B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) P.etaLow g ∧
        -Z2 ≤ cd * H.X (2 * P.k + 2) P.etaLow W1 *
          B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) P.etaLow g ∧
        -Z3 ≤ cl * H.X (2 * P.k + 6) P.etaLow W2 *
          B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) P.etaLow g ∧
        XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) W1 (B'.microForcing s g) ≤
          cc * H.X (2 * P.k) P.etaLow W1 *
            B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) P.etaLow g := by
  have hηl := etaLow_le_etaBar_bs P
  have hν0 := P.ν_pos
  have hν1 := P.ν_le_one
  set η := P.etaLow
  set k' := 2 * P.k + 2 with hk'
  have hk'e : Even k' := ⟨P.k + 1, by rw [hk']; ring⟩
  obtain ⟨Cx, hCx⟩ := B.cross_cancellation Q Wt hQ k' hk'e (by omega) hηl P.ν (H.ϖ k' η) hν0 hν1
    (H.ϖ_pos _ _)
  obtain ⟨Cd, hCd⟩ := B.cross_dM Q Wt hQ k' hk'e hηl P.ν (H.ϖ k' η) hν0 hν1 (H.ϖ_pos _ _)
  obtain ⟨Cl, hCl⟩ := B.cross_micro_loss Q Wt hQ k' hk'e hηl P.ν (H.ϖ (k' + 1) η) hν0 hν1
    (H.ϖ_pos _ _)
  obtain ⟨Cc, hCc⟩ := B.cross_macro_loss Q Wt hQ (2 * P.k) (even_two_mul _) hηl P.ν
    (H.ϖ (2 * P.k) η) hν0 hν1 (H.ϖ_pos _ _)
  obtain ⟨Co3, hCo30, hCo3⟩ := XnNorm_odd_le_gen_lw Wt (P.k + 1) 2 (by norm_num) η
    (H.ϖ_pos (2 * (P.k + 1) + 1) η).le (H.ϖ_pos (2 * P.k + 6) η)
  refine ⟨|Cx|, |Cd|, |Cl| * Co3, |Cc|, abs_nonneg _, abs_nonneg _, by positivity, abs_nonneg _,
    fun B' hB s hs W1 W2 hW1 hW2 g hg hmic ↦ ?_⟩
  set L := B'.YkLamNorm Q Wt s P.ν k' η g
  have hL0 : 0 ≤ L := B'.YkLamNorm_nonneg_ml Q Wt _ _ _ _ _
  have key : ∀ {c x : ℝ}, 0 ≤ x → c * x * L ≤ |c| * x * L := fun hx ↦
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hx) hL0
  have hX3 : XnNorm Wt (k' + 1) η (H.ϖ (k' + 1) η) W2 ≤ Co3 * H.X (2 * P.k + 6) η W2 := hCo3 W2 hW2
  have hfin : B'.YkLamNormSq Q Wt s P.ν (2 * P.k + 1 + 1) η g < ⊤ := by
    refine ENNReal.sum_lt_top.2 fun p _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    exact B'.YLamNormSq_lt_top_ml Q (B'.isPhaseRegular_Dab Wt hg hs p.1 p.2) hs
  have hLs := YkLamNorm_le_succ_bs B' Q Wt s hν0 hν1 (2 * P.k + 1) η hfin
  refine ⟨_, _, _, ?_, (le_abs_self _).trans ((hCx B' hB s hs W1 hW1 g hg hmic).trans
    (key (Real.sqrt_nonneg _))), (neg_le_abs _).trans ((hCd B' hB s hs W1 hW1 g hg hmic).trans
      (key (Real.sqrt_nonneg _))), (neg_le_abs _).trans
        ((hCl B' hB s hs W2 hW2 g hg hmic).trans ?_),
    (le_abs_self _).trans ((hCc B' hB s hs W1 hW1 g hg hmic).trans ?_)⟩
  · rw [Background.CrossAux.YkInner_macroForcing_split B' Wt hs P.ν k'
      (Background.isMacroRegular_add_bs hW1 hW2) hg]
    exact B'.YkInner_macroForcing_add_lw Wt hs P.ν k' hW1 hW2 hg
  · calc Cl * L * XnNorm Wt (k' + 1) η (H.ϖ (k' + 1) η) W2
        ≤ |Cl| * L * (Co3 * H.X (2 * P.k + 6) η W2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hL0) hX3 (Real.sqrt_nonneg _)
            (mul_nonneg (abs_nonneg _) hL0)
      _ = _ := by ring
  · calc Cc * B'.YkLamNorm Q Wt s P.ν (2 * P.k + 1) η g * XnNorm Wt (2 * P.k) η
          (H.ϖ (2 * P.k) η) W1 ≤ |Cc| * L * H.X (2 * P.k) η W1 :=
          mul_le_mul (mul_le_mul (le_abs_self _) hLs
            (B'.YkLamNorm_nonneg_ml Q Wt _ _ _ _ _) (abs_nonneg _)) le_rfl (Real.sqrt_nonneg _)
            (mul_nonneg (abs_nonneg _) hL0)
      _ = _ := by ring

/-- **The nonlinear term** of the difference system: `ε⁻¹ ⟨N_Δ, g⟩` is absorbed by the dissipation
`u ε⁻¹ L²` up to the terms `G(E + m²)` and `ε^{-2ℓ}(x² + m²)`, for `δ` small. -/
private theorem exists_nonlinDiff_le (E : B.CollisionYEstimates Q Wt) (H : MacroStability B Q Wt P)
    (hEta : E.etaLow = P.etaLow) (hk22 : 22 ≤ 2 * P.k + 2) {Kb : ℝ} (hKb : 0 ≤ Kb) {u : ℝ}
    (hu : 0 < u) :
    ∃ d Ky : ℝ, 0 < d ∧ 0 ≤ Ky ∧ ∀ δ, 0 < δ → δ < d → ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
      ∀ ε, 0 < ε → ε ≤ 1 → ∀ (a b g : PhaseFn) (wA wB W1 W2 : MacroField) (e : ℝ),
      IsPhaseRegular (etaBar B.r) a → IsPhaseRegular (etaBar B.r) b →
      IsPhaseRegular (etaBar B.r) g → IsMacroRegular (etaBar B.r) wA →
      IsMacroRegular (etaBar B.r) wB → IsMacroRegular (etaBar B.r) W1 →
      IsMacroRegular (etaBar B.r) W2 →
      B'.YkNorm Wt s P.ν (2 * P.k + 2) (etaBar B.r) b + H.X (2 * P.k + 2) (etaBar B.r) wA +
        H.X (2 * P.k + 2) (etaBar B.r) wB ≤ 3 * δ ^ ell →
      H.X (2 * P.k + 2) P.etaLow wA + H.X (2 * P.k + 2) P.etaLow wB ≤ Kb * ε ^ (1 / 2 - ell) →
      H.X (2 * P.k) P.etaLow wA + H.X (2 * P.k) P.etaLow wB ≤ Kb * ε ^ (2 / 3 - ell) →
      B'.YkNorm Wt s P.ν (2 * P.k + 2) P.etaLow g ^ 2 ≤ e →
      H.X (2 * P.k + 2) P.etaLow W1 ^ 2 ≤ e →
      ε⁻¹ * |B'.YkInner Wt s P.ν (2 * P.k + 2) P.etaLow
          (B'.nonlinDiff_df Q s a (B'.FM s wA) b (B'.FM s wB) g (B'.FM s (W1 + W2))) g| ≤
        2 * u * (ε⁻¹ * B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) P.etaLow g ^ 2) +
        Ky * ((ε⁻¹ * (B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) (etaBar B.r) a ^ 2 +
            B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) (etaBar B.r) b ^ 2) + ε ^ (1 / 3 - 4 * ell)) *
          (e + H.X (2 * P.k + 6) P.etaLow W2 ^ 2) + ε ^ (-(2 * ell)) *
            (H.X (2 * P.k) P.etaLow W1 ^ 2 + H.X (2 * P.k + 6) P.etaLow W2 ^ 2)) := by
  have hηl := etaLow_le_etaBar_bs P
  obtain ⟨CN, hCN0, hCN⟩ := H.nonlinDiff_pairing_le_df E hEta hk22
  obtain ⟨Cn2, hCn20, hCn2⟩ := XnNorm_even_le_bs Wt (P.k + 1) 2 P.etaLow
    (H.ϖ_pos (2 * P.k + 2) P.etaLow).le (H.ϖ_pos (2 * P.k + 6) P.etaLow)
  obtain ⟨Cz, hCz0, hCz⟩ := XnNorm_even_le_bs Wt P.k 3 P.etaLow
    (H.ϖ_pos (2 * P.k) P.etaLow).le (H.ϖ_pos (2 * P.k + 6) P.etaLow)
  obtain ⟨d1, hd1, hd1'⟩ := exists_small_rpow_bs (A := 3 * CN / u) (p := ell) (by positivity)
    (by norm_num [ell])
  set K := Kb + 2 + Cn2 + Cz with hK
  refine ⟨d1, 2 * CN ^ 2 * K ^ 2 * (1 + K ^ 2) / u, hd1, by positivity, ?_⟩
  intro δ hδ hδd B' hB s hs ε hε0 hε1 a b g wA wB W1 W2 e ha hb hg hwA hwB hW1 hW2 hS hPl hP4 hge
    hxe
  have hW1r := isMacroRegular_mono_bs hηl hW1
  have hW2r := isMacroRegular_mono_bs hηl hW2
  have he0 : 0 ≤ e := (sq_nonneg _).trans hge
  have hx : 0 ≤ H.X (2 * P.k) P.etaLow W1 := Real.sqrt_nonneg _
  have hm : 0 ≤ H.X (2 * P.k + 6) P.etaLow W2 := Real.sqrt_nonneg _
  have hNd : B'.YkNorm Wt s P.ν (2 * P.k + 2) P.etaLow g ≤ √e := Real.le_sqrt_of_sq_le hge
  have hYD : H.X (2 * P.k + 2) P.etaLow (W1 + W2) ≤ √e + Cn2 * H.X (2 * P.k + 6) P.etaLow W2 :=
    (XnNorm_add_le_bs Wt (P.k + 1) P.etaLow (H.ϖ_pos _ _).le hW1r hW2r).trans
      (add_le_add (Real.le_sqrt_of_sq_le hxe) (hCn2 W2 hW2r))
  have hYD4 : H.X (2 * P.k) P.etaLow (W1 + W2) ≤ H.X (2 * P.k) P.etaLow W1 +
      Cz * H.X (2 * P.k + 6) P.etaLow W2 :=
    (XnNorm_add_le_bs Wt P.k P.etaLow (H.ϖ_pos _ _).le hW1r hW2r).trans
      (add_le_add le_rfl (hCz W2 hW2r))
  have key : ∀ {c₁ c₂ y z : ℝ}, 0 ≤ y → 0 ≤ z → c₁ ≤ K → c₂ ≤ K → c₁ * y + c₂ * z ≤ K * (y + z) :=
    fun hy hz h₁ h₂ ↦ (add_le_add (mul_le_mul_of_nonneg_right h₁ hy)
      (mul_le_mul_of_nonneg_right h₂ hz)).trans_eq (mul_add _ _ _).symm
  refine inv_mul_le_two_mul_inv_mul_sq_add_df hε0 hε1 hu hCN0 (by positivity)
    (B'.YkNorm_nonneg_ml Wt _ _ _ _ _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) he0 hx hm
    (hCN B' hB s hs a b g wA wB (W1 + W2) ha hb hg hwA hwB
      (Background.isMacroRegular_add_bs hW1 hW2)) ?_
    (hPl.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hε0.le _)))
    (hP4.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hε0.le _)))
    ((add_le_add hNd hYD).trans ?_) (hYD.trans ?_) (hYD4.trans ?_)
  · have h1 := hd1' δ hδ hδd
    have h2 := mul_le_mul_of_nonneg_left hS hCN0
    rw [show 3 * CN / u * δ ^ ell = (CN * (3 * δ ^ ell)) / u by ring, div_le_iff₀ hu] at h1
    linarith
  · linarith [key (c₁ := 2) (c₂ := Cn2) (Real.sqrt_nonneg e) hm (by linarith) (by linarith)]
  · linarith [key (c₁ := 1) (c₂ := Cn2) (Real.sqrt_nonneg e) hm (by linarith) (by linarith)]
  · linarith [key (c₁ := 1) (c₂ := Cz) hx hm (by linarith) (by linarith)]

/-- **(9.80)**: the `E_{k+1,η_}` inequality for the difference system. Given the bounds (9.70) of
the two solutions at `s` (in the form: `‖F̃ᵇ_m‖_{Y_{η̄}} + ‖W^a‖_{X_{η̄}} + ‖W^b‖_{X_{η̄}} ≤ 3δ^ℓ`
(from (9.70c)), `‖W^a‖_{X^{2k+2}_{η_}} + ‖W^b‖_{X^{2k+2}_{η_}} ≤ K_bε^{1/2−ℓ}`,
`‖W^a‖_{X^{2k}_{η_}} + ‖W^b‖_{X^{2k}_{η_}} ≤ K_bε^{2/3−ℓ}` (from (9.70a)–(9.70b)), with
`W^α = W₁^α + W₂^α`), for `δ` small,
`d/ds E_{k+1,Δ} ≤ −2λ₁E − (c/ε)L² + KG(E + m²) + Kε^{−2ℓ}(x² + m²)`,
`G = ε⁻¹(L_a² + L_b²) + ε^{1/3−4ℓ}`, `L_α = ‖F̃^α_m‖_{Y^{2k+2}_{Λ,η̄}}`. -/
theorem diff_low_deriv_df (hQ : TransportAdmissible Q B.r) (E : B.CollisionYEstimates Q Wt)
    (H : MacroStability B Q Wt P) (hEta : E.etaLow = P.etaLow) (hν : P.NuAdmissible Wt E.Cγ)
    (hk22 : 22 ≤ 2 * P.k + 2) (hgain : Q.gain ≤ 6) (Kb : ℝ) (hKb : 0 ≤ Kb) :
    ∃ δ₁ c K : ℝ, 0 < δ₁ ∧ 0 < c ∧ 0 ≤ K ∧ ∀ δ, 0 < δ → δ < δ₁ →
      ∀ (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)),
      let B' := B.atScale Q δ hR
      ∀ (Wa Wb W1a W1b : ℝ → MacroField) (Fma Fmb : ℝ → PhaseFn),
      H.DiffSystem B' δ Wa Wb W1a W1b Fma Fmb → ∀ s, 0 < s →
      IsPhaseRegular (etaBar B.r) (Fma s) → IsPhaseRegular (etaBar B.r) (Fmb s) →
      IsMacroRegular (etaBar B.r) (W1a s + H.A2 Wa s) →
      IsMacroRegular (etaBar B.r) (W1b s + H.A2 Wb s) →
      B'.YkNorm Wt s P.ν (2 * P.k + 2) (etaBar B.r) (Fmb s) +
          H.X (2 * P.k + 2) (etaBar B.r) (W1a s + H.A2 Wa s) +
          H.X (2 * P.k + 2) (etaBar B.r) (W1b s + H.A2 Wb s) ≤ 3 * δ ^ ell →
      H.X (2 * P.k + 2) P.etaLow (W1a s + H.A2 Wa s) +
          H.X (2 * P.k + 2) P.etaLow (W1b s + H.A2 Wb s) ≤
        Kb * (B'.eps Q δ s) ^ (1 / 2 - ell) →
      H.X (2 * P.k) P.etaLow (W1a s + H.A2 Wa s) + H.X (2 * P.k) P.etaLow (W1b s + H.A2 Wb s) ≤
        Kb * (B'.eps Q δ s) ^ (2 / 3 - ell) →
      ∃ D, HasDerivAt (fun τ ↦ H.energyLow B' τ (W1a τ - W1b τ)
          (fun Y U ↦ Fma τ Y U - Fmb τ Y U)) D s ∧
        D ≤ -(2 * P.lam1) * H.energyLow B' s (W1a s - W1b s)
              (fun Y U ↦ Fma s Y U - Fmb s Y U) -
            c / B'.eps Q δ s * B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) P.etaLow
              (fun Y U ↦ Fma s Y U - Fmb s Y U) ^ 2 +
            K * ((B'.eps Q δ s)⁻¹ *
                (B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) (etaBar B.r) (Fma s) ^ 2 +
                  B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) (etaBar B.r) (Fmb s) ^ 2) +
              (B'.eps Q δ s) ^ (1 / 3 - 4 * ell)) *
              (H.energyLow B' s (W1a s - W1b s) (fun Y U ↦ Fma s Y U - Fmb s Y U) +
                H.X (2 * P.k + 6) P.etaLow (H.A2 Wa s - H.A2 Wb s) ^ 2) +
            K * (B'.eps Q δ s) ^ (-(2 * ell)) *
              (H.X (2 * P.k) P.etaLow (W1a s - W1b s) ^ 2 +
                H.X (2 * P.k + 6) P.etaLow (H.A2 Wa s - H.A2 Wb s) ^ 2) := by
  have hν0 := P.ν_pos
  have hν1 := P.ν_le_one
  have hηl : P.etaLow ≤ etaBar B.r := etaLow_le_etaBar_bs P
  have hCγ := E.Cγ_pos
  have hϖZ := H.ϖZ_pos
  have hk1 : (1 : ℝ) ≤ kappa := by unfold kappa; norm_num
  have hk0 : (0 : ℝ) ≤ kappa := zero_le_one.trans hk1
  obtain ⟨u, hu⟩ : ∃ u, u = E.Cγ / 30 := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  -- the constants
  obtain ⟨δ0, hδ0, hR01⟩ := H.exists_delta_R01
  obtain ⟨Cm, hCm⟩ := H.diff_micro_core_df hQ hgain hCγ hν0 hν1 (2 * P.k + 2) hηl hν.1
  obtain ⟨c2, c0, hc2, hc0, herr⟩ := exists_X_LEs_sub_LE_le H
  obtain ⟨cx, cd, cl, cc, hcx, hcd, hcl, hcc, hcross⟩ := exists_cross_terms_le hQ H
  obtain ⟨d1, Ky, hd1, hKy0, hnon⟩ := exists_nonlinDiff_le E H hEta hk22 hKb hu0
  refine ⟨min (min δ0 d1) 1, E.Cγ / 6,
    2 * Ky + 3 / (4 * u) * ((2 * (cx + cd)) ^ 2 + (2 * cl) ^ 2 + (2 * kappa * H.ϖZ * cc) ^ 2) +
      2 * kappa * c2 + 2 * kappa * H.ϖZ * c0 + 2 * |Cm|,
    lt_min (lt_min hδ0 hd1) one_pos, by positivity, by positivity, ?_⟩
  intro δ hδ hδ1 hR B' Wa Wb W1a W1b Fma Fmb hD s hs hFa hFb hWa hWb hS hPl hP4
  simp only [lt_min_iff] at hδ1
  obtain ⟨⟨hδ0', hδd⟩, hδ1⟩ := hδ1
  have hB : B.Sibling B' := ⟨rfl, rfl⟩
  obtain ⟨hε0, hεδ, -, hRε⟩ := scale_facts_bs P hδ hδ1.le hR hs.le
  have hε1 : B'.eps Q δ s ≤ 1 := hεδ.trans hδ1.le
  -- the derivative
  obtain ⟨hZder, hZle⟩ := H.diff_low_macro_core_df hQ hB (hR01 δ hδ hδ0') hD hs
  obtain ⟨hYder, hYle⟩ := hCm B' hB δ hδ Wa Wb W1a W1b Fma Fmb hD s hs hε1 hFa hFb hWa hWb
  refine ⟨_, (hZder.const_mul kappa).add hYder, ?_⟩
  -- the data at `s`
  set ε := B'.eps Q δ s
  set W1 := W1a s - W1b s
  set W2 := H.A2 Wa s - H.A2 Wb s
  set g : PhaseFn := fun Y U ↦ Fma s Y U - Fmb s Y U
  have hW1b : IsMacroRegular (etaBar B.r) W1 := (hD.family.2.1 s).1
  have hW2b : IsMacroRegular (etaBar B.r) W2 := (hD.W2_regular s).1
  have hgb : IsPhaseRegular (etaBar B.r) g := hD.regular.isPhaseRegular s
  have hRε1 : B'.Rs s ^ (-B.r) ≤ ε :=
    hRε.trans (by rw [sq]; exact mul_le_of_le_one_right hε0.le hε1)
  -- the scalar quantities
  have hx20 : 0 ≤ H.X (2 * P.k + 2) P.etaLow W1 := Real.sqrt_nonneg _
  have hx0 : 0 ≤ H.X (2 * P.k) P.etaLow W1 := Real.sqrt_nonneg _
  have hZd : H.ZNormSq W1 = H.X (2 * P.k + 2) P.etaLow W1 ^ 2 +
      H.ϖZ * H.X (2 * P.k) P.etaLow W1 ^ 2 := by
    rw [H.X_sq_bs (2 * P.k + 2) P.etaLow W1, H.X_sq_bs (2 * P.k) P.etaLow W1]; rfl
  have hEsd : H.energyLow B' s W1 g = kappa * H.ZNormSq W1 +
      B'.YkNorm Wt s P.ν (2 * P.k + 2) P.etaLow g ^ 2 := rfl
  have hZx : H.X (2 * P.k + 2) P.etaLow W1 ^ 2 ≤ H.ZNormSq W1 := by
    rw [hZd]; exact le_add_of_nonneg_right (mul_nonneg hϖZ.le (sq_nonneg _))
  have hZ0 : 0 ≤ H.ZNormSq W1 := (sq_nonneg _).trans hZx
  have hx2E : H.X (2 * P.k + 2) P.etaLow W1 ^ 2 ≤ H.energyLow B' s W1 g := by
    rw [hEsd]
    exact (hZx.trans (le_mul_of_one_le_left hZ0 hk1)).trans (le_add_of_nonneg_right (sq_nonneg _))
  have hNdE : B'.YkNorm Wt s P.ν (2 * P.k + 2) P.etaLow g ^ 2 ≤ H.energyLow B' s W1 g := by
    rw [hEsd]; exact le_add_of_nonneg_left (mul_nonneg hk0 hZ0)
  have hpow : ∀ {a : ℝ}, a ≤ 1 → ε ≤ ε ^ a := fun {a} ha ↦ by
    simpa using Real.rpow_le_rpow_of_exponent_ge hε0 hε1 ha
  have hεG : ε ≤ ε⁻¹ * (B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) (etaBar B.r) (Fma s) ^ 2 +
      B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) (etaBar B.r) (Fmb s) ^ 2) +
        ε ^ (1 / 3 - 4 * ell) :=
    (hpow (by norm_num [ell])).trans (le_add_of_nonneg_left
      (mul_nonneg (inv_nonneg.2 hε0.le) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  -- the linear, cross and nonlinear terms
  obtain ⟨hb2, hb0⟩ := herr B' hB s hs.le ε hε0 hRε1 W2 hW2b (hD.W2_regular s).2
  obtain ⟨Z1, Z2, Z3, hsplit, h1, h2, h3, h0⟩ := hcross B' hB s hs.le W1 W2
    (isMacroRegular_mono_bs hηl hW1b) (isMacroRegular_mono_bs hηl hW2b) g
    (isPhaseRegular_mono_bs hηl hgb) (hD.micro s hs.le)
  have hY := hnon δ hδ hδd B' hB s hs.le ε hε0 hε1 (Fma s) (Fmb s) g _ _ W1 W2 _ hFa hFb hgb hWa
    hWb hW1b hW2b hS hPl hP4 hNdE hx2E
  have hγ : ∀ L : ℝ, E.Cγ / (6 * ε) * L = 5 * u * (ε⁻¹ * L) := fun L ↦ by
    rw [hu]; field_simp; ring
  rw [hsplit, hγ] at hYle
  rw [show E.Cγ / 6 / ε = E.Cγ / (6 * ε) from div_div _ _ _, hγ]
  exact diff_low_scalar_df hk1 hϖZ.le (P.omega_pos.trans P.lam1_gt) P.lam1_lt.le hu0 hε0 hεG
    (hpow (by norm_num [ell])) hEsd hZd hx20 hx0 (Real.sqrt_nonneg _)
    (B'.YkLamNorm_nonneg_ml Q Wt _ _ _ _ _) (B'.YkNorm_nonneg_ml Wt _ _ _ _ _) hcx hcd hcl hcc
    hc2 hc0 hKy0 hZle hYle hb2 hb0 h1 h2 h3 h0 (le_abs_self _) hY

end MacroStability

end KineticTheory.Implosion

end
