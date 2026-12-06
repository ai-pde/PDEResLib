import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop96.DiffNonlin
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaBar.BarMacro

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
      ∃ D, HasDerivAt (fun τ => H.X (2 * P.k) P.etaLow (W1a τ - W1b τ) ^ 2) D s ∧
        D ≤ -(2 * P.lam1) * H.X (2 * P.k) P.etaLow (W1a s - W1b s) ^ 2 +
          C2 * (B'.eps Q δ s) ^ 2 * H.X (2 * P.k) P.etaLow (W1a s - W1b s) *
            H.X (2 * P.k + 6) P.etaLow (H.A2 Wa s - H.A2 Wb s) +
          C2 * B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) P.etaLow
            (fun Y U => Fma s Y U - Fmb s Y U) * H.X (2 * P.k) P.etaLow (W1a s - W1b s) := by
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
  set g : PhaseFn := fun Y U => Fma s Y U - Fmb s Y U with hg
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
    refine ENNReal.sum_lt_top.2 fun p _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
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
      ∃ D, HasDerivAt (fun τ => H.energyLow B' τ (W1a τ - W1b τ)
          (fun Y U => Fma τ Y U - Fmb τ Y U)) D s ∧
        D ≤ -(2 * P.lam1) * H.energyLow B' s (W1a s - W1b s)
              (fun Y U => Fma s Y U - Fmb s Y U) -
            c / B'.eps Q δ s * B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) P.etaLow
              (fun Y U => Fma s Y U - Fmb s Y U) ^ 2 +
            K * ((B'.eps Q δ s)⁻¹ *
                (B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) (etaBar B.r) (Fma s) ^ 2 +
                  B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) (etaBar B.r) (Fmb s) ^ 2) +
              (B'.eps Q δ s) ^ (1 / 3 - 4 * ell)) *
              (H.energyLow B' s (W1a s - W1b s) (fun Y U => Fma s Y U - Fmb s Y U) +
                H.X (2 * P.k + 6) P.etaLow (H.A2 Wa s - H.A2 Wb s) ^ 2) +
            K * (B'.eps Q δ s) ^ (-(2 * ell)) *
              (H.X (2 * P.k) P.etaLow (W1a s - W1b s) ^ 2 +
                H.X (2 * P.k + 6) P.etaLow (H.A2 Wa s - H.A2 Wb s) ^ 2) := by
  set η := P.etaLow with hηdef
  set ηb := etaBar B.r with hηb
  set k' := 2 * P.k + 2 with hk'
  set ν := P.ν with hνdef
  have hν0 := P.ν_pos
  have hν1 := P.ν_le_one
  have hηl : η ≤ ηb := etaLow_le_etaBar_bs P
  have hk'e : Even k' := ⟨P.k + 1, by rw [hk']; ring⟩
  have hk'2 : 2 ≤ k' := by rw [hk']; omega
  have e2 : 2 * (P.k + 1) = k' := by rw [hk']; ring
  have e3 : 2 * (P.k + 1) + 1 = k' + 1 := by rw [hk']; ring
  have e6 : 2 * (P.k + 1 + 2) = 2 * P.k + 6 := by ring
  have e6' : 2 * (P.k + 3) = 2 * P.k + 6 := by ring
  have hϖ2 : 0 < H.ϖ k' η := H.ϖ_pos _ _
  have hϖ0 : 0 < H.ϖ (2 * P.k) η := H.ϖ_pos _ _
  have hCγ := E.Cγ_pos
  -- the constants
  obtain ⟨δ0, hδ0, hR01⟩ := H.exists_delta_R01
  obtain ⟨Cm, hCm⟩ := H.diff_micro_core_df hQ hgain hCγ hν0 hν1 k' hηl hν.1
  obtain ⟨CN, hCN0, hCN⟩ := H.nonlinDiff_pairing_le_df E hEta hk22
  obtain ⟨Ce2, hCe2⟩ := H.error (P.k + 1) η ⟨le_rfl, hηl⟩
  obtain ⟨Ce0, hCe0⟩ := H.error P.k η ⟨le_rfl, hηl⟩
  obtain ⟨Co3, hCo30, hCo3⟩ := XnNorm_odd_le_gen_lw Wt (P.k + 1) 2 (by norm_num) η
    (H.ϖ_pos (2 * (P.k + 1) + 1) η).le (H.ϖ_pos (2 * P.k + 6) η)
  obtain ⟨Co1, hCo10, hCo1⟩ := XnNorm_odd_le_bs Wt P.k η
    (H.ϖ_pos (2 * P.k + 1) η).le (H.ϖ_pos (2 * P.k + 6) η)
  obtain ⟨Cn2, hCn20, hCn2⟩ := XnNorm_even_le_bs Wt (P.k + 1) 2 η hϖ2.le
    (H.ϖ_pos (2 * P.k + 6) η)
  obtain ⟨Cz, hCz0, hCz⟩ := XnNorm_even_le_bs Wt P.k 3 η hϖ0.le (H.ϖ_pos (2 * P.k + 6) η)
  obtain ⟨Cx, hCx⟩ := B.cross_cancellation Q Wt hQ k' hk'e hk'2 hηl ν (H.ϖ k' η) hν0 hν1 hϖ2
  obtain ⟨Cd, hCd⟩ := B.cross_dM Q Wt hQ k' hk'e hηl ν (H.ϖ k' η) hν0 hν1 hϖ2
  obtain ⟨Cl, hCl⟩ := B.cross_micro_loss Q Wt hQ k' hk'e hηl ν (H.ϖ (k' + 1) η) hν0 hν1
    (H.ϖ_pos _ _)
  obtain ⟨Cc, hCc⟩ := B.cross_macro_loss Q Wt hQ (2 * P.k) (even_two_mul _) hηl ν
    (H.ϖ (2 * P.k) η) hν0 hν1 hϖ0
  set u := E.Cγ / 30 with hu
  have hu0 : 0 < u := by positivity
  obtain ⟨d1, hd1, hd1'⟩ := exists_small_rpow_bs (A := 3 * CN / u) (p := ell) (by positivity)
    (by norm_num [ell])
  set Kb' := Kb + 2 + Cn2 + Cz with hKb'
  have hKb'0 : 0 ≤ Kb' := by positivity
  set Ky := 2 * CN ^ 2 * Kb' ^ 2 * (1 + Kb' ^ 2) / u with hKy
  have hKy0 : 0 ≤ Ky := by positivity
  obtain ⟨a1, hka1⟩ : ∃ a, a = 2 * (|Cx| + |Cd|) := ⟨_, rfl⟩
  obtain ⟨a2, hka2⟩ : ∃ a, a = 2 * (|Cl| * Co3) := ⟨_, rfl⟩
  obtain ⟨a3, hka3⟩ : ∃ a, a = 2 * kappa * H.ϖZ * |Cc| := ⟨_, rfl⟩
  have hk1 : (1 : ℝ) ≤ kappa := by unfold kappa; norm_num
  have hk0 : (0 : ℝ) ≤ kappa := by unfold kappa; norm_num
  have hϖZ := H.ϖZ_pos
  refine ⟨min (min δ0 d1) 1, E.Cγ / 6,
    2 * Ky + 3 / (4 * u) * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) + 2 * kappa * (|Ce2| * Co3) +
      2 * kappa * H.ϖZ * (|Ce0| * Co1) + 2 * |Cm|,
    lt_min (lt_min hδ0 hd1) one_pos, by positivity, by rw [hka1, hka2, hka3]; positivity, ?_⟩
  intro δ hδ hδ1 hR B' Wa Wb W1a W1b Fma Fmb hD s hs hFa hFb hWa hWb hS hPl hP4
  have hδ0' : δ < δ0 := lt_of_lt_of_le hδ1 ((min_le_left _ _).trans (min_le_left _ _))
  have hδd : δ < d1 := lt_of_lt_of_le hδ1 ((min_le_left _ _).trans (min_le_right _ _))
  have hδle : δ ≤ 1 := (lt_of_lt_of_le hδ1 (min_le_right _ _)).le
  have hB : B.Sibling B' := ⟨rfl, rfl⟩
  obtain ⟨hε0, hεδ, -, hRε⟩ := scale_facts_bs P hδ hδle hR hs.le
  have hε1 : B'.eps Q δ s ≤ 1 := hεδ.trans hδle
  -- the derivative
  obtain ⟨hZder, hZle⟩ := H.diff_low_macro_core_df hQ hB (hR01 δ hδ hδ0') hD hs
  obtain ⟨hYder, hYle⟩ := hCm B' hB δ hδ Wa Wb W1a W1b Fma Fmb hD s hs hε1 hFa hFb hWa hWb
  refine ⟨_, (hZder.const_mul kappa).add hYder, ?_⟩
  -- the data at `s`
  set ε := B'.eps Q δ s with hεdef
  set W1 := W1a s - W1b s with hW1
  set W2 := H.A2 Wa s - H.A2 Wb s with hW2
  set g : PhaseFn := fun Y U => Fma s Y U - Fmb s Y U with hg
  have hW1b : IsMacroRegular ηb W1 := (hD.family.2.1 s).1
  have hW2b : IsMacroRegular ηb W2 := (hD.W2_regular s).1
  have hW1r : IsMacroRegular η W1 := isMacroRegular_mono_bs hηl hW1b
  have hW2r : IsMacroRegular η W2 := isMacroRegular_mono_bs hηl hW2b
  have hgb : IsPhaseRegular ηb g := hD.regular.isPhaseRegular s
  have hgl : IsPhaseRegular η g := isPhaseRegular_mono_bs hηl hgb
  have hmic : B'.projMicro s g = g := hD.micro s hs.le
  have hpow : ∀ {a b : ℝ}, a ≤ b → ε ^ b ≤ ε ^ a := fun hab =>
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hab
  have hRpos : 0 ≤ B'.Rs s ^ (-B.r) := Real.rpow_nonneg (B'.Rs_pos s).le _
  have hRε1 : B'.Rs s ^ (-B.r) ≤ ε :=
    hRε.trans (by rw [sq]; exact mul_le_of_le_one_right hε0.le hε1)
  -- the scalar quantities
  set Es := H.energyLow B' s W1 g with hEs
  set Zs := H.ZNormSq W1 with hZs
  set Nd := B'.YkNorm Wt s ν k' η g with hNd
  set L := B'.YkLamNorm Q Wt s ν k' η g with hL
  set x2 := H.X k' η W1 with hx2
  set x := H.X (2 * P.k) η W1 with hx
  set m := H.X (2 * P.k + 6) η W2 with hm
  set La := B'.YkLamNorm Q Wt s ν k' ηb (Fma s) with hLa
  set Lb := B'.YkLamNorm Q Wt s ν k' ηb (Fmb s) with hLb
  set G := ε⁻¹ * (La ^ 2 + Lb ^ 2) + ε ^ (1 / 3 - 4 * ell) with hG
  have hNd0 : 0 ≤ Nd := B'.YkNorm_nonneg_ml Wt _ _ _ _ _
  have hL0 : 0 ≤ L := B'.YkLamNorm_nonneg_ml Q Wt _ _ _ _ _
  have hx20 : 0 ≤ x2 := Real.sqrt_nonneg _
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hεi : 0 < ε⁻¹ := inv_pos.2 hε0
  have hZ0' : 0 ≤ XnInner Wt (2 * P.k) η (H.ϖ (2 * P.k) η) W1 W1 :=
    XnInner_self_nonneg_bs Wt _ _ hϖ0.le _
  have hZd : Zs = x2 ^ 2 + H.ϖZ * x ^ 2 := by
    rw [hZs, hx2, hx, H.X_sq_bs k' η W1, H.X_sq_bs (2 * P.k) η W1]; rfl
  have hEsd : Es = kappa * Zs + Nd ^ 2 := rfl

  have hZx : x2 ^ 2 ≤ Zs := by
    rw [hZd]; have := mul_nonneg hϖZ.le (sq_nonneg x); linarith
  have hZ00 : 0 ≤ Zs := (sq_nonneg x2).trans hZx
  have hκZ : Zs ≤ kappa * Zs := le_mul_of_one_le_left hZ00 hk1
  have hEs0 : 0 ≤ Es := by rw [hEsd]; have := sq_nonneg Nd; linarith
  have hx2E : x2 ^ 2 ≤ Es := by
    rw [hEsd]; have := sq_nonneg Nd; linarith
  have hNdE : Nd ^ 2 ≤ Es := by
    rw [hEsd]; have := mul_nonneg hk0 hZ00; linarith
  have hsqE : √Es ^ 2 = Es := Real.sq_sqrt hEs0
  have hx2s : x2 ≤ √Es := Real.le_sqrt_of_sq_le hx2E
  have hNds : Nd ≤ √Es := Real.le_sqrt_of_sq_le hNdE
  have hεG : ε ≤ G := by
    have h1 : ε ^ (1 : ℝ) ≤ ε ^ (1 / 3 - 4 * ell) := hpow (by norm_num [ell])
    rw [Real.rpow_one] at h1
    have : 0 ≤ ε⁻¹ * (La ^ 2 + Lb ^ 2) :=
      mul_nonneg (inv_nonneg.2 hε0.le) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith
  have hεe : ε ≤ ε ^ (-(2 * ell)) := by
    have h1 : ε ^ (1 : ℝ) ≤ ε ^ (-(2 * ell)) := hpow (by norm_num [ell])
    rwa [Real.rpow_one] at h1
  have hG0 : 0 ≤ G := hε0.le.trans hεG
  -- `(L_{E,s} − L_E)W₂_Δ`
  have hX3 : XnNorm Wt (k' + 1) η (H.ϖ (k' + 1) η) W2 ≤ Co3 * m := by
    have h := hCo3 W2 hW2r
    rw [e3, e6] at h; exact h
  have hX30 : 0 ≤ XnNorm Wt (k' + 1) η (H.ϖ (k' + 1) η) W2 := Real.sqrt_nonneg _
  have hX10 : 0 ≤ XnNorm Wt (2 * P.k + 1) η (H.ϖ (2 * P.k + 1) η) W2 := Real.sqrt_nonneg _
  have hb2 : H.X k' η (H.LEs B' s W2 - H.LE W2) ≤ |Ce2| * Co3 * ε * m := by
    have h := hCe2 B' hB s hs.le W2 hW2b (hD.W2_regular s).2
    rw [sub_self, zero_div, add_zero, e3] at h
    rw [e2] at h
    calc H.X k' η (H.LEs B' s W2 - H.LE W2)
        ≤ Ce2 * B'.Rs s ^ (-B.r) * XnNorm Wt (k' + 1) η (H.ϖ (k' + 1) η) W2 := h
      _ ≤ |Ce2| * ε * (Co3 * m) :=
          mul_le_mul (mul_le_mul (le_abs_self _) hRε1 hRpos (abs_nonneg _)) hX3 hX30
            (mul_nonneg (abs_nonneg _) hε0.le)
      _ = _ := by ring
  have hb0 : H.X (2 * P.k) η (H.LEs B' s W2 - H.LE W2) ≤ |Ce0| * Co1 * ε * m := by
    have h := hCe0 B' hB s hs.le W2 hW2b (hD.W2_regular s).2
    rw [sub_self, zero_div, add_zero] at h
    have h1 := hCo1 W2 hW2r
    calc H.X (2 * P.k) η (H.LEs B' s W2 - H.LE W2)
        ≤ Ce0 * B'.Rs s ^ (-B.r) * XnNorm Wt (2 * P.k + 1) η (H.ϖ (2 * P.k + 1) η) W2 := h
      _ ≤ |Ce0| * ε * (Co1 * m) :=
          mul_le_mul (mul_le_mul (le_abs_self _) hRε1 hRpos (abs_nonneg _)) h1 hX10
            (mul_nonneg (abs_nonneg _) hε0.le)
      _ = _ := by ring
  -- the cross terms
  set I2 := XnInner Wt k' η (H.ϖ k' η) W1 (B'.microForcing s g) with hI2
  set I0 := XnInner Wt (2 * P.k) η (H.ϖ (2 * P.k) η) W1 (B'.microForcing s g) with hI0
  set Z1 := B'.YkInner Wt s ν k' η (B'.projMicro s (freeTransport (B'.FM s W1))) g
  set Z2 := B'.YkInner Wt s ν k' η (B'.projMicro s fun X V =>
    (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W1 X V) g
  set Z3 := B'.YkInner Wt s ν k' η (B'.macroForcing s (B'.FM s W2)) g
  have hsplit : B'.YkInner Wt s ν k' η (B'.macroForcing s (B'.FM s (W1 + W2))) g =
      Z1 + Z2 + Z3 := by
    rw [Background.CrossAux.YkInner_macroForcing_split B' Wt hs.le ν k'
      (Background.isMacroRegular_add_bs hW1r hW2r) hgl]
    exact B'.YkInner_macroForcing_add_lw Wt hs.le ν k' hW1r hW2r hgl
  have hcx := hCx B' hB s hs.le W1 hW1r g hgl hmic
  have hcd := hCd B' hB s hs.le W1 hW1r g hgl hmic
  have hcl := hCl B' hB s hs.le W2 hW2r g hgl hmic
  have hcc := hCc B' hB s hs.le W1 hW1r g hgl hmic
  have hcross1 : kappa * I2 - Z1 ≤ |Cx| * x2 * L :=
    (le_abs_self _).trans (hcx.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) hx20) hL0))
  have hcross2 : -Z2 ≤ |Cd| * x2 * L :=
    (neg_le_abs _).trans (hcd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) hx20) hL0))
  have hcross3 : -Z3 ≤ |Cl| * Co3 * m * L := by
    refine (neg_le_abs _).trans (hcl.trans ?_)
    calc Cl * L * XnNorm Wt (k' + 1) η (H.ϖ (k' + 1) η) W2 ≤ |Cl| * L * (Co3 * m) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hL0) hX3 hX30
            (mul_nonneg (abs_nonneg _) hL0)
      _ = _ := by ring
  have hfin : B'.YkLamNormSq Q Wt s ν (2 * P.k + 1 + 1) η g < ⊤ := by
    refine ENNReal.sum_lt_top.2 fun p _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    exact B'.YLamNormSq_lt_top_ml Q (B'.isPhaseRegular_Dab Wt hgl hs.le p.1 p.2) hs.le
  have hLs := YkLamNorm_le_succ_bs B' Q Wt s hν0 hν1 (2 * P.k + 1) η hfin
  have hcross0 : I0 ≤ |Cc| * x * L := by
    have hL1 : 0 ≤ B'.YkLamNorm Q Wt s ν (2 * P.k + 1) η g :=
      B'.YkLamNorm_nonneg_ml Q Wt _ _ _ _ _
    refine (le_abs_self _).trans (hcc.trans ?_)
    calc Cc * B'.YkLamNorm Q Wt s ν (2 * P.k + 1) η g * XnNorm Wt (2 * P.k) η
          (H.ϖ (2 * P.k) η) W1 ≤ |Cc| * L * x := by
          apply mul_le_mul (mul_le_mul (le_abs_self _) hLs
            (B'.YkLamNorm_nonneg_ml Q Wt _ _ _ _ _) (abs_nonneg _)) le_rfl hx0
            (mul_nonneg (abs_nonneg _) hL0)
      _ = _ := by ring
  -- the nonlinear term
  set wA := W1a s + H.A2 Wa s with hwA
  set wB := W1b s + H.A2 Wb s with hwB
  have hWD : W1 + W2 = wA - wB := by rw [hW1, hW2, hwA, hwB]; abel
  have hwD : IsMacroRegular ηb (W1 + W2) := Background.isMacroRegular_add_bs hW1b hW2b
  set Pn := |B'.YkInner Wt s ν k' η (B'.nonlinDiff_df Q s (Fma s) (B'.FM s wA) (Fmb s)
    (B'.FM s wB) g (B'.FM s (W1 + W2))) g| with hPn
  have hPb := hCN B' hB s hs.le (Fma s) (Fmb s) g wA wB (W1 + W2) hFa hFb hgb hWa hWb hwD
  set YD := H.X k' η (W1 + W2) with hYD
  set YD4 := H.X (2 * P.k) η (W1 + W2) with hYD4
  have hYD0 : 0 ≤ YD := Real.sqrt_nonneg _
  have hYD40 : 0 ≤ YD4 := Real.sqrt_nonneg _
  have hW2k' : H.X k' η W2 ≤ Cn2 * m := by
    have h := hCn2 W2 hW2r; rw [e2, e6] at h; exact h
  have hW2z : H.X (2 * P.k) η W2 ≤ Cz * m := by
    have h := hCz W2 hW2r; rw [e6'] at h; exact h
  have hYDb : YD ≤ √Es + Cn2 * m := by
    have h := XnNorm_add_le_bs Wt (P.k + 1) η hϖ2.le hW1r hW2r
    rw [e2] at h
    exact h.trans (add_le_add hx2s hW2k')
  have hYD4b : YD4 ≤ x + Cz * m :=
    (XnNorm_add_le_bs Wt P.k η hϖ0.le hW1r hW2r).trans (add_le_add le_rfl hW2z)
  have hm' : 0 ≤ √Es := Real.sqrt_nonneg _
  have hY := inv_mul_le_two_mul_inv_mul_sq_add_df (ε := ε) (u := u) (C := CN) (Kb := Kb') (P := Pn)
    (S := B'.YkNorm Wt s ν k' ηb (Fmb s) + H.X k' ηb wA + H.X k' ηb wB) (L := L) (Nd := Nd)
    (YD := YD) (YD4 := YD4) (La := La) (Lb := Lb) (Pl := H.X k' η wA + H.X k' η wB)
    (P4 := H.X (2 * P.k) η wA + H.X (2 * P.k) η wB) (E := Es) (x := x) (m := m)
    hε0 hε1 hu0 hCN0 hKb'0 hNd0 hYD0 hYD40
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hEs0 hx0 hm0 hPb
    (by
      have h1 := hd1' δ hδ hδd
      have h2 := mul_le_mul_of_nonneg_left hS hCN0
      have e : 3 * CN / u * δ ^ ell = (CN * (3 * δ ^ ell)) / u := by ring
      rw [e, div_le_iff₀ hu0] at h1
      linarith)
    (hPl.trans (mul_le_mul_of_nonneg_right (by rw [hKb']; linarith)
      (Real.rpow_nonneg hε0.le _)))
    (hP4.trans (mul_le_mul_of_nonneg_right (by rw [hKb']; linarith)
      (Real.rpow_nonneg hε0.le _)))
    (by
      have : Nd + YD ≤ 2 * √Es + Cn2 * m := by linarith
      refine this.trans ?_
      have h1 : 2 ≤ Kb' := by rw [hKb']; linarith
      have h2 : Cn2 ≤ Kb' := by rw [hKb']; linarith
      have := mul_le_mul_of_nonneg_right h1 hm'
      have := mul_le_mul_of_nonneg_right h2 hm0
      linarith)
    (by
      refine hYDb.trans ?_
      have h1 : 1 ≤ Kb' := by rw [hKb']; linarith
      have h2 : Cn2 ≤ Kb' := by rw [hKb']; linarith
      have := mul_le_mul_of_nonneg_right h1 hm'
      have := mul_le_mul_of_nonneg_right h2 hm0
      linarith)
    (by
      refine hYD4b.trans ?_
      have h1 : 1 ≤ Kb' := by rw [hKb']; linarith
      have h2 : Cz ≤ Kb' := by rw [hKb']; linarith
      have := mul_le_mul_of_nonneg_right h1 hx0
      have := mul_le_mul_of_nonneg_right h2 hm0
      linarith)
  rw [← hKy] at hY
  have hNle : ε⁻¹ * B'.YkInner Wt s ν k' η (B'.nonlinDiff_df Q s (Fma s) (B'.FM s wA) (Fmb s)
      (B'.FM s wB) g (B'.FM s (W1 + W2))) g ≤ ε⁻¹ * Pn :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hεi.le
  -- the micro identity, with `⟨P_m[…F_M(W₁_Δ + W₂_Δ)], g⟩ = Z₁ + Z₂ + Z₃`
  rw [hsplit] at hYle
  have hγ : E.Cγ / (6 * ε) * L ^ 2 = 5 * u * (ε⁻¹ * L ^ 2) := by rw [hu]; field_simp; ring
  have hγ' : E.Cγ / 6 / ε * L ^ 2 = 5 * u * (ε⁻¹ * L ^ 2) := by rw [hu]; field_simp; ring
  rw [hγ] at hYle
  rw [hγ']
  rw [← hG] at hY
  have hlam : P.lam1 ≤ B.lamEta η := P.lam1_lt.le
  have hlam0 : 0 < P.lam1 := P.omega_pos.trans P.lam1_gt
  have hsc := diff_low_scalar_df hk1 hϖZ.le hlam0 hlam hu0 hε0 hεG hεe hEsd hZd hx20 hx0 hm0
    hL0 hNd0 (abs_nonneg Cx) (abs_nonneg Cd) (mul_nonneg (abs_nonneg Cl) hCo30)
    (abs_nonneg Cc) (mul_nonneg (abs_nonneg Ce2) hCo30) (mul_nonneg (abs_nonneg Ce0) hCo10)
    hKy0 hZle hYle hb2 hb0 hcross1 hcross2 hcross3 hcross0
    (le_abs_self _) hY
  refine hsc.trans (le_of_eq ?_)
  rw [hka1, hka2, hka3]

end MacroStability

end KineticTheory.Implosion

end
