import PDEResLib.KineticTheory.Equations.Landau.Implosion.LocalExistence.Lemma105
import PDEResLib.Toolkit.Calculus.SpaceTime.JointContinuity
import PDEResLib.KineticTheory.Equations.Landau.Implosion.LocalExistence.Lemma104
import PDEResLib.KineticTheory.Equations.Landau.Implosion.LocalExistence.Theorem101

/-!
# Local well-posedness: continuity and decay for the comparison principle (BCGJVY §10.5)

Part of `KineticTheory/Equations/Landau/Implosion/LocalExistence.lean`, upstream of `Comparison.lean`.
Solutions of (10.1) in the class `‖F̃‖_{Y^{k_L}_{η̄}} ≤ 1` are jointly continuous in `(s, X, V)`
on `[0, s₁] × ℝ⁶` (`cmp_continuousOn`), and `M + M₁^{1/2}|G|` decays like any power of `⟨V⟩`,
uniformly in `X` (`cmp_decay`).
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open PDEResLib (bracket bracket_pos one_le_bracket)

/-- `⟨w⟩^p e^{−(5/12)|w|²}` is bounded (the Gaussian is Schwartz). -/
theorem cmp_bracket_rpow_gauss_le (p : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Vel 3, bracket w ^ p * gauss (5 / 12) w ≤ C := by
  set N : ℕ := ⌈max p 0⌉₊ with hN
  obtain ⟨φ, hφ⟩ := isSchwartzFn_gauss (c := 5 / 12) (by norm_num)
  obtain ⟨C0, -, hC0⟩ := φ.decay 0 0
  obtain ⟨CN, -, hCN⟩ := φ.decay N 0
  refine ⟨2 ^ N * (max C0 0 + max CN 0), by positivity, fun w => ?_⟩
  have hg0 : 0 ≤ gauss (5 / 12) w := (Real.exp_pos _).le
  have hφw : ‖iteratedFDeriv ℝ 0 φ w‖ = gauss (5 / 12) w := by
    rw [norm_iteratedFDeriv_zero, hφ, Real.norm_eq_abs, abs_of_nonneg hg0]
  have h0 : gauss (5 / 12) w ≤ C0 := by
    have := hC0 w; rwa [pow_zero, one_mul, hφw] at this
  have hNw : ‖w‖ ^ N * gauss (5 / 12) w ≤ CN := by
    have := hCN w; rwa [hφw] at this
  have hj1 : 1 ≤ bracket w := one_le_bracket w
  have h1 : bracket w ^ p ≤ bracket w ^ (N : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hj1 ((le_max_left p 0).trans (Nat.le_ceil _))
  have hjw : bracket w ≤ 2 * max 1 ‖w‖ := by
    have : bracket w ≤ 1 + ‖w‖ := by
      unfold bracket; rw [Real.sqrt_le_left (by positivity)]; nlinarith [norm_nonneg w]
    linarith [le_max_left 1 ‖w‖, le_max_right 1 ‖w‖]
  have hmax : max 1 ‖w‖ ^ N ≤ 1 + ‖w‖ ^ N := by
    rcases le_total 1 ‖w‖ with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg w) N]
  have h2 : bracket w ^ (N : ℝ) ≤ 2 ^ N * (1 + ‖w‖ ^ N) := by
    rw [Real.rpow_natCast]
    calc bracket w ^ N ≤ (2 * max 1 ‖w‖) ^ N := pow_le_pow_left₀ (by linarith) hjw N
      _ = 2 ^ N * max 1 ‖w‖ ^ N := mul_pow _ _ _
      _ ≤ 2 ^ N * (1 + ‖w‖ ^ N) := by gcongr
  calc bracket w ^ p * gauss (5 / 12) w ≤ 2 ^ N * (1 + ‖w‖ ^ N) * gauss (5 / 12) w :=
        mul_le_mul_of_nonneg_right (h1.trans h2) hg0
    _ = 2 ^ N * (gauss (5 / 12) w + ‖w‖ ^ N * gauss (5 / 12) w) := by ring
    _ ≤ 2 ^ N * (max C0 0 + max CN 0) := by
        gcongr
        · exact h0.trans (le_max_left _ _)
        · exact hNw.trans (le_max_left _ _)

/-- **The pointwise embedding against the critical weight**, in real form: for `k ≥ 6`,
`|G(X, V)|² ≤ C C̄_s³ ‖G‖²_{Yᵏ_{η̄},ν}` (the weight `⟨X⟩^{−(η̄+3)} = ⟨X⟩^{−6(r−1)} ≲ C̄_s⁶`
compensates `C̄_s^{−3}` of `phase_pointwise_le`). -/
theorem cmp_sq_le_norm (B : Background) (Wt : SpatialWeight) {ν : ℝ} (hν : 0 < ν)
    (hν1 : ν ≤ 1) {k : ℕ} (hk : 6 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ G : PhaseFn, PhaseCalc.Sm G →
      B'.YkNormSq Wt s ν k (etaBar B.r) G ≠ ⊤ → ∀ X V,
        G X V ^ 2 ≤ C * B'.Cs s X ^ 3 * (B'.YkNormSq Wt s ν k (etaBar B.r) G).toReal := by
  obtain ⟨Ce, hCe0, hCe⟩ := phase_pointwise_le B Wt (etaBar B.r) hν hν1 hk
  obtain ⟨cb, Kb, hcb, -, hb⟩ := Background.SpAux.Cs_bounds B
  refine ⟨Ce * cb⁻¹ ^ 6, by positivity, fun B' hB s hs G hG hYt X V => ?_⟩
  set c := B'.Cs s X with hcdef
  have hc : 0 < c := B'.Cs_pos s X
  have hJ : 0 < bracket X := bracket_pos X
  set Y := B'.YkNormSq Wt s ν k (etaBar B.r) G with hY
  set j := bracket X ^ (-(etaBar B.r + 3)) with hj
  have hj0 : 0 ≤ j := Real.rpow_nonneg hJ.le _
  have h : ENNReal.ofReal (G X V ^ 2) ≤ ENNReal.ofReal (Ce * j * (c ^ 3)⁻¹) * Y :=
    hCe B' hB s hs G hG X V
  rw [← ENNReal.ofReal_toReal hYt, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  -- `⟨X⟩^{−(η̄+3)} ≤ cb⁻⁶ c⁶`
  set t := bracket X ^ (B.r - 1) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hJ _
  have hlow : cb * t⁻¹ ≤ c := by
    have := (hb B' hB s X).1
    rwa [show -B.r + 1 = -(B.r - 1) by ring, Real.rpow_neg hJ.le] at this
  have hjt : j = (t⁻¹) ^ 6 := by
    rw [hj, ht, etaBar, show -(-3 + 6 * (B.r - 1) + 3) = (B.r - 1) * (-6 : ℝ) by ring,
      Real.rpow_mul hJ.le, Real.rpow_neg (Real.rpow_nonneg hJ.le _), inv_pow]
    norm_num
  have htc : t⁻¹ ≤ cb⁻¹ * c := by rw [le_inv_mul_iff₀ hcb]; exact hlow
  have hj6 : j ≤ cb⁻¹ ^ 6 * c ^ 6 := by
    rw [hjt, ← mul_pow]; exact pow_le_pow_left₀ (inv_nonneg.2 ht0.le) htc 6
  have hY0 : 0 ≤ Y.toReal := ENNReal.toReal_nonneg
  calc G X V ^ 2 ≤ Ce * j * (c ^ 3)⁻¹ * Y.toReal := h
    _ ≤ Ce * (cb⁻¹ ^ 6 * c ^ 6) * (c ^ 3)⁻¹ * Y.toReal := by gcongr
    _ = Ce * cb⁻¹ ^ 6 * c ^ 3 * Y.toReal := by field_simp

/-- `‖G‖²_{Y^{k_L}_{η̄}} ≤ 1` in real form, from `‖G‖_{Y^{k_L}_{η̄}} ≤ 1`. -/
theorem cmp_toReal_le_one {Y : ℝ≥0∞} (h : √Y.toReal ≤ 1) : Y.toReal ≤ 1 := by
  have h0 : 0 ≤ Y.toReal := ENNReal.toReal_nonneg
  nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg Y.toReal]

/-- **`|G|² ≲ C̄_s³`** in the class `‖G‖_{Y^{k_L}_{η̄}} ≤ 1`. -/
theorem cmp_sq_le (B : Background) (Wt : SpatialWeight) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ G : PhaseFn,
      IsPhaseRegular (etaBar B.r) G → B'.YkNorm Wt s ν kL (etaBar B.r) G ≤ 1 → ∀ X V,
        G X V ^ 2 ≤ C * B'.Cs s X ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := cmp_sq_le_norm B Wt hν hν1 (k := kL) (by rw [kL_eq]; norm_num)
  refine ⟨C, hC0, fun B' hB s hs G hG hGn X V => ?_⟩
  have hYt := (lwp_YkNormSq_lt_top B Wt ν kL _ B' hB s hs G hG).ne
  have h1 := cmp_toReal_le_one hGn
  have hc3 : 0 ≤ C * B'.Cs s X ^ 3 := by have := B'.Cs_pos s X; positivity
  calc G X V ^ 2 ≤ C * B'.Cs s X ^ 3 * (B'.YkNormSq Wt s ν kL (etaBar B.r) G).toReal :=
        hC B' hB s hs G hG.1 hYt X V
    _ ≤ C * B'.Cs s X ^ 3 * 1 := mul_le_mul_of_nonneg_left h1 hc3
    _ = _ := mul_one _

/-- **Decay of `M + M₁^{1/2}|G|` in `V`, uniformly in `X`**: for `‖G‖_{Y^{k_L}_{η̄}} ≤ 1`,
`M + M₁^{1/2}|G| ≲_p ⟨V⟩^{−p}` uniformly over siblings, `s ≥ 0` and `X`. (By
`phase_pointwise_le`, `M₁^{1/2}|G| ≲ ⟨X⟩^{−3(r−1)}C̄_s^{−3}M^{1/2} ≲ M^{1/2}` since
`(η̄ + 3)/2 = 3(r − 1)` and `C̄_s ≳ ⟨X⟩^{1−r}`; `M = µ(V̊)` with `|Ū| ≲ C̄_s ≲ 1`.) -/
theorem cmp_decay (B : Background) (Wt : SpatialWeight) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (p : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ G : PhaseFn,
      IsPhaseRegular (etaBar B.r) G → B'.YkNorm Wt s ν kL (etaBar B.r) G ≤ 1 → ∀ X V,
        B'.M s X V + √(B'.M1 s X V) * |G X V| ≤ C * bracket V ^ (-p) := by
  obtain ⟨Cq, hCq0, hCq⟩ := cmp_sq_le B Wt hν hν1
  obtain ⟨cb, Kb, hcb, hKb, hb⟩ := Background.SpAux.Cs_bounds B
  obtain ⟨Ku, hKu0, hKu⟩ := Background.SpAux.Ubar_le B
  set q := max p 0 with hq
  obtain ⟨Cg, hCg0, hCg⟩ := cmp_bracket_rpow_gauss_le q
  set a := √((2 * π * (3 / 5)) ^ (-(3 : ℝ) / 2)) with ha
  set Kj := 2 * (1 + Kb * (1 + Ku)) with hKj
  refine ⟨(1 + √Cq) * a * (Kj ^ q * Cg), by positivity, fun B' hB s hs G hG hGn X V => ?_⟩
  set c := B'.Cs s X with hcdef
  have hc : 0 < c := B'.Cs_pos s X
  set w := B'.Vring s X V with hw
  have hg0 : 0 ≤ gauss (5 / 12) w := (Real.exp_pos _).le
  have hg1 : gauss (5 / 12) w ≤ 1 := by
    unfold gauss; rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖w‖]
  have ha1 : a ≤ 1 := by
    rw [ha, Real.sqrt_le_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [Real.two_le_pi]) (by norm_num)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hsq : √(mu w) = a * gauss (5 / 12) w := congrFun sqrt_mu_eq_gauss w
  have hmu0 : 0 ≤ mu w := by
    rw [mu_eq_gauss]; exact mul_nonneg (by positivity) (Real.exp_pos _).le
  -- `M ≤ µ^{1/2}` and `M₁^{1/2}|G| ≤ √Cq µ^{1/2}`
  have hM : B'.M s X V ≤ √(mu w) := by
    have h1 : √(mu w) ≤ 1 := by rw [hsq]; nlinarith
    rw [B'.M_eq_mu, ← hw]
    calc mu w = √(mu w) * √(mu w) := (Real.mul_self_sqrt hmu0).symm
      _ ≤ √(mu w) * 1 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = √(mu w) := mul_one _
  have hG2 := hCq B' hB s hs G hG hGn X V
  have hP : √(B'.M1 s X V) * |G X V| ≤ √Cq * √(mu w) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (B'.M1_pos s X V).le, ← Real.sqrt_mul hCq0]
    refine Real.sqrt_le_sqrt ?_
    rw [B'.M1_eq_mu, ← hw, ← hcdef]
    have hc3 : 0 < c ^ 3 := by positivity
    calc c⁻¹ ^ 3 * mu w * G X V ^ 2 ≤ c⁻¹ ^ 3 * mu w * (Cq * c ^ 3) := by gcongr
      _ = Cq * mu w := by field_simp
  -- `⟨V⟩ ≤ Kj ⟨w⟩`
  have hV : V = B'.Ubar X + c • w := by
    rw [hw, Background.Vring, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]; abel
  have hcK : c ≤ Kb := (hb B' hB s X).2 hs
  have hU : ‖B'.Ubar X‖ ≤ Ku * c := hKu B' hB s X
  have hjV : bracket V ≤ Kj * bracket w := by
    have hjw1 : 1 ≤ bracket w := one_le_bracket w
    have hnw : ‖w‖ ≤ bracket w := by
      unfold bracket; exact Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg w])
    have hnV : ‖V‖ ≤ Kb * (Ku + ‖w‖) := by
      rw [hV]
      calc ‖B'.Ubar X + c • w‖ ≤ ‖B'.Ubar X‖ + ‖c • w‖ := norm_add_le _ _
        _ = ‖B'.Ubar X‖ + c * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
        _ ≤ Ku * c + c * ‖w‖ := by linarith
        _ = c * (Ku + ‖w‖) := by ring
        _ ≤ Kb * (Ku + ‖w‖) := by gcongr
    have hjV1 : bracket V ≤ 1 + ‖V‖ := by
      unfold bracket; rw [Real.sqrt_le_left (by positivity)]; nlinarith [norm_nonneg V]
    rw [hKj]
    nlinarith [norm_nonneg w, mul_nonneg hKb.le hKu0, mul_nonneg hKb.le (norm_nonneg w)]
  have hjV0 : 1 ≤ bracket V := one_le_bracket V
  -- `e^{−(5/12)|w|²} ≤ Kj^q Cg ⟨V⟩^{−q} ≤ Kj^q Cg ⟨V⟩^{−p}`
  have hgV : gauss (5 / 12) w ≤ Kj ^ q * Cg * bracket V ^ (-p) := by
    have hq0 : 0 ≤ q := le_max_right _ _
    have hjw0 : 0 < bracket w := bracket_pos w
    have hKj0 : 0 ≤ Kj := by positivity
    have h1 : bracket V ^ q ≤ Kj ^ q * bracket w ^ q := by
      rw [← Real.mul_rpow hKj0 hjw0.le]
      exact Real.rpow_le_rpow (by linarith) hjV hq0
    have h2 : bracket V ^ q * gauss (5 / 12) w ≤ Kj ^ q * Cg := by
      calc bracket V ^ q * gauss (5 / 12) w ≤ Kj ^ q * bracket w ^ q * gauss (5 / 12) w :=
            mul_le_mul_of_nonneg_right h1 hg0
        _ = Kj ^ q * (bracket w ^ q * gauss (5 / 12) w) := by ring
        _ ≤ Kj ^ q * Cg := mul_le_mul_of_nonneg_left (hCg w) (Real.rpow_nonneg hKj0 _)
    have h3 : bracket V ^ (-q) ≤ bracket V ^ (-p) :=
      Real.rpow_le_rpow_of_exponent_le hjV0 (by linarith [le_max_left p 0])
    have hVq : 0 < bracket V ^ q := Real.rpow_pos_of_pos (by linarith) _
    have h4 : gauss (5 / 12) w ≤ Kj ^ q * Cg * bracket V ^ (-q) := by
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ hVq]
      linarith
    calc gauss (5 / 12) w ≤ Kj ^ q * Cg * bracket V ^ (-q) := h4
      _ ≤ Kj ^ q * Cg * bracket V ^ (-p) := by gcongr
  calc B'.M s X V + √(B'.M1 s X V) * |G X V| ≤ √(mu w) + √Cq * √(mu w) := add_le_add hM hP
    _ = (1 + √Cq) * a * gauss (5 / 12) w := by rw [hsq]; ring
    _ ≤ (1 + √Cq) * a * (Kj ^ q * Cg * bracket V ^ (-p)) := by gcongr
    _ = _ := by ring

/-- **Pointwise bound on weighted derivatives**: for `|α| + |β| + 6 ≤ k_L` and
`‖G‖_{Y^{k_L}_{η̄}} ≤ 1`, `|D_{α,β}G|² ≲ C̄_s³` (`cmp_sq_le_norm` at `ν = 1`, `k = 6`, and
`SliceEmb.YkNormSq_Dab_le`). -/
theorem cmp_Dab_sq_le (B : Background) (Wt : SpatialWeight) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (α β : MI) (hαβ : α.abs + β.abs + 6 ≤ kL) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ G : PhaseFn,
      IsPhaseRegular (etaBar B.r) G → B'.YkNorm Wt s ν kL (etaBar B.r) G ≤ 1 → ∀ X V,
        B'.Dab Wt s α β G X V ^ 2 ≤ C * B'.Cs s X ^ 3 := by
  obtain ⟨C6, hC60, hC6⟩ := cmp_sq_le_norm B Wt one_pos le_rfl (k := 6) le_rfl
  obtain ⟨K, hK0, hK⟩ := SliceEmb.YkNormSq_Dab_le B Wt (etaBar B.r) α β 6
  refine ⟨C6 * K, by positivity, fun B' hB s hs G hG hGn X V => ?_⟩
  have hD : PhaseCalc.Sm (B'.Dab Wt s α β G) := Background.SpAux.contDiff_Dab B' Wt s α β hG.1
  have hYt := (lwp_YkNormSq_lt_top B Wt ν kL _ B' hB s hs G hG).ne
  have hY1 := cmp_toReal_le_one hGn
  have h1 : B'.YkNormSq Wt s 1 6 (etaBar B.r) (B'.Dab Wt s α β G) ≤
      ENNReal.ofReal K * B'.YkNormSq Wt s ν kL (etaBar B.r) G :=
    (hK B' hB s hs G hG.1).trans (by
      gcongr; exact lwp_YkNormSq_one_le B' Wt s hν hν1 hαβ _ G)
  have hfin : ENNReal.ofReal K * B'.YkNormSq Wt s ν kL (etaBar B.r) G ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYt
  have h2 : (B'.YkNormSq Wt s 1 6 (etaBar B.r) (B'.Dab Wt s α β G)).toReal ≤ K := by
    have := ENNReal.toReal_mono hfin h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0] at this
    exact this.trans (by nlinarith [ENNReal.toReal_nonneg (a := B'.YkNormSq Wt s ν kL
      (etaBar B.r) G)])
  have hc3 : 0 ≤ C6 * B'.Cs s X ^ 3 := by have := B'.Cs_pos s X; positivity
  calc B'.Dab Wt s α β G X V ^ 2 ≤ C6 * B'.Cs s X ^ 3 *
        (B'.YkNormSq Wt s 1 6 (etaBar B.r) (B'.Dab Wt s α β G)).toReal :=
        hC6 B' hB s hs _ hD (ne_top_of_le_ne_top hfin h1) X V
    _ ≤ C6 * B'.Cs s X ^ 3 * K := mul_le_mul_of_nonneg_left h2 hc3
    _ = C6 * K * B'.Cs s X ^ 3 := by ring

/-- **Uniform bound on first derivatives**: in the class `‖G‖_{Y^{k_L}_{η̄}} ≤ 1`,
`|∂_{Xᵢ}G| + |∂_{Vᵢ}G| ≤ L` (from `|φ₁∂_{Xᵢ}G|², |C̄_s∂_{Vᵢ}G|² ≲ C̄_s³`, `φ₁ ≳ 1`,
`C̄_s ≲ 1`). -/
theorem cmp_pd_le (B : Background) (Wt : SpatialWeight) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ G : PhaseFn,
      IsPhaseRegular (etaBar B.r) G → B'.YkNorm Wt s ν kL (etaBar B.r) G ≤ 1 → ∀ i X V,
        |pdX i G X V| ≤ L ∧ |pdV i G X V| ≤ L := by
  have hk1 : ∀ i : Fin 3, MI.abs (Pi.single i 1) + MI.abs 0 + 6 ≤ kL := fun i => by
    rw [Implosion.Background.tt_abs_single, Implosion.Background.FMAux.miabs_zero, kL_eq]; norm_num
  have hk2 : ∀ i : Fin 3, MI.abs 0 + MI.abs (Pi.single i 1) + 6 ≤ kL := fun i => by
    rw [Implosion.Background.tt_abs_single, Implosion.Background.FMAux.miabs_zero, kL_eq]; norm_num
  choose Cx hCx0 hCx using fun i => cmp_Dab_sq_le B Wt hν hν1 _ _ (hk1 i)
  choose Cv hCv0 hCv using fun i => cmp_Dab_sq_le B Wt hν hν1 _ _ (hk2 i)
  obtain ⟨cb, Kb, hcb, hKb, hb⟩ := Background.SpAux.Cs_bounds B
  obtain ⟨cφ, Cφ, hcφ, hφ⟩ := Wt.comparable
  set A : ℝ := ∑ i, (Cx i + Cv i) with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => add_nonneg (hCx0 i) (hCv0 i)
  have hCxA : ∀ i, Cx i ≤ A := fun i =>
    (le_add_of_nonneg_right (hCv0 i)).trans
      (Finset.single_le_sum (f := fun i => Cx i + Cv i)
        (fun j _ => add_nonneg (hCx0 j) (hCv0 j)) (Finset.mem_univ i))
  have hCvA : ∀ i, Cv i ≤ A := fun i =>
    (le_add_of_nonneg_left (hCx0 i)).trans
      (Finset.single_le_sum (f := fun i => Cx i + Cv i)
        (fun j _ => add_nonneg (hCx0 j) (hCv0 j)) (Finset.mem_univ i))
  set L2 : ℝ := A * Kb ^ 3 / cφ ^ 2 + A * Kb with hL2
  refine ⟨√L2, Real.sqrt_nonneg _, fun B' hB s hs G hG hGn i X V => ?_⟩
  set c := B'.Cs s X with hcdef
  have hc : 0 < c := B'.Cs_pos s X
  have hcK : c ≤ Kb := (hb B' hB s X).2 hs
  have hJ1 : 1 ≤ bracket X := one_le_bracket X
  have hφX : cφ ≤ Wt.φ X := by nlinarith [(hφ X).1]
  have hc3 : c ^ 3 ≤ Kb ^ 3 := pow_le_pow_left₀ hc.le hcK 3
  constructor
  · refine Real.abs_le_sqrt ?_
    have h := hCx i B' hB s hs G hG hGn X V
    simp only [Background.Dab, Implosion.Background.tt_abs_single,
        Implosion.Background.FMAux.miabs_zero, pow_one, pow_zero, mul_one,
      Implosion.Background.tt_pdXV_single] at h
    have hφ2 : cφ ^ 2 ≤ Wt.φ X ^ 2 := pow_le_pow_left₀ hcφ.le hφX 2
    have h2 : pdX i G X V ^ 2 * cφ ^ 2 ≤ A * Kb ^ 3 := by
      calc pdX i G X V ^ 2 * cφ ^ 2 ≤ pdX i G X V ^ 2 * Wt.φ X ^ 2 :=
            mul_le_mul_of_nonneg_left hφ2 (sq_nonneg _)
        _ = (Wt.φ X * pdX i G X V) ^ 2 := by ring
        _ ≤ Cx i * c ^ 3 := h
        _ ≤ A * Kb ^ 3 := mul_le_mul (hCxA i) hc3 (by positivity) hA0
    have h3 : pdX i G X V ^ 2 ≤ A * Kb ^ 3 / cφ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; exact h2
    have : 0 ≤ A * Kb := by positivity
    linarith
  · refine Real.abs_le_sqrt ?_
    have h := hCv i B' hB s hs G hG hGn X V
    simp only [Background.Dab, Implosion.Background.tt_abs_single,
        Implosion.Background.FMAux.miabs_zero, pow_one, pow_zero, one_mul,
      Implosion.pdXV_single_ml] at h
    have h2 : pdV i G X V ^ 2 * c ^ 2 ≤ A * Kb * c ^ 2 := by
      calc pdV i G X V ^ 2 * c ^ 2 = (c * pdV i G X V) ^ 2 := by ring
        _ ≤ Cv i * c ^ 3 := h
        _ = Cv i * c * c ^ 2 := by ring
        _ ≤ A * Kb * c ^ 2 := by
          gcongr
          · exact hCvA i
    have h3 : pdV i G X V ^ 2 ≤ A * Kb := le_of_mul_le_mul_right h2 (by positivity)
    have : 0 ≤ A * Kb ^ 3 / cφ ^ 2 := by positivity
    linarith

/-- The derivative of `(X, V) ↦ G(X, V)` in terms of the coordinate partials. -/
theorem cmp_fderiv_eq {G : PhaseFn}
    (hG : Differentiable ℝ (fun p : Vel 3 × Vel 3 => G p.1 p.2)) (X V : Vel 3)
    (h : Vel 3 × Vel 3) :
    fderiv ℝ (fun p : Vel 3 × Vel 3 => G p.1 p.2) (X, V) h =
      ∑ i, h.1 i * pdX i G X V + ∑ i, h.2 i * pdV i G X V := by
  set D := fderiv ℝ (fun p : Vel 3 × Vel 3 => G p.1 p.2) (X, V)
  have e1 : h.1 = ∑ i, h.1 i • EuclideanSpace.single i (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr h.1]
    simp [EuclideanSpace.basisFun_apply]
  have e2 : h.2 = ∑ i, h.2 i • EuclideanSpace.single i (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr h.2]
    simp [EuclideanSpace.basisFun_apply]
  have eh : h = ∑ i, h.1 i • ((EuclideanSpace.single i (1 : ℝ), (0 : Vel 3)) :
      Vel 3 × Vel 3) + ∑ i, h.2 i • (((0 : Vel 3), EuclideanSpace.single i (1 : ℝ)) :
      Vel 3 × Vel 3) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
        add_zero]
      exact e1
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
        zero_add]
      exact e2
  conv_lhs => rw [eh, map_add, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, D, ← lwp_pdX_eq hG, ← lwp_pdV_eq hG]

/-- **Uniform Lipschitz bound** in the class `‖G‖_{Y^{k_L}_{η̄}} ≤ 1`:
`|G(z) − G(z')| ≤ L |z − z'|` on `ℝ⁶`. -/
theorem cmp_lipschitz (B : Background) (Wt : SpatialWeight) {ν : ℝ} (hν : 0 < ν)
    (hν1 : ν ≤ 1) : ∃ L : ℝ, 0 ≤ L ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ G : PhaseFn,
      IsPhaseRegular (etaBar B.r) G → B'.YkNorm Wt s ν kL (etaBar B.r) G ≤ 1 →
      ∀ z z' : Vel 3 × Vel 3, |G z.1 z.2 - G z'.1 z'.2| ≤ L * ‖z - z'‖ := by
  obtain ⟨L, hL0, hL⟩ := cmp_pd_le B Wt hν hν1
  refine ⟨6 * L, by positivity, fun B' hB s hs G hG hGn z z' => ?_⟩
  set g : Vel 3 × Vel 3 → ℝ := fun p => G p.1 p.2 with hg
  have hd : Differentiable ℝ g := hG.1.differentiable (by simp)
  have hbound : ∀ p ∈ (univ : Set (Vel 3 × Vel 3)), ‖fderiv ℝ g p‖ ≤ 6 * L := by
    rintro ⟨X, V⟩ -
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    rw [cmp_fderiv_eq hd X V h, Real.norm_eq_abs]
    have h1 : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
    have h2 : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
    have hx : ∀ i, |h.1 i * pdX i G X V| ≤ ‖h‖ * L := fun i => by
      rw [abs_mul]
      exact mul_le_mul (((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le h.1 i)).trans
        h1) (hL B' hB s hs G hG hGn i X V).1 (abs_nonneg _) (norm_nonneg _)
    have hv : ∀ i, |h.2 i * pdV i G X V| ≤ ‖h‖ * L := fun i => by
      rw [abs_mul]
      exact mul_le_mul (((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le h.2 i)).trans
        h2) (hL B' hB s hs G hG hGn i X V).2 (abs_nonneg _) (norm_nonneg _)
    calc |∑ i, h.1 i * pdX i G X V + ∑ i, h.2 i * pdV i G X V|
        ≤ |∑ i, h.1 i * pdX i G X V| + |∑ i, h.2 i * pdV i G X V| := abs_add_le _ _
      _ ≤ ∑ i, |h.1 i * pdX i G X V| + ∑ i, |h.2 i * pdV i G X V| :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin 3, ‖h‖ * L + ∑ _i : Fin 3, ‖h‖ * L :=
          add_le_add (Finset.sum_le_sum fun i _ => hx i) (Finset.sum_le_sum fun i _ => hv i)
      _ = 6 * L * ‖h‖ := by simp; ring
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun p _ => hd p) hbound
    (mem_univ z') (mem_univ z)
  rwa [Real.norm_eq_abs] at this

section Augmented

variable {γ : ℝ} {hγ : 0 ≤ γ} {hc : LandauCoercive γ} {ht : LandauTrilinear γ} {B : Background}
  {Wt : SpatialWeight} {P : Parameters B (landau γ hγ hc ht)}
variable (H : MacroStability B (landau γ hγ hc ht) Wt P)

/-- **Joint continuity of solutions of (10.1)** on `[0, s₁] × ℝ⁶`, `s₁ < T`: in the class
`‖F̃‖_{Y^{k_L}_{η̄}} ≤ 1` the slices `F̃(s)` are equi-Lipschitz on compact sets for `s ∈ [0, s₁]`
(`phase_pointwise_le` applied to the first derivatives), and `F̃(·, X, V)` is continuous on
`[0, s₁]` (differentiable on `(0, T)`, continuous at `0`). -/
theorem cmp_continuousOn {B' : Background} (hB : B.Sibling B') {ε₀ gflag : ℝ}
    {W1 : ℝ → MacroField} {T : ℝ} {Ft : ℝ → PhaseFn}
    (hsol : IsAugmentedSolutionOn H B' ε₀ gflag W1 T Ft)
    (hsmall : ∀ s ∈ Ico 0 T, ykL Wt B' P s (Ft s) ≤ 1) {s₁ : ℝ} (hs₁ : s₁ ∈ Ico 0 T) :
    ContinuousOn (fun p : ℝ × (Vel 3 × Vel 3) => Ft p.1 p.2.1 p.2.2) (Icc 0 s₁ ×ˢ univ) := by
  obtain ⟨L, hL0, hL⟩ := cmp_lipschitz B Wt P.ν_pos P.ν_le_one
  have hsub : Icc 0 s₁ ⊆ Ico 0 T := Icc_subset_Ico_right hs₁.2
  refine Toolkit.Calculus.continuousOn_prod_of_continuousWithinAt_of_lipschitz
    (f := fun τ (z : Vel 3 × Vel 3) => Ft τ z.1 z.2) (fun z s hs => ?_) (fun z₀ => ?_)
  · rcases hs.1.eq_or_lt with h0 | hpos
    · subst h0
      exact (hsol.2.1 z.1 z.2).mono hsub
    · exact ((hsol.2.2 s ⟨hpos, (hsub hs).2⟩ z.1 z.2).continuousAt).continuousWithinAt
  · refine ⟨1, one_pos, L, fun s hs z _ => ?_⟩
    have h := hL B' hB s hs.1 (Ft s) (hsol.1 s (hsub hs)) (hsmall s (hsub hs)) z z₀
    rwa [Real.dist_eq, dist_eq_norm]

end Augmented

end KineticTheory.Landau.Implosion

end
