import PDEResearchLib.KineticTheory.Landau.Implosion.Construction.SmoothAway
import PDEResearchLib.KineticTheory.Landau.Implosion.ProfileMaxwellian

/-!
# Construction (BCGJVY §9.6): the long-time limit and Theorem 1.1

The long-time limit in self-similar variables (`constructed_Fm_decay`, `constructed_W_decay`,
`solF_tendsto`, …); Step 3: regularity and blowup at the origin; Theorem 1.1.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff

noncomputable section

open PDEResLib (bracket bracket_pos)

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open FluidEquations.CompressibleEuler.Implosion

section Construction

variable {γ : ℝ} {hγ : 0 ≤ γ} {hc : LandauCoercive γ} {ht : LandauTrilinear γ} {B : Background}
  {Wt : SpatialWeight} {Par : Parameters B (landau γ hγ hc ht)}
  (H : MacroStability B (landau γ hγ hc ht) Wt Par)

/-! ### The long-time limit in self-similar variables -/

/-- `s = −log(1 − t) → ∞` as `t → 1⁻`. -/
theorem tendsto_slog : Tendsto (fun t : ℝ => -Real.log (1 - t)) (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [mem_Ioi, sub_pos]; exact ht
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)

/-- The lift in self-similar variables:
`f(t, (1−t)^{1/r} X, (1−t)^{1/r−1} V) = F(−log(1−t), X, V)`. -/
theorem solf_selfSimilar (B' : Background) (W1 : ℝ → MacroField) (Fm : ℝ → PhaseFn) {t : ℝ}
    (ht : t < 1) (X V : Vel 3) :
    solf H B' W1 Fm t ((1 - t) ^ (1 / B'.r) • X) ((1 - t) ^ (1 / B'.r - 1) • V) =
      solF H B' W1 Fm (-Real.log (1 - t)) X V := by
  have h1 : 0 < 1 - t := by linarith
  simp only [solf, ssLift, Real.rpow_zero, one_mul, smul_smul, ← Real.rpow_add h1,
    Background.cx, Background.cv, neg_add_cancel, Real.rpow_zero, one_smul]

/-- For `s` large (`R_s ≥ |X|`), `C̄_s(X) = C̄(X)`. -/
theorem Cs_eventually (B' : Background) (X : Vel 3) :
    ∀ᶠ s in atTop, B'.Cs s X = soundField B'.P.C X := by
  have hr := B'.P.one_lt_r
  have hR : Tendsto B'.Rs atTop atTop := by
    unfold Background.Rs
    exact (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by linarith))).const_mul_atTop
      (by linarith [B'.one_le_R0])
  filter_upwards [hR.eventually_ge_atTop ‖X‖] with s hs
  have hRp := B'.Rs_pos s
  have h : B'.χ ((B'.Rs s)⁻¹ • X) = 1 := B'.χ_eq_one _ (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRp), inv_mul_le_one₀ hRp]
    exact hs)
  simp [Background.Cs, h]

/-- The limit `M₁^∞ = M_{1,Ū,(3/5)C̄²}` and basis `Φᵢ^∞`. -/
def M1inf (B' : Background) (X V : Vel 3) : ℝ :=
  maxwellian 1 (B'.Ubar X) (3 / 5 * soundField B'.P.C X ^ 2) V

/-- The reference hydrodynamic polynomial in normalized velocity multiplied by the square root of
the limiting Maxwellian. -/
def basisInf (B' : Background) (i : Fin 5) (X V : Vel 3) : ℝ :=
  refPoly i ((soundField B'.P.C X)⁻¹ • (V - B'.Ubar X)) * √(M1inf B' X V)

/-- For `s` large, `F = M̄ + (M₁^∞)^{1/2}(F̃_m + Σᵢ cᵢ(W) Φᵢ^∞)`. -/
theorem solF_eventually (B' : Background) (W1 : ℝ → MacroField) (Fm : ℝ → PhaseFn) (X : Vel 3) :
    ∀ᶠ s in atTop, ∀ V, solF H B' W1 Fm s X V = profileMaxwellian B'.P X V +
      √(M1inf B' X V) * (Fm s X V +
        ∑ i, Background.fmCoef ((W1 s + H.A2 W1 s) X) i * basisInf B' i X V) := by
  filter_upwards [Cs_eventually B' X] with s hs V
  simp only [solF, Background.M, Background.M1, Background.FM_eq_sum, Background.basis,
    Background.rhoS, Background.thetaS, Background.Vring, hs, profileMaxwellian, M1inf,
    basisInf, ImplodingProfile.rho, ImplodingProfile.theta, ImplodingProfile.vel,
    Background.Ubar]

/-- `maxwellian ρ u θ` is continuous. -/
theorem continuous_maxwellian_v (ρ θ : ℝ) (u : Vel 3) : Continuous (maxwellian ρ u θ) := by
  unfold maxwellian; fun_prop

/-- **`L∞` bound of the constructed solution for `k ≥ 2`** ((9.26)–(9.27)): `M ≤ 1`, and
`M₁^{1/2}|F̃| ≲ C̄_s^{−3}⟨X⟩^{−3(r−1)}‖F̃‖_{Y^{2k+2}_{η̄}} ≲ δ^ℓ` by `phase_pointwise_le`
(`2k + 2 ≥ 6`), `C̄_s ≳ ⟨X⟩^{1−r}` and `constructed_Yn_le`. -/
theorem constructed_bounded_of_two_le (h2 : 2 ≤ Par.k) {δ : ℝ} {hR : 1 ≤ δ ^ (-ellR γ B.r)}
    {C : ℝ} {W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} (hcon : IsConstructed H δ hR C W1 Fm) :
    ∃ K : ℝ, ∀ s, 0 ≤ s → ∀ X V,
      solF H (B.atScale (landau γ hγ hc ht) δ hR) W1 Fm s X V ≤ K := by
  obtain ⟨Cp, hCp0, hCp⟩ := phase_pointwise_le B Wt (etaBar B.r) Par.ν_pos Par.ν_le_one
    (k := 2 * Par.k + 2) (by omega)
  obtain ⟨K, hK0, hK⟩ := constructed_Yn_le H C
  obtain ⟨cb, Kb, hcb, -, hb⟩ := Background.SpAux.Cs_bounds B
  refine ⟨1 + √Cp * (cb ^ 3)⁻¹ * K, fun s hs X V => ?_⟩
  set B' := B.atScale (landau γ hγ hc ht) δ hR with hB'
  have hB : B.Sibling B' := sibling_atScale B (landau γ hγ hc ht) hR
  have hfam : IsMacroFamily (etaBar B.r) W1 := hcon.system.1
  have hA2 := (H.A2_solves W1 hfam).1
  have hWr : IsMacroRegular (etaBar B.r) (W1 s + H.A2 W1 s) :=
    Background.isMacroRegular_add_bs (hfam.2.1 s).1 (hA2.2.1 s).1
  have hsmG : PhaseCalc.Sm (fun X V => Fm s X V + B'.FM s (W1 s + H.A2 W1 s) X V) :=
    (hcon.system.2.1.isPhaseRegular s).1.add (Background.FMAux.sm_FM B' s hWr.1)
  set G := Fm s X V + B'.FM s (W1 s + H.A2 W1 s) X V with hG
  have hδ := hcon.delta_pos
  have hδl : δ ^ ell ≤ 1 := Real.rpow_le_one hδ.le hcon.delta_le ell_pos.le
  have hδl0 : 0 ≤ δ ^ ell := Real.rpow_nonneg hδ.le _
  have hj := bracket_pos X
  have hC := B'.Cs_pos s X
  set a := (B'.Cs s X ^ 3)⁻¹ with ha
  have ha0 : 0 ≤ a := by positivity
  set J := bracket X ^ (3 * (B.r - 1)) with hJ
  have hJ0 : 0 < J := Real.rpow_pos_of_pos hj _
  -- `a ≤ c⁻³ J`
  have haJ : a ≤ (cb ^ 3)⁻¹ * J := by
    have h1 : cb * bracket X ^ (-B.r + 1) ≤ B'.Cs s X := (hb B' hB s X).1
    have hp : 0 < cb * bracket X ^ (-B.r + 1) := mul_pos hcb (Real.rpow_pos_of_pos hj _)
    have h3 : (B'.Cs s X ^ 3)⁻¹ ≤ ((cb * bracket X ^ (-B.r + 1)) ^ 3)⁻¹ :=
      inv_anti₀ (pow_pos hp 3) (pow_le_pow_left₀ hp.le h1 3)
    refine h3.trans (le_of_eq ?_)
    rw [mul_pow, mul_inv, hJ, ← Real.rpow_natCast (bracket X ^ (-B.r + 1)) 3,
      ← Real.rpow_mul hj.le, ← Real.rpow_neg hj.le]
    congr 2; push_cast; ring
  have hjJ : bracket X ^ (-(etaBar B.r + 3)) * J ^ 2 = 1 := by
    rw [hJ, ← Real.rpow_natCast, ← Real.rpow_mul hj.le, ← Real.rpow_add hj]
    unfold etaBar; push_cast; ring_nf; exact Real.rpow_zero _
  -- the pointwise bound on `F̃`
  have h1 := (hCp B' hB s hs _ hsmG X V).trans
    (mul_le_mul' le_rfl (hK δ hR W1 Fm hcon s hs))
  have hjη := Real.rpow_nonneg hj.le (-(etaBar B.r + 3))
  rw [← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have hM1 : B'.M1 s X V ≤ a := by
    rw [B'.M1_eq_mu, ha, inv_pow]
    exact mul_le_of_le_one_right (by positivity) (lwp_mu_le_one _)
  have hM1' : 0 ≤ B'.M1 s X V := by
    rw [B'.M1_eq_mu]
    exact mul_nonneg (by positivity) (Implosion.mu_pos_lb _).le
  have hsq : (√(B'.M1 s X V) * G) ^ 2 ≤ (√Cp * (cb ^ 3)⁻¹ * K) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hM1']
    have hG2 : G ^ 2 ≤ Cp * bracket X ^ (-(etaBar B.r + 3)) * a * (K * δ ^ ell) ^ 2 := h1
    have hKd : (K * δ ^ ell) ^ 2 ≤ K ^ 2 := by
      have := mul_le_mul_of_nonneg_left hδl hK0
      nlinarith [mul_nonneg hK0 hδl0]
    calc B'.M1 s X V * G ^ 2 ≤ a * (Cp * bracket X ^ (-(etaBar B.r + 3)) * a * K ^ 2) := by
          gcongr
          exact hG2.trans (mul_le_mul_of_nonneg_left hKd (by positivity))
      _ = Cp * bracket X ^ (-(etaBar B.r + 3)) * a ^ 2 * K ^ 2 := by ring
      _ ≤ Cp * bracket X ^ (-(etaBar B.r + 3)) * ((cb ^ 3)⁻¹ * J) ^ 2 * K ^ 2 := by
          gcongr
      _ = Cp * ((cb ^ 3)⁻¹) ^ 2 * K ^ 2 * (bracket X ^ (-(etaBar B.r + 3)) * J ^ 2) := by ring
      _ = _ := by rw [hjJ, mul_pow, mul_pow, Real.sq_sqrt hCp0]; ring
  have hlin : √(B'.M1 s X V) * G ≤ √Cp * (cb ^ 3)⁻¹ * K :=
    abs_le_of_sq_le_sq' hsq (by positivity) |>.2
  have hM : B'.M s X V ≤ 1 := by rw [B'.M_eq_mu]; exact lwp_mu_le_one _
  show B'.M s X V + √(B'.M1 s X V) * G ≤ _
  linarith

/-- **Pointwise decay of `F̃_m` for `k ≥ 2`**: `|F̃_m(s, X, V)| ≲_X ‖F̃_m(s)‖_{Y^{2k+2}_{η_}} ≲
ε_s^{1/2−ℓ}` by `phase_pointwise_le` and (9.11). -/
theorem constructed_Fm_decay_of_two_le (h2 : 2 ≤ Par.k) {δ : ℝ} {hR : 1 ≤ δ ^ (-ellR γ B.r)}
    {C : ℝ} {W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} (hcon : IsConstructed H δ hR C W1 Fm)
    (X : Vel 3) : ∀ ε, 0 < ε → ∀ᶠ s in atTop, ∀ V, |Fm s X V| ≤ ε := by
  obtain ⟨Cp, hCp0, hCp⟩ := phase_pointwise_le B Wt Par.etaLow Par.ν_pos Par.ν_le_one
    (k := 2 * Par.k + 2) (by omega)
  obtain ⟨cb, Kb, hcb, -, hb⟩ := Background.SpAux.Cs_bounds B
  set B' := B.atScale (landau γ hγ hc ht) δ hR with hB'
  have hB : B.Sibling B' := sibling_atScale B (landau γ hγ hc ht) hR
  have hω : 0 < omega γ B.r := Par.omega_pos
  have hηle : Par.etaLow ≤ etaBar B.r := by
    have := Par.etaLow_gt
    have h0 : 0 ≤ 4 * omega (landau γ hγ hc ht).γ B.r * B.r :=
      mul_nonneg (mul_nonneg (by norm_num) Par.omega_pos.le) (by linarith [B.P.one_lt_r])
    linarith
  have hj := bracket_pos X
  set A := √(Cp * bracket X ^ (-(Par.etaLow + 3)) * ((cb * bracket X ^ (-B.r + 1)) ^ 3)⁻¹) with hA
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hbd : ∀ s, 0 ≤ s → ∀ V, |Fm s X V| ≤
      A * (C * (δ * Real.exp (-(omega γ B.r * s))) ^ (1 / 2 - ell)) := by
    intro s hs V
    have hFr := isPhaseRegular_mono_eta (hcon.system.2.1.isPhaseRegular s) hηle
    have hfin : B'.YkNormSq Wt s Par.ν (2 * Par.k + 2) Par.etaLow (Fm s) < ⊤ :=
      lwp_YkNormSq_lt_top B Wt _ _ _ B' hB s hs _ hFr
    set Y := B'.YkNorm Wt s Par.ν (2 * Par.k + 2) Par.etaLow (Fm s) with hY
    have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
    have eY : B'.YkNormSq Wt s Par.ν (2 * Par.k + 2) Par.etaLow (Fm s) =
        ENNReal.ofReal (Y ^ 2) := by
      rw [hY, Background.YkNorm, Real.sq_sqrt ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hfin.ne]
    have h1 := hCp B' hB s hs (Fm s) hFr.1 X V
    have hjη := Real.rpow_nonneg hj.le (-(Par.etaLow + 3))
    have hC := B'.Cs_pos s X
    rw [eY, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have hp : 0 < cb * bracket X ^ (-B.r + 1) := mul_pos hcb (Real.rpow_pos_of_pos hj _)
    have ha : (B'.Cs s X ^ 3)⁻¹ ≤ ((cb * bracket X ^ (-B.r + 1)) ^ 3)⁻¹ :=
      inv_anti₀ (pow_pos hp 3) (pow_le_pow_left₀ hp.le (hb B' hB s X).1 3)
    have h2 : Fm s X V ^ 2 ≤ (A * Y) ^ 2 := by
      rw [mul_pow, hA, Real.sq_sqrt (by positivity)]
      refine h1.trans ?_
      gcongr
    obtain ⟨b1, -, -, -⟩ := hcon.bounds s hs
    have hX0 : 0 ≤ H.X (2 * Par.k + 2) Par.etaLow (W1 s) := Real.sqrt_nonneg _
    have hYle : Y ≤ C * (δ * Real.exp (-(omega γ B.r * s))) ^ (1 / 2 - ell) := by
      have : Y ≤ C * (B'.eps (landau γ hγ hc ht) δ s) ^ (1 / 2 - ell) := by linarith
      exact this
    calc |Fm s X V| ≤ A * Y := abs_le_of_sq_le_sq' h2 (by positivity) |> fun h =>
          abs_le.2 ⟨h.1, h.2⟩
      _ ≤ _ := mul_le_mul_of_nonneg_left hYle hA0
  intro ε hε
  have hl := ell_lt
  have hlim := (eps_rpow_tendsto (δ := δ) hω (p := 1 / 2 - ell) (by linarith)).const_mul
    (A * C)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (Iic_mem_nhds hε), eventually_ge_atTop 0] with s h1 hs V
  refine (hbd s hs V).trans ?_
  have : A * (C * (δ * Real.exp (-(omega γ B.r * s))) ^ (1 / 2 - ell)) =
      A * C * (δ * Real.exp (-(omega γ B.r * s))) ^ (1 / 2 - ell) := by ring
  rw [this]; exact h1

/-- **The pointwise decay of `F̃_m`** (from (9.11), `‖F̃_m(s)‖_{Y^{2k+2}_{η_}} ≲ ε_s^{1/2−ℓ} → 0`,
and Sobolev embedding in phase space, locally in `X` and uniformly in `V`). Takes
`hk : kL ≤ Par.k` (added 2026-11-16; for `k ≤ 1`, `Y^{2k+2}` does not embed in `L∞(ℝ⁶)` and the
claim is not a consequence of (9.11)–(9.13); the former `sorry` helper
`constructed_Fm_decay_low_k` for that case is deleted). -/
theorem constructed_Fm_decay (hk : kL ≤ Par.k) {δ : ℝ} {hR : 1 ≤ δ ^ (-ellR γ B.r)} {C : ℝ}
    {W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} (hcon : IsConstructed H δ hR C W1 Fm) (X : Vel 3) :
    ∀ ε, 0 < ε → ∀ᶠ s in atTop, ∀ V, |Fm s X V| ≤ ε :=
  constructed_Fm_decay_of_two_le H (by have := kL_eq; omega) hcon X

/-- **The pointwise decay of the macro fields** `W₁ + A₂(W₁) → 0` (from (9.11)–(9.12),
`‖W₁(s)‖_{X^{2k+2}_{η_}} ≲ ε_s^{1/2−ℓ}`, `‖A₂(W₁)(s)‖_{X^{2k+6}_{η_}} ≲ ε_s^{2/3−ℓ}`, and interior
elliptic regularity, Hardy and Sobolev embedding; uses `MacroStability.ϖ_pos`). Takes
`hk : kL ≤ Par.k` like its siblings (added 2026-11-16; then `2k + 2 ≥ 4` and the embedding
`macro_pointwise_le` applies, so the former `k = 0` helper `macro_pointwise_le_two` is deleted). -/
theorem constructed_W_decay (hk : kL ≤ Par.k) {δ : ℝ} {hR : 1 ≤ δ ^ (-ellR γ B.r)}
    {C : ℝ} {W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} (hcon : IsConstructed H δ hR C W1 Fm)
    (X : Vel 3) : Tendsto (fun s => (W1 s + H.A2 W1 s) X) atTop (𝓝 0) := by
  set B' := B.atScale (landau γ hγ hc ht) δ hR with hB'
  have hω : 0 < omega γ B.r := Par.omega_pos
  have hηle : Par.etaLow ≤ etaBar B.r := by
    have := Par.etaLow_gt
    have h0 : 0 ≤ 4 * omega (landau γ hγ hc ht).γ B.r * B.r :=
      mul_nonneg (mul_nonneg (by norm_num) Par.omega_pos.le) (by linarith [B.P.one_lt_r])
    linarith
  obtain ⟨C1, hC10, hC1⟩ : ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ W, IsMacroRegular Par.etaLow W → ∀ X,
      ‖W X‖ ≤ C1 * bracket X ^ (-(Par.etaLow + 3) / 2) * H.X (2 * Par.k + 2) Par.etaLow W := by
    have hk0 : 0 < Par.k := by have := kL_eq; omega
    exact macro_pointwise_le B Wt Par.etaLow Par.ν_pos Par.ν_le_one
      (k := 2 * Par.k + 2) (by omega) ⟨Par.k + 1, by ring⟩ _ (H.ϖ_pos _ _)
  obtain ⟨C2, hC20, hC2⟩ := macro_pointwise_le B Wt Par.etaLow Par.ν_pos Par.ν_le_one
    (k := 2 * Par.k + 6) (by omega) ⟨Par.k + 3, by ring⟩ (H.ϖ (2 * Par.k + 6) Par.etaLow)
    (H.ϖ_pos _ _)
  have hfam : IsMacroFamily (etaBar B.r) W1 := hcon.system.1
  have hA2 := (H.A2_solves W1 hfam).1
  set j := bracket X ^ (-(Par.etaLow + 3) / 2) with hj
  have hj0 : 0 ≤ j := Real.rpow_nonneg (bracket_pos X).le _
  have he : ∀ s, B'.eps (landau γ hγ hc ht) δ s = δ * Real.exp (-(omega γ B.r * s)) :=
    fun s => rfl
  have hbd : ∀ s, 0 ≤ s → ‖(W1 s + H.A2 W1 s) X‖ ≤
      j * C1 * C * (δ * Real.exp (-(omega γ B.r * s))) ^ (1 / 2 - ell) +
        j * C2 * C * (δ * Real.exp (-(omega γ B.r * s))) ^ (2 / 3 - ell) := by
    intro s hs
    obtain ⟨b1, -, b3, -⟩ := hcon.bounds s hs
    rw [he] at b1 b3
    have hY : 0 ≤ B'.YkNorm Wt s Par.ν (2 * Par.k + 2) Par.etaLow (Fm s) := Real.sqrt_nonneg _
    have h1 := hC1 (W1 s) (isMacroRegular_mono_eta (hfam.2.1 s).1 hηle) X
    have h2 := hC2 (H.A2 W1 s) (isMacroRegular_mono_eta (hA2.2.1 s).1 hηle) X
    have hx1 : H.X (2 * Par.k + 2) Par.etaLow (W1 s) ≤
        C * (δ * Real.exp (-(omega γ B.r * s))) ^ (1 / 2 - ell) := by linarith
    calc ‖(W1 s + H.A2 W1 s) X‖ ≤ ‖W1 s X‖ + ‖H.A2 W1 s X‖ := norm_add_le _ _
      _ ≤ C1 * j * H.X (2 * Par.k + 2) Par.etaLow (W1 s) +
          C2 * j * H.X (2 * Par.k + 6) Par.etaLow (H.A2 W1 s) := add_le_add h1 h2
      _ ≤ C1 * j * (C * (δ * Real.exp (-(omega γ B.r * s))) ^ (1 / 2 - ell)) +
          C2 * j * (C * (δ * Real.exp (-(omega γ B.r * s))) ^ (2 / 3 - ell)) := by
          gcongr
      _ = _ := by ring
  have hlim : Tendsto (fun s : ℝ =>
      j * C1 * C * (δ * Real.exp (-(omega γ B.r * s))) ^ (1 / 2 - ell) +
        j * C2 * C * (δ * Real.exp (-(omega γ B.r * s))) ^ (2 / 3 - ell)) atTop (𝓝 0) := by
    have hl := ell_lt
    have a := (eps_rpow_tendsto (δ := δ) hω (p := 1 / 2 - ell) (by linarith)).const_mul
      (j * C1 * C)
    have b := (eps_rpow_tendsto (δ := δ) hω (p := 2 / 3 - ell) (by linarith)).const_mul
      (j * C2 * C)
    simpa using a.add b
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with s hs
  exact hbd s hs

/-- **Convergence to the profile Maxwellian** along `s → ∞`, locally uniformly in `V`:
`F(σ, X, V_σ) → M̄(X, V₀)` when `σ → ∞`, `V_σ → V₀`. -/
theorem solF_tendsto (hk : kL ≤ Par.k) {δ : ℝ} {hR : 1 ≤ δ ^ (-ellR γ B.r)} {C : ℝ}
    {W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} (hcon : IsConstructed H δ hR C W1 Fm) (X V₀ : Vel 3)
    {ι : Type*} {l : Filter ι} {σ : ι → ℝ} {Vf : ι → Vel 3} (hσ : Tendsto σ l atTop)
    (hV : Tendsto Vf l (𝓝 V₀)) :
    Tendsto (fun i => solF H (B.atScale (landau γ hγ hc ht) δ hR) W1 Fm (σ i) X (Vf i)) l
      (𝓝 (profileMaxwellian B.P X V₀)) := by
  set B' := B.atScale (landau γ hγ hc ht) δ hR
  have hev := hσ.eventually (solF_eventually H B' W1 Fm X)
  have hlim : Tendsto (fun i => profileMaxwellian B'.P X (Vf i) +
      √(M1inf B' X (Vf i)) * (Fm (σ i) X (Vf i) +
        ∑ j, Background.fmCoef ((W1 (σ i) + H.A2 W1 (σ i)) X) j * basisInf B' j X (Vf i))) l
      (𝓝 (profileMaxwellian B.P X V₀ + √(M1inf B' X V₀) *
        (0 + ∑ j, Background.fmCoef 0 j * basisInf B' j X V₀))) := by
    have hpM : Continuous (profileMaxwellian B'.P X) := continuous_maxwellian_v _ _ _
    have hM1 : Continuous (fun V => √(M1inf B' X V)) :=
      (continuous_maxwellian_v _ _ _).sqrt
    have hb : ∀ j, Continuous (basisInf B' j X) := fun j => by
      unfold basisInf
      have hc : Continuous (fun V : Vel 3 => (soundField B'.P.C X)⁻¹ • (V - B'.Ubar X)) := by
        fun_prop
      exact ((Background.continuous_refPoly j).comp hc).mul hM1
    have hFm : Tendsto (fun i => Fm (σ i) X (Vf i)) l (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hσ.eventually (constructed_Fm_decay H hk hcon X (ε / 2) (by linarith))]
        with i hi
      rw [Real.dist_eq, sub_zero]
      exact (hi _).trans_lt (by linarith)
    have hW := (constructed_W_decay H hk hcon X).comp hσ
    refine ((hpM.tendsto V₀).comp hV).add (((hM1.tendsto V₀).comp hV).mul (hFm.add ?_))
    refine tendsto_finsetSum _ fun j _ => ?_
    exact (((contDiff_fmCoef j).continuous.tendsto 0).comp hW).mul ((hb j).tendsto V₀ |>.comp hV)
  have h0 : ∑ j, Background.fmCoef (0 : Vel 3 × ℝ × ℝ) j * basisInf B' j X V₀ = 0 := by
    simp [Background.fmCoef, Fin.sum_univ_five]
  rw [h0, add_zero, mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with i hi
  exact (hi (Vf i)).symm

/-- The velocity moments of the lift at `x = (1−t)^{1/r}X`, rescaled, are the moments of `F(s)`. -/
theorem lift_moments (B' : Background) (W1 : ℝ → MacroField) (Fm : ℝ → PhaseFn) {t : ℝ}
    (ht : t < 1) (X : Vel 3) :
    (1 - t) ^ (3 * (B'.r - 1) / B'.r) *
        massDensity (solf H B' W1 Fm t) ((1 - t) ^ (1 / B'.r) • X) =
      ∫ V, solF H B' W1 Fm (-Real.log (1 - t)) X V ∧
    (1 - t) ^ (4 * (B'.r - 1) / B'.r) •
        momentumDensity (solf H B' W1 Fm t) ((1 - t) ^ (1 / B'.r) • X) =
      ∫ V, solF H B' W1 Fm (-Real.log (1 - t)) X V • V ∧
    (1 - t) ^ (5 * (B'.r - 1) / B'.r) *
        energyDensity (solf H B' W1 Fm t) ((1 - t) ^ (1 / B'.r) • X) =
      ∫ V, ‖V‖ ^ 2 * solF H B' W1 Fm (-Real.log (1 - t)) X V := by
  have h1 : 0 < 1 - t := by linarith
  have hr : 0 < B'.r := by linarith [B'.P.one_lt_r]
  set a := (1 - t) ^ (-(1 / B'.r - 1)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos h1 _
  set G := fun V => solF H B' W1 Fm (-Real.log (1 - t)) X V with hG
  have hf : ∀ v, solf H B' W1 Fm t ((1 - t) ^ (1 / B'.r) • X) v = G (a • v) := fun v => by
    simp only [solf, ssLift, Real.rpow_zero, one_mul, smul_smul, ← Real.rpow_add h1,
      Background.cx, Background.cv, neg_add_cancel, one_smul, hG, ha]
  have hpow : ∀ k : ℕ, (1 - t) ^ ((k : ℝ) * (B'.r - 1) / B'.r) = a ^ k := fun k => by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul h1.le]
    congr 1; field_simp; ring
  have hfr : Module.finrank ℝ (Vel 3) = 3 := finrank_euclideanSpace_fin
  have hint : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : Vel 3 → F),
      ∫ v, φ (a • v) = (a ^ 3)⁻¹ • ∫ V, φ V := fun φ => by
    rw [Measure.integral_comp_smul, hfr, abs_of_pos (inv_pos.mpr (pow_pos ha0 3))]
  refine ⟨?_, ?_, ?_⟩
  · unfold massDensity
    simp_rw [hf]
    rw [hint, smul_eq_mul, ← mul_assoc, show (3 : ℝ) * (B'.r - 1) / B'.r =
      ((3 : ℕ) : ℝ) * (B'.r - 1) / B'.r by norm_num, hpow, mul_inv_cancel₀ (pow_pos ha0 3).ne',
      one_mul]
  · unfold momentumDensity
    have e : ∀ v : Vel 3, solf H B' W1 Fm t ((1 - t) ^ (1 / B'.r) • X) v • v =
        a⁻¹ • (G (a • v) • (a • v)) := fun v => by
      rw [hf, smul_comm a⁻¹, smul_smul a⁻¹ a, inv_mul_cancel₀ ha0.ne', one_smul]
    simp_rw [e]
    rw [integral_smul, hint (fun V => G V • V), smul_smul, smul_smul,
      show (4 : ℝ) * (B'.r - 1) / B'.r = ((4 : ℕ) : ℝ) * (B'.r - 1) / B'.r by norm_num, hpow]
    rw [show a ^ 4 * a⁻¹ * (a ^ 3)⁻¹ = 1 by field_simp, one_smul]
  · unfold energyDensity
    have e : ∀ v : Vel 3, ‖v‖ ^ 2 * solf H B' W1 Fm t ((1 - t) ^ (1 / B'.r) • X) v =
        (a ^ 2)⁻¹ * (‖a • v‖ ^ 2 * G (a • v)) := fun v => by
      rw [hf, norm_smul, Real.norm_eq_abs, abs_of_pos ha0]
      field_simp
    simp_rw [e]
    rw [integral_const_mul, hint (fun V => ‖V‖ ^ 2 * G V), smul_eq_mul, ← mul_assoc,
      ← mul_assoc, show (5 : ℝ) * (B'.r - 1) / B'.r = ((5 : ℕ) : ℝ) * (B'.r - 1) / B'.r by
        norm_num, hpow, show a ^ 5 * (a ^ 2)⁻¹ * (a ^ 3)⁻¹ = 1 by field_simp, one_mul]

/-! ### Step 3: regularity and blowup at the origin -/

/-- `P.vel 0` vanishes. -/
theorem vel_zero (P : ImplodingProfile) : P.vel 0 = 0 := by
  simp [ImplodingProfile.vel, velField]

/-- `Ū` does not vanish identically on the unit ball (by the continuity equation (2.9) at `X = 0`:
`div Ū(0) = 3(1/r − 1) ≠ 0`). -/
theorem exists_vel_ne (P : ImplodingProfile) : ∃ X : Vel 3, ‖X‖ ≤ 1 ∧ P.vel X ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hev : velField P.U =ᶠ[𝓝 (0 : Vel 3)] fun _ => 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Vel 3) one_pos] with X hX
    exact hcon X (by simpa using (le_of_lt (by simpa using hX)))
  have hd : fderiv ℝ (velField P.U) 0 = 0 := by
    rw [hev.fderiv_eq]; simp
  have hdiv : div3 (velField P.U) 0 = 0 := by simp [div3, hd]
  have h := P.euler_sound 0
  have hv0 : velField P.U 0 = 0 := vel_zero P
  rw [hdiv, hv0, smul_zero, add_zero, map_zero, mul_zero, zero_add] at h
  obtain ⟨c, K, hc, hb⟩ := P.sound_comparable
  have hC : 0 < soundField P.C 0 :=
    lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos (bracket_pos (0 : Vel 3)) _)) (hb 0).1
  have hr := P.one_lt_r
  have : 1 / P.r - 1 < 0 := by
    rw [sub_neg, div_lt_one (by linarith)]; exact hr
  nlinarith

/-- `M̄(X, 0) < M̄(0, 0)` where `Ū(X) ≠ 0`. -/
theorem profileMaxwellian_zero_lt (B' : Background) {X : Vel 3} (hX : B'.P.vel X ≠ 0) :
    profileMaxwellian B'.P X 0 < profileMaxwellian B'.P 0 0 := by
  obtain ⟨s, hs1, hs2⟩ := ((Cs_eventually B' X).and (Cs_eventually B' 0)).exists
  have hM : ∀ Y, B'.Cs s Y = soundField B'.P.C Y → profileMaxwellian B'.P Y 0 =
      mu (B'.Vring s Y 0) := fun Y hY => by
    rw [← B'.M_eq_mu]
    simp only [Background.M, Background.rhoS, Background.thetaS, hY, profileMaxwellian,
      ImplodingProfile.rho, ImplodingProfile.theta, ImplodingProfile.vel, Background.Ubar]
  rw [hM X hs1, hM 0 hs2, mu_eq_gauss]
  have h0 : B'.Vring s 0 0 = 0 := by
    simp [Background.Vring, Background.Ubar, vel_zero]
  have hne : B'.Vring s X 0 ≠ 0 := by
    simp only [Background.Vring, zero_sub, smul_neg, neg_ne_zero]
    exact smul_ne_zero (inv_ne_zero (B'.Cs_pos s X).ne') hX
  rw [h0]
  have hpos : 0 < ‖B'.Vring s X 0‖ := norm_pos_iff.mpr hne
  have hc : 0 < (2 * π * (3 / 5) : ℝ) ^ (-(3 : ℝ) / 2) := by positivity
  refine mul_lt_mul_of_pos_left ?_ hc
  simp only [gauss, norm_zero]
  exact Real.exp_lt_exp.mpr (by nlinarith)

/-- `(1 − t)^a → 0` as `t → 1⁻` for `a > 0`. -/
theorem tendsto_one_sub_rpow {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => (1 - t) ^ a) (𝓝[<] 1) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 0) := by
    rw [show (0 : ℝ) = 1 - 1 by norm_num]; exact tendsto_const_nhds.sub tendsto_id
  have h2 : Tendsto (fun x : ℝ => x ^ a) (𝓝 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
    rwa [Real.zero_rpow ha.ne'] at this
  exact (h2.comp h1).mono_left nhdsWithin_le_nhds

/-- The lift at `x = (1−t)^{1/r} X` with unscaled velocity. -/
theorem solf_selfSimilar' (B' : Background) (W1 : ℝ → MacroField) (Fm : ℝ → PhaseFn) {t : ℝ}
    (ht : t < 1) (X v : Vel 3) :
    solf H B' W1 Fm t ((1 - t) ^ (1 / B'.r) • X) v =
      solF H B' W1 Fm (-Real.log (1 - t)) X ((1 - t) ^ (-(1 / B'.r - 1)) • v) := by
  have h1 : 0 < 1 - t := by linarith
  simp only [solf, ssLift, Real.rpow_zero, one_mul, smul_smul, ← Real.rpow_add h1,
    Background.cx, Background.cv, neg_add_cancel, one_smul]

/-- **`L∞` bound of the constructed solution** ((9.26)–(9.27): `M ≤ µ(0)`, and the perturbation
`M₁^{1/2}(F̃_m + F_M)` is bounded by weighted Sobolev embedding from (9.13)). Takes
`hk : kL ≤ Par.k` (added 2026-11-16; the former `sorry` helper `constructed_bounded_low_k` for
`k ≤ 1`, where `Y^{2k+2}` does not embed in `L∞`, is deleted). -/
theorem constructed_bounded (hk : kL ≤ Par.k) {δ : ℝ} {hR : 1 ≤ δ ^ (-ellR γ B.r)} {C : ℝ}
    {W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} (hcon : IsConstructed H δ hR C W1 Fm) :
    ∃ K : ℝ, ∀ s, 0 ≤ s → ∀ X V,
      solF H (B.atScale (landau γ hγ hc ht) δ hR) W1 Fm s X V ≤ K :=
  constructed_bounded_of_two_le H (by have := kL_eq; omega) hcon

/-- **Smoothness away from the origin, uniformly up to `t = 1`** ((9.28)–(9.34): derivatives of
order `≤ 16` of `f` at `x ≠ 0` are bounded uniformly in `t`, from the `Y^{2k+2}_{η̄}` bound
(9.13), weighted Sobolev embedding and the decay of the profile). Takes `hk : kL ≤ Par.k`
(added 2026-11-16: order 16 needs `k` large, cf. (9.28)–(9.34); false for small `k`). -/
theorem constructed_smooth_away (hk : kL ≤ Par.k) {δ : ℝ} {hR : 1 ≤ δ ^ (-ellR γ B.r)} {C : ℝ}
    {W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} (hcon : IsConstructed H δ hR C W1 Fm) :
    ∀ x : Vel 3, x ≠ 0 → ∀ v, ∀ j : ℕ, j ≤ 16 → ∃ K : ℝ, ∀ t ∈ Ico (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ j (fun p : Vel 3 × Vel 3 =>
        solf H (B.atScale (landau γ hγ hc ht) δ hR) W1 Fm t p.1 p.2) (x, v)‖ ≤ K :=
  sa_smooth_away H hk hcon

/-- **Step 3 of the proof of Theorem 1.1** ((9.26)–(9.34)): result (a): `L∞` bound, Hölder and
gradient blowup at `x = 0`, and smoothness away from `x = 0` up to order 16 (`2k − 2d ≥ 16`). -/
theorem regularity_properties (hadm : Admissible γ B.r) (hk : kL ≤ Par.k) :
    ∀ δ hR C W1 Fm, IsConstructed H δ hR C W1 Fm →
      let f := solf H (B.atScale (landau γ hγ hc ht) δ hR) W1 Fm
      (∃ K : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, f t x v ≤ K) ∧
      (∀ (α : NNReal), 0 < α → α ≤ 1 → ∀ K : NNReal, ∃ t₀ < (1 : ℝ),
        ∀ t ∈ Ioo t₀ 1, ¬ HolderWith K α (fun x => f t x 0)) ∧
      (∀ v (M : ℝ), ∃ t₀ < (1 : ℝ), ∀ t ∈ Ioo t₀ 1, ∃ x : Vel 3,
        ‖x‖ ≤ (1 - t) ^ (1 / B.r) ∧ M < ‖fderiv ℝ (fun y => f t y v) x‖) ∧
      (∀ x : Vel 3, x ≠ 0 → ∀ v, ∀ j : ℕ, j ≤ 16 → ∃ K : ℝ, ∀ t ∈ Ico (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ j (fun p : Vel 3 × Vel 3 => f t p.1 p.2) (x, v)‖ ≤ K) := by
  intro δ hR C W1 Fm hcon f
  have _unused := And.intro hadm hk
  set B' := B.atScale (landau γ hγ hc ht) δ hR with hB'
  have hr : 0 < B.r := by linarith [B.P.one_lt_r]
  have hσ0 : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 ≤ t ∧ t < 1 := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)]
      with t ht ht'
    exact ⟨ht'.1.le, ht⟩
  -- profile non-constancy near the origin
  obtain ⟨X₂, hX₂1, hX₂⟩ := exists_vel_ne B.P
  have hd : profileMaxwellian B.P X₂ 0 < profileMaxwellian B.P 0 0 :=
    profileMaxwellian_zero_lt B' (X := X₂) hX₂
  set d := profileMaxwellian B.P 0 0 - profileMaxwellian B.P X₂ 0 with hd_def
  have hd0 : 0 < d := by rw [hd_def]; linarith
  -- convergence of `f` along `x = (1−t)^{1/r} X`, any fixed `v`
  have hconv : ∀ (X v : Vel 3), Tendsto (fun t => f t ((1 - t) ^ (1 / B.r) • X) v) (𝓝[<] 1)
      (𝓝 (profileMaxwellian B.P X 0)) := by
    intro X v
    have hV : Tendsto (fun t : ℝ => (1 - t) ^ (-(1 / B'.r - 1)) • v) (𝓝[<] 1) (𝓝 0) := by
      have ha : 0 < -(1 / B'.r - 1) := by
        have : 1 / B'.r < 1 := (div_lt_one (show (0 : ℝ) < B'.r from hr)).mpr B.P.one_lt_r
        linarith
      have := (tendsto_one_sub_rpow ha).smul_const v
      simpa using this
    have h := solF_tendsto H hk hcon X 0 tendsto_slog hV
    refine h.congr' ?_
    filter_upwards [hσ0] with t ht
    exact (solf_selfSimilar' H B' W1 Fm ht.2 X v).symm
  refine ⟨?_, ?_, ?_, constructed_smooth_away H hk hcon⟩
  · obtain ⟨K, hK⟩ := constructed_bounded H hk hcon
    refine ⟨K, fun t ht x v => ?_⟩
    have h1 : 0 < 1 - t := by linarith [ht.2]
    have hs : 0 ≤ -Real.log (1 - t) :=
      neg_nonneg.mpr (Real.log_nonpos h1.le (by linarith [ht.1]))
    simp only [f, solf, ssLift, Real.rpow_zero, one_mul]
    exact hK _ hs _ _
  · -- Hölder blowup
    intro α hα _ K
    have hα' : (0 : ℝ) < α := hα
    have h0 := hconv 0 0
    have h2 := hconv X₂ 0
    have hD : Tendsto (fun t : ℝ => (K : ℝ) * ((1 - t) ^ (1 / B.r) * ‖X₂‖) ^ (α : ℝ))
        (𝓝[<] 1) (𝓝 0) := by
      have h3 : Tendsto (fun t : ℝ => (1 - t) ^ (1 / B.r) * ‖X₂‖) (𝓝[<] 1) (𝓝 0) := by
        have := (tendsto_one_sub_rpow (a := 1 / B.r) (by positivity)).mul_const ‖X₂‖
        simpa using this
      have h4 : Tendsto (fun x : ℝ => x ^ (α : ℝ)) (𝓝 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 (α : ℝ) (Or.inr hα'.le)).tendsto
        rwa [Real.zero_rpow hα'.ne'] at this
      have := (h4.comp h3).const_mul (K : ℝ)
      simpa using this
    have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), (0 ≤ t ∧ t < 1) ∧
        |f t ((1 - t) ^ (1 / B.r) • 0) 0 - profileMaxwellian B.P 0 0| < d / 4 ∧
        |f t ((1 - t) ^ (1 / B.r) • X₂) 0 - profileMaxwellian B.P X₂ 0| < d / 4 ∧
        (K : ℝ) * ((1 - t) ^ (1 / B.r) * ‖X₂‖) ^ (α : ℝ) < d / 2 := by
      refine hσ0.and ((Metric.tendsto_nhds.mp h0 _ (by linarith)).and
        ((Metric.tendsto_nhds.mp h2 _ (by linarith)).and
          (hD.eventually (gt_mem_nhds (by linarith)))))
    obtain ⟨t₀, ht₀, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
    refine ⟨t₀, ht₀, fun t ht hH => ?_⟩
    obtain ⟨-, e0, e2, eK⟩ := hsub ht
    have hdist := hH.dist_le ((1 - t) ^ (1 / B.r) • X₂) 0
    rw [smul_zero] at e0
    rw [Real.dist_eq] at hdist
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _)] at hdist
    have : d ≤ |f t ((1 - t) ^ (1 / B.r) • X₂) 0 - f t 0 0| + d / 2 := by
      rw [hd_def]
      have := abs_sub_abs_le_abs_sub (f t ((1 - t) ^ (1 / B.r) • X₂) 0 - f t 0 0)
        (profileMaxwellian B.P X₂ 0 - profileMaxwellian B.P 0 0)
      rw [abs_sub_comm (profileMaxwellian B.P X₂ 0) _] at this
      have h5 : |profileMaxwellian B.P 0 0 - profileMaxwellian B.P X₂ 0| = d := by
        rw [hd_def, abs_of_pos hd0]
      rw [abs_sub_comm] at h5
      have h6 := abs_sub_le (f t ((1 - t) ^ (1 / B.r) • X₂) 0 - f t 0 0)
        (f t ((1 - t) ^ (1 / B.r) • X₂) 0 - profileMaxwellian B.P X₂ 0 -
          (f t 0 0 - profileMaxwellian B.P 0 0)) 0
      have h7 : |profileMaxwellian B.P X₂ 0 - profileMaxwellian B.P 0 0| ≤
          |f t ((1 - t) ^ (1 / B.r) • X₂) 0 - f t 0 0| +
            |f t ((1 - t) ^ (1 / B.r) • X₂) 0 - profileMaxwellian B.P X₂ 0| +
            |f t 0 0 - profileMaxwellian B.P 0 0| := by
        have := abs_sub_le (profileMaxwellian B.P X₂ 0 - profileMaxwellian B.P 0 0)
          (f t ((1 - t) ^ (1 / B.r) • X₂) 0 - f t 0 0) 0
        calc _ ≤ |f t ((1 - t) ^ (1 / B.r) • X₂) 0 - f t 0 0| +
              |(profileMaxwellian B.P X₂ 0 - profileMaxwellian B.P 0 0) -
                (f t ((1 - t) ^ (1 / B.r) • X₂) 0 - f t 0 0)| := by
              have := abs_sub_abs_le_abs_sub (profileMaxwellian B.P X₂ 0 -
                profileMaxwellian B.P 0 0) (f t ((1 - t) ^ (1 / B.r) • X₂) 0 - f t 0 0)
              linarith
          _ ≤ _ := by
              have := abs_sub (f t ((1 - t) ^ (1 / B.r) • X₂) 0 - profileMaxwellian B.P X₂ 0)
                (f t 0 0 - profileMaxwellian B.P 0 0)
              rw [abs_sub_comm (profileMaxwellian B.P X₂ 0 - _) _]
              have e : (f t ((1 - t) ^ (1 / B.r) • X₂) 0 - f t 0 0) -
                  (profileMaxwellian B.P X₂ 0 - profileMaxwellian B.P 0 0) =
                  (f t ((1 - t) ^ (1 / B.r) • X₂) 0 - profileMaxwellian B.P X₂ 0) -
                    (f t 0 0 - profileMaxwellian B.P 0 0) := by ring
              rw [e]; linarith
      linarith
    have h8 : |f t ((1 - t) ^ (1 / B.r) • X₂) 0 - f t 0 0| ≤
        (K : ℝ) * ((1 - t) ^ (1 / B.r) * ‖X₂‖) ^ (α : ℝ) := hdist
    linarith
  · -- gradient blowup
    intro v M
    have hSS := selfSimilar_of_system H (sibling_atScale B (landau γ hγ hc ht) hR) hcon.system
    have hK := isKineticSolution_of_selfSimilar (landau γ hγ hc ht) (by simp) hSS
    have h0 := hconv 0 v
    have h2 := hconv X₂ v
    have hD : Tendsto (fun t : ℝ => max M 0 * (1 - t) ^ (1 / B.r)) (𝓝[<] 1) (𝓝 0) := by
      have := (tendsto_one_sub_rpow (a := 1 / B.r) (by positivity)).const_mul (max M 0)
      simpa using this
    have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), (0 ≤ t ∧ t < 1) ∧
        |f t ((1 - t) ^ (1 / B.r) • 0) v - profileMaxwellian B.P 0 0| < d / 4 ∧
        |f t ((1 - t) ^ (1 / B.r) • X₂) v - profileMaxwellian B.P X₂ 0| < d / 4 ∧
        max M 0 * (1 - t) ^ (1 / B.r) < d / 2 :=
      hσ0.and ((Metric.tendsto_nhds.mp h0 _ (by linarith)).and
        ((Metric.tendsto_nhds.mp h2 _ (by linarith)).and
          (hD.eventually (gt_mem_nhds (by linarith)))))
    obtain ⟨t₀, ht₀, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
    refine ⟨t₀, ht₀, fun t ht => ?_⟩
    obtain ⟨⟨ht0, ht1⟩, e0, e2, eK⟩ := hsub ht
    rw [smul_zero] at e0
    by_contra hcon'
    push Not at hcon'
    set ρ := (1 - t) ^ (1 / B.r) with hρ
    have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (by linarith) _
    have hcd : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => f t p.1 p.2) := hK.2.1 t ⟨ht0, ht1⟩
    have hdiff : ∀ y ∈ Metric.closedBall (0 : Vel 3) ρ,
        DifferentiableAt ℝ (fun y => f t y v) y := fun y _ => by
      have hg : DifferentiableAt ℝ (fun y : Vel 3 => (y, v)) y :=
        differentiableAt_id.prodMk (differentiableAt_const v)
      have h := ((hcd.differentiable (by simp)) (y, v)).comp y hg
      exact h
    have hbound : ∀ y ∈ Metric.closedBall (0 : Vel 3) ρ,
        ‖fderiv ℝ (fun y => f t y v) y‖ ≤ max M 0 := fun y hy =>
      (hcon' y (by simpa using hy)).trans (le_max_left _ _)
    have hx₂ : ρ • X₂ ∈ Metric.closedBall (0 : Vel 3) ρ := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ0]
      exact mul_le_of_le_one_right hρ0 hX₂1
    have hmvt := (convex_closedBall (0 : Vel 3) ρ).norm_image_sub_le_of_norm_fderiv_le hdiff
      hbound (Metric.mem_closedBall_self hρ0) hx₂
    rw [sub_zero, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ0] at hmvt
    have h9 : max M 0 * (ρ * ‖X₂‖) ≤ max M 0 * ρ :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hρ0 hX₂1) (le_max_right _ _)
    have h5 : |profileMaxwellian B.P X₂ 0 - profileMaxwellian B.P 0 0| = d := by
      rw [hd_def, abs_sub_comm, abs_of_pos hd0]
    have h7 : |profileMaxwellian B.P X₂ 0 - profileMaxwellian B.P 0 0| ≤
        |f t (ρ • X₂) v - f t 0 v| + |f t (ρ • X₂) v - profileMaxwellian B.P X₂ 0| +
          |f t 0 v - profileMaxwellian B.P 0 0| := by
      have e : profileMaxwellian B.P X₂ 0 - profileMaxwellian B.P 0 0 =
          (f t (ρ • X₂) v - f t 0 v) - (f t (ρ • X₂) v - profileMaxwellian B.P X₂ 0) +
            (f t 0 v - profileMaxwellian B.P 0 0) := by ring
      rw [e]
      exact (abs_add_le _ _).trans (by gcongr; exact abs_sub _ _)
    linarith

/-- **Step 2 of the proof of Theorem 1.1** ((9.26b)): result (b), the hydrodynamic limit (1.6) in
self-similar variables. -/
theorem hydrodynamic_limit (hadm : Admissible γ B.r) (hk : kL ≤ Par.k) :
    ∀ δ hR C W1 Fm, IsConstructed H δ hR C W1 Fm →
      let f := solf H (B.atScale (landau γ hγ hc ht) δ hR) W1 Fm
      ∀ X V : Vel 3, Tendsto
        (fun t => f t ((1 - t) ^ (1 / B.r) • X) ((1 - t) ^ (1 / B.r - 1) • V))
        (𝓝[<] 1) (𝓝 (profileMaxwellian B.P X V)) := by
  have _unused := And.intro hadm hk
  intro δ hR C W1 Fm hcon f X V
  have h := solF_tendsto H hk hcon X V tendsto_slog (tendsto_const_nhds (x := V))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (solf_selfSimilar H _ W1 Fm ht X V).symm

/-- **Step 2 of the proof of Theorem 1.1** ((9.25)–(9.26)): result (c), the implosion (1.7) of the
hydrodynamic fields. -/
theorem implosion_fields (hadm : Admissible γ B.r) (hk : kL ≤ Par.k) :
    ∀ δ hR C W1 Fm, IsConstructed H δ hR C W1 Fm →
      let f := solf H (B.atScale (landau γ hγ hc ht) δ hR) W1 Fm
      (∀ X : Vel 3, Tendsto
        (fun t => (1 - t) ^ (3 * (B.r - 1) / B.r) *
          massDensity (f t) ((1 - t) ^ (1 / B.r) • X)) (𝓝[<] 1) (𝓝 (B.P.rho X))) ∧
      (∀ X : Vel 3, Tendsto
        (fun t => (1 - t) ^ (4 * (B.r - 1) / B.r) •
          momentumDensity (f t) ((1 - t) ^ (1 / B.r) • X)) (𝓝[<] 1)
          (𝓝 (B.P.rho X • B.P.vel X))) ∧
      (∀ X : Vel 3, Tendsto
        (fun t => (1 - t) ^ (5 * (B.r - 1) / B.r) *
          energyDensity (f t) ((1 - t) ^ (1 / B.r) • X)) (𝓝[<] 1)
          (𝓝 (3 * B.P.rho X * B.P.theta X + B.P.rho X * ‖B.P.vel X‖ ^ 2))) := by
  have _unused := And.intro hadm hk
  intro δ hR C W1 Fm hcon f
  set B' := B.atScale (landau γ hγ hc ht) δ hR with hB'
  -- the moments of `F(s)`
  have hmo : ∀ s, 0 ≤ s → ∀ X, ∫ V, solF H B' W1 Fm s X V =
        B'.Cs s X ^ 3 + ((W1 s + H.A2 W1 s) X).2.1 + ((W1 s + H.A2 W1 s) X).2.2 ∧
      ∫ V, solF H B' W1 Fm s X V • V =
        (B'.Cs s X ^ 3 + ((W1 s + H.A2 W1 s) X).2.1 + ((W1 s + H.A2 W1 s) X).2.2) •
          B'.Ubar X + B'.Cs s X • ((W1 s + H.A2 W1 s) X).1 ∧
      ∫ V, ‖V‖ ^ 2 * solF H B' W1 Fm s X V =
        (B'.Cs s X ^ 3 + ((W1 s + H.A2 W1 s) X).2.1 + ((W1 s + H.A2 W1 s) X).2.2) *
            ‖B'.Ubar X‖ ^ 2 + 2 * B'.Cs s X * ⟪B'.Ubar X, ((W1 s + H.A2 W1 s) X).1⟫ +
          3 * B'.Cs s X ^ 2 * (((W1 s + H.A2 W1 s) X).2.1 + 3 / 5 * B'.Cs s X ^ 3) := by
    intro s hs X
    have hreg := Implosion.IsRegularFamily.isPhaseRegular hcon.system.2.1 s
    have hgS : IsSchwartzFn (Fm s X) := hreg.schwartzFn X
    have hgm : ∀ j, pairV (Fm s X) (B'.basis j s X) = 0 := fun j => by
      rw [← (hcon.system.2.2.1 s hs).1]; exact pairV_projMicro_basis B' s _ X j
    exact moments_solF B' s X (Fm s) hgS hgm (W1 s + H.A2 W1 s)
  -- the limits `s → ∞`
  have hW := fun X => constructed_W_decay H hk hcon X
  have hCsT : ∀ X, Tendsto (fun s => B'.Cs s X) atTop (𝓝 (soundField B.P.C X)) := fun X =>
    tendsto_const_nhds.congr' ((Cs_eventually B' X).mono fun s h => h.symm)
  have hU1 : ∀ X, Tendsto (fun s => ((W1 s + H.A2 W1 s) X).1) atTop (𝓝 0) := fun X => by
    have := (continuous_fst.tendsto (0 : Vel 3 × ℝ × ℝ)).comp (hW X)
    simpa only [Function.comp_def, Prod.fst_zero] using this
  have hP : ∀ X, Tendsto (fun s => ((W1 s + H.A2 W1 s) X).2.1) atTop (𝓝 0) := fun X => by
    have := ((continuous_fst.comp continuous_snd).tendsto (0 : Vel 3 × ℝ × ℝ)).comp (hW X)
    simpa only [Function.comp_def, Prod.fst_zero, Prod.snd_zero] using this
  have hBt : ∀ X, Tendsto (fun s => ((W1 s + H.A2 W1 s) X).2.2) atTop (𝓝 0) := fun X => by
    have := ((continuous_snd.comp continuous_snd).tendsto (0 : Vel 3 × ℝ × ℝ)).comp (hW X)
    simpa only [Function.comp_def, Prod.snd_zero] using this
  have hm : ∀ X, Tendsto (fun s => B'.Cs s X ^ 3 + ((W1 s + H.A2 W1 s) X).2.1 +
      ((W1 s + H.A2 W1 s) X).2.2) atTop (𝓝 (B.P.rho X)) := fun X => by
    have := (((hCsT X).pow 3).add (hP X)).add (hBt X)
    simpa [ImplodingProfile.rho] using this
  have hσ0 : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 ≤ -Real.log (1 - t) ∧ t < 1 := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)]
      with t ht ht'
    exact ⟨neg_nonneg.mpr (Real.log_nonpos (by linarith [ht'.2]) (by linarith [ht'.1])), ht⟩
  refine ⟨fun X => ?_, fun X => ?_, fun X => ?_⟩
  · refine ((hm X).comp tendsto_slog).congr' ?_
    filter_upwards [hσ0] with t ht
    exact ((lift_moments H B' W1 Fm ht.2 X).1.trans (hmo _ ht.1 X).1).symm
  · have hlim : Tendsto (fun s => (B'.Cs s X ^ 3 + ((W1 s + H.A2 W1 s) X).2.1 +
        ((W1 s + H.A2 W1 s) X).2.2) • B'.Ubar X + B'.Cs s X • ((W1 s + H.A2 W1 s) X).1) atTop
        (𝓝 (B.P.rho X • B.P.vel X)) := by
      have := ((hm X).smul_const (B'.Ubar X)).add ((hCsT X).smul (hU1 X))
      have e : B.P.rho X • B.P.vel X =
          B.P.rho X • B'.Ubar X + soundField B.P.C X • (0 : Vel 3) := by
        rw [smul_zero, add_zero]; rfl
      rw [e]; exact this
    refine (hlim.comp tendsto_slog).congr' ?_
    filter_upwards [hσ0] with t ht
    exact ((lift_moments H B' W1 Fm ht.2 X).2.1.trans (hmo _ ht.1 X).2.1).symm
  · have hlim : Tendsto (fun s => (B'.Cs s X ^ 3 + ((W1 s + H.A2 W1 s) X).2.1 +
        ((W1 s + H.A2 W1 s) X).2.2) * ‖B'.Ubar X‖ ^ 2 +
          2 * B'.Cs s X * ⟪B'.Ubar X, ((W1 s + H.A2 W1 s) X).1⟫ +
          3 * B'.Cs s X ^ 2 * (((W1 s + H.A2 W1 s) X).2.1 + 3 / 5 * B'.Cs s X ^ 3)) atTop
        (𝓝 (3 * B.P.rho X * B.P.theta X + B.P.rho X * ‖B.P.vel X‖ ^ 2)) := by
      have h1 := (hm X).mul_const (‖B'.Ubar X‖ ^ 2)
      have h2 := ((hCsT X).const_mul 2).mul ((tendsto_const_nhds (x := B'.Ubar X)).inner (hU1 X))
      have h3 := (((hCsT X).pow 2).const_mul 3).mul
        ((hP X).add (((hCsT X).pow 3).const_mul (3 / 5)))
      have := (h1.add h2).add h3
      have e : 3 * B.P.rho X * B.P.theta X + B.P.rho X * ‖B.P.vel X‖ ^ 2 =
          B.P.rho X * ‖B'.Ubar X‖ ^ 2 + 2 * soundField B.P.C X * ⟪B'.Ubar X, (0 : Vel 3)⟫ +
            3 * soundField B.P.C X ^ 2 * (0 + 3 / 5 * soundField B.P.C X ^ 3) := by
        rw [inner_zero_right, show B'.Ubar X = B.P.vel X from rfl]
        unfold ImplodingProfile.rho ImplodingProfile.theta
        ring
      rw [e]; exact this
    refine (hlim.comp tendsto_slog).congr' ?_
    filter_upwards [hσ0] with t ht
    exact ((lift_moments H B' W1 Fm ht.2 X).2.2.trans (hmo _ ht.1 X).2.2).symm

/-! ### Theorem 1.1 -/

/-- **BCGJVY Theorem 1.1 from the framework** (with the energy conjunct corrected: the initial
energy density tends to a positive constant at infinity, see the module docstring).

Hypotheses, besides the setting `√3 < γ ≤ 2`, `(γ+3)/(γ+2) < r` of `landau_implosion` (the
former hypothesis `hrs : r < 3 − √3` is now the profile field `ImplodingProfile.r_lt`):
* `hc`, `ht`: Guo's coercivity and trilinear estimate at `µ` (generic Landau theory, part A);
* `Wt`, `Par`, `H`: the spatial weight `φ₁` (Lemma 4.1), the parameters (any `Parameters`; e.g.
  `mkParameters`) with `k ≥ k_L`, and the macroscopic linear stability `MacroStability` (part B);
* `hsupp`: the support property (9.4d) of `W₂(0)` (part B);
* `hν`: the parameter condition `ν ≤ ν_k` of Propositions 9.5–9.6 (BCGJVY Theorem 6.3, (9.9)):
  Lemma 6.5's coercivity at `Par.ν` in `Y^{2k+2}_{η_}`, `Y^{2k+2}_{η̄}` (`Parameters.NuAdmissible`;
  added with the framework's correction of Props. 9.5–9.6; it holds when `Par.ν` is below the two
  thresholds of `landau_hk_coercive`). The other two conditions added there, `22 ≤ 2k + 2` and
  `r < 3/2`, follow from `hk` and the profile field `r_lt`;
* `hlwp`: BCGJVY Theorem 10.1, local well-posedness of (10.1) (`LandauLocalWellPosed`, assumed
  like `hc`, `ht`).
(The former hypothesis `hK : MacroKAdditive H` is gone: `MacroStability.K` is now linear.)

Proof: Theorem 9.2 (`nonlinear_stability`, framework) with the `Y`-estimates
`landauYEstimates` (Lemma 6.5, Theorem 8.1), applied to the initial data of §9.3
(`initialSmall_construction`); then `landauSolution_of_constructed`, `constructed_pos` and Steps
1–3 (`initial_data_properties`, `regularity_properties`, `hydrodynamic_limit`,
`implosion_fields`). -/
theorem landau_implosion_of_framework {γ : ℝ} (hγ : √3 < γ) (hγ2 : γ ≤ 2) (P : ImplodingProfile)
    (hr : (γ + 3) / (γ + 2) < P.r)
    (hc : LandauCoercive γ) (ht : LandauTrilinear γ) (Wt : SpatialWeight)
    (Par : Parameters (stdBackground P) (landau γ (nonneg_of_sqrt3_lt hγ) hc ht))
    (H : MacroStability (stdBackground P) (landau γ (nonneg_of_sqrt3_lt hγ) hc ht) Wt Par)
    (hsupp : MacroInitialSupport H) (hν : Par.NuAdmissible Wt hc.const)
    (hlwp : LandauLocalWellPosed H) (hk : kL ≤ Par.k) :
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
  have hadm : Admissible γ (stdBackground P).r := ⟨hγ, hγ2, hr, P.r_lt⟩
  have hQ : TransportAdmissible (landau γ (nonneg_of_sqrt3_lt hγ) hc ht) (stdBackground P).r :=
    landau_transportAdmissible hadm
  have hwin := parameters_etaLow_window Par
  have hk22 : 22 ≤ 2 * Par.k + 2 := by have := kL_eq; omega
  -- Theorem 9.2, with the solvability of (9.39) from `fixedPoint_solvable`
  obtain ⟨δ₁, hδ₁, hsolve⟩ := fixedPoint_solvable H hadm hν hk22 hlwp
  obtain ⟨δ₀, C, hδ₀, -, hNS⟩ := nonlinear_stability hQ
    (landauYEstimates (nonneg_of_sqrt3_lt hγ) hc ht (stdBackground P) Wt hadm Par.etaLow
      hwin.1 hwin.2) H rfl hν hk22 (by rw [landau_gain]; linarith) δ₁ hδ₁ hsolve
  obtain ⟨δi, hδi, hsmall⟩ := initialSmall_construction H
  obtain ⟨δp, hδp, hpos⟩ := constructed_pos H hadm hsupp hk C
  obtain ⟨δq, hδq, hinit⟩ := initial_data_properties H hadm hsupp hk C
  have hmpos : 0 < min (min δ₀ δi) (min (min δp δq) 1) := by positivity
  refine ⟨min (min δ₀ δi) (min (min δp δq) 1) / 2, by positivity, fun ε₀ hε₀ hε₀s => ?_⟩
  have hm1 : min (min δ₀ δi) (min (min δp δq) 1) ≤ min δ₀ δi := min_le_left _ _
  have hm2 : min (min δ₀ δi) (min (min δp δq) 1) ≤ min (min δp δq) 1 := min_le_right _ _
  have hlt : ε₀ < min (min δ₀ δi) (min (min δp δq) 1) := by linarith
  have h₀ : ε₀ < δ₀ := lt_of_lt_of_le hlt (hm1.trans (min_le_left _ _))
  have hi : ε₀ < δi := lt_of_lt_of_le hlt (hm1.trans (min_le_right _ _))
  have hp : ε₀ < δp :=
    lt_of_lt_of_le hlt (hm2.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hq : ε₀ < δq :=
    lt_of_lt_of_le hlt (hm2.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have h1 : ε₀ < 1 := lt_of_lt_of_le hlt (hm2.trans (min_le_right _ _))
  have hR : 1 ≤ ε₀ ^ (-ellR γ (stdBackground P).r) := one_le_R0 hadm.ellR_pos.le hε₀ h1.le
  have hl : 3 * (((stdBackground P).atScale (landau γ (nonneg_of_sqrt3_lt hγ) hc ht) ε₀ hR).r - 1)
      < lInit (stdBackground P).r := lInit_gt _
  obtain ⟨W1, Fm, hsys, hW10, hFm0, hbd⟩ := hNS ε₀ hε₀ h₀ hR 0
    (ε₀ ^ (2 / 3 : ℝ) • FmPos ((stdBackground P).atScale (landau γ (nonneg_of_sqrt3_lt hγ) hc ht)
      ε₀ hR) (lInit (stdBackground P).r)) (hsmall ε₀ hε₀ hi hR) (Implosion.isMacroRegular_zero_df _)
    isRadialMacro_zero (IsPhaseRegular.const_smul (FmPos_regular _ hl) _)
    (by rw [projMicro_smul, FmPos_micro]) (isRotInvariant_smul (FmPos_rot _ _) _)
  have hcon : IsConstructed H ε₀ hR C W1 Fm := ⟨hε₀, h1.le, hsys, hW10, hFm0, hbd⟩
  have hposF := hpos ε₀ hp hR W1 Fm hcon
  have hL := landauSolution_of_constructed H hcon hposF
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hinit ε₀ hq hR W1 Fm hcon
  obtain ⟨r1, r2, r3, r4⟩ := regularity_properties H hadm hk ε₀ hR C W1 Fm hcon
  have hy := hydrodynamic_limit H hadm hk ε₀ hR C W1 Fm hcon
  obtain ⟨c1, c2, c3⟩ := implosion_fields H hadm hk ε₀ hR C W1 Fm hcon
  exact ⟨_, solf H _ W1 Fm, i1, i2, i3, i4, i5, i6, i7, hL, fun x v => rfl, r1, r2, r3, r4, hy,
    c1, c2, c3⟩

end Construction

end KineticTheory.Landau.Implosion
