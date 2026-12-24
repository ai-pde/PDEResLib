import PDEResLib.KineticTheory.Implosion.Bootstrap.Prop95.Prop95Aux

/-!
# Proposition 9.5: preliminaries (BCGJVY §9.5)

Part of `KineticTheory/Implosion/Bootstrap.lean` (split from `Prop95.lean` 2026-11-17). The sibling
at scale `δ` (`atScale`), `R₀ ≥ R₀₁` for small `δ`, the `W₂` bound (9.47a), the triangle
inequality of `X^{2m}_η` (`XnNorm_add_le_bs`), sums of macro families with locally uniform bounds
(`IsMacroFamilyLoc.add_bs`), the Grönwall arguments (9.58b), (9.61)–(9.65)
(`add_rpow_mul_exp_mul_sq_le_bs`),
(9.69) (`dissip_integrate_bs`), the continuity of the energies (`boot_continuous_bs`, with the
right-continuity at `s = 0` of `‖g(s)‖²_{Y^k_η}` along regular families,
`continuousWithinAt_YkNormSq_zero_bs`), and the bootstrap assumptions `BootAt`. All proved.
-/

open MeasureTheory Real Set Finset Metric Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos continuous_bracket one_le_bracket)

/-- The sibling at scale `δ`: `R₀ = δ^{−ℓ_r}` (2.43a) (for `0 < δ ≤ 1` and `ℓ_r > 0`,
`R₀ ≥ 1`). -/
def Background.atScale (B : Background) (Q : CollisionOperator) (δ : ℝ)
    (h : 1 ≤ δ ^ (-ellR Q.γ B.r)) : Background :=
  B.withR0 (δ ^ (-ellR Q.γ B.r)) h

/-- If `1 ≤ δ ^ (-ellR Q.γ B.r)`, then `(B.atScale Q δ h).R0` equals `δ ^ (-ellR Q.γ B.r)`. -/
@[simp] theorem Background.atScale_R0 (B : Background) (Q : CollisionOperator) (δ : ℝ)
    (h : 1 ≤ δ ^ (-ellR Q.γ B.r)) : (B.atScale Q δ h).R0 = δ ^ (-ellR Q.γ B.r) := rfl

variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}

/-- **Small `δ` gives `R₀ ≥ R₀₁`** (the restriction of `MacroStability.coercive_Z`,
`MacroStability.critical` to `R₀ ≥ R₀₁`): at the scale `R₀ = δ^{−ℓ_r}` of Theorem 9.2,
`H.R01 ≤ δ^{−ℓ_r}` as soon as `δ < R₀₁^{−1/ℓ_r}`. Propositions 9.5–9.6 and Theorem 9.2 choose their
`δ₀` below this threshold. -/
theorem MacroStability.exists_delta_R01 (H : MacroStability B Q Wt P) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ < δ₀ → H.R01 ≤ δ ^ (-ellR Q.γ B.r) := by
  have hr : 0 < B.r := by linarith [B.P.one_lt_r]
  have hℓ : 0 < ellR Q.γ B.r := div_pos (one_div_pos.2 hr) P.omega_pos
  have hR : 0 < H.R01 := by linarith [H.one_le_R01]
  refine ⟨H.R01 ^ (-(ellR Q.γ B.r)⁻¹), Real.rpow_pos_of_pos hR _, fun δ hδ hδ0 => ?_⟩
  calc H.R01 = (H.R01 ^ (-(ellR Q.γ B.r)⁻¹)) ^ (-ellR Q.γ B.r) := by
        rw [← Real.rpow_mul hR.le, show -(ellR Q.γ B.r)⁻¹ * -ellR Q.γ B.r = 1 by
          field_simp, Real.rpow_one]
    _ ≤ δ ^ (-ellR Q.γ B.r) := Real.rpow_le_rpow_of_nonpos hδ hδ0.le (by linarith)


/-- **The `W₂` bound of (9.44a)** (BCGJVY (9.47a), from Lemma 9.8 = `A2_bound`): for inputs `Ŵ₁`
in the ball of `Y`, `‖A₂(Ŵ₁)(s)‖_{X^{2k+6}_{η_}} ≲ ε_s^{2/3−ℓ}`, since
`sup e^{(2/3)ωs}‖Ŵ₁‖_{X^{2k}_{η_}} ≤ δ^{2/3}` and `λ_s > (2/3 − ℓ)ω`. -/
theorem fixedPoint_A2_bound_bs (H : MacroStability B Q Wt P) :
    ∃ C : ℝ, ∀ δ, 0 < δ → δ ≤ 1 → ∀ (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)),
      let B' := B.atScale Q δ hR
      ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1hat s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      ∀ s, 0 ≤ s →
        H.X (2 * P.k + 6) P.etaLow (H.A2 W1hat s) ≤ C * (B'.eps Q δ s) ^ (2 / 3 - ell) := by
  obtain ⟨C, hC⟩ := H.A2_bound
  refine ⟨max C 0, ?_⟩
  intro δ hδ hδ1 hR B' W1hat hW hball s hs
  set w := omega Q.γ B.r
  have heps : ∀ τ, B'.eps Q δ τ = δ * Real.exp (-(w * τ)) := fun τ => rfl
  have hM : ∀ τ, 0 ≤ τ → Real.exp (2 / 3 * w * τ) *
      XnNorm Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (W1hat τ) ≤ δ ^ (2 / 3 : ℝ) := by
    intro τ hτ
    have hb := (hball τ hτ).le
    rw [heps, Real.mul_rpow hδ.le (Real.exp_pos _).le, ← Real.exp_mul] at hb
    have hX : H.X (2 * P.k) P.etaLow (W1hat τ) =
        XnNorm Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (W1hat τ) := rfl
    rw [hX] at hb
    calc Real.exp (2 / 3 * w * τ) *
          XnNorm Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (W1hat τ)
        ≤ Real.exp (2 / 3 * w * τ) * (δ ^ (2 / 3 : ℝ) * Real.exp (-(w * τ) * (2 / 3))) :=
          mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = δ ^ (2 / 3 : ℝ) := by
          rw [mul_left_comm, ← Real.exp_add]
          have : 2 / 3 * w * τ + -(w * τ) * (2 / 3) = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
  have h := hC W1hat hW (δ ^ (2 / 3 : ℝ)) hM s hs
  have hX6 : H.X (2 * P.k + 6) P.etaLow (H.A2 W1hat s) =
      XnNorm Wt (2 * P.k + 6) P.etaLow (H.ϖ (2 * P.k + 6) P.etaLow) (H.A2 W1hat s) := rfl
  rw [hX6]
  have hexp : Real.exp (-(P.lamS * s)) ≤ Real.exp (-(w * s) * (2 / 3 - ell)) :=
    Real.exp_le_exp.2 (by nlinarith [P.lamS_gt])
  have hδp : δ ^ (2 / 3 : ℝ) ≤ δ ^ (2 / 3 - ell) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num [ell])
  have hy : Real.exp (-(P.lamS * s)) * δ ^ (2 / 3 : ℝ) ≤ (B'.eps Q δ s) ^ (2 / 3 - ell) := by
    rw [heps, Real.mul_rpow hδ.le (Real.exp_pos _).le, ← Real.exp_mul, mul_comm]
    exact mul_le_mul hδp hexp (Real.exp_pos _).le (Real.rpow_nonneg hδ.le _)
  calc XnNorm Wt (2 * P.k + 6) P.etaLow (H.ϖ (2 * P.k + 6) P.etaLow) (H.A2 W1hat s)
      ≤ C * Real.exp (-(P.lamS * s)) * δ ^ (2 / 3 : ℝ) := h
    _ ≤ max C 0 * (Real.exp (-(P.lamS * s)) * δ ^ (2 / 3 : ℝ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * (B'.eps Q δ s) ^ (2 / 3 - ell) :=
        mul_le_mul_of_nonneg_left hy (le_max_right _ _)


/-! ### Generic lemmas: the triangle inequality of `X^{2m}_η`, sums of macro families -/

/-- The top-order pairing of `X^{2m}_η` is a quadratic form on smooth fields. -/
theorem topPair_even_add_bs (m : ℕ) {a b : MacroField} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (X : Vel 3) :
    topPair (2 * m) (a + b) (a + b) X =
      topPair (2 * m) a a X + 2 * topPair (2 * m) a b X + topPair (2 * m) b b X := by
  have hU : ∀ {W : MacroField}, ContDiff ℝ ∞ W → ContDiff ℝ ∞ (fun Y => (W Y).1) := fun h =>
    (ContinuousLinearMap.fst ℝ (Vel 3) (ℝ × ℝ)).contDiff.comp h
  have hP : ∀ {W : MacroField}, ContDiff ℝ ∞ W → ContDiff ℝ ∞ (fun Y => (W Y).2.1) := fun h =>
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (Vel 3) (ℝ × ℝ))).contDiff.comp h
  have hB : ∀ {W : MacroField}, ContDiff ℝ ∞ W → ContDiff ℝ ∞ (fun Y => (W Y).2.2) := fun h =>
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (Vel 3) (ℝ × ℝ))).contDiff.comp h
  have eU : (fun Y => ((a + b) Y).1) = (fun Y => (a Y).1) + fun Y => (b Y).1 := rfl
  have eP : (fun Y => ((a + b) Y).2.1) = (fun Y => (a Y).2.1) + fun Y => (b Y).2.1 := rfl
  have eB : (fun Y => ((a + b) Y).2.2) = (fun Y => (a Y).2.2) + fun Y => (b Y).2.2 := rfl
  simp only [topPair, show Even (2 * m) from even_two_mul m, if_true, macroPair]
  rw [eU, eP, eB, lapIter_add_aux_bs (hU ha) (hU hb), lapIter_add_aux_bs (hP ha) (hP hb),
    lapIter_add_aux_bs (hB ha) (hB hb)]
  simp only [Pi.add_apply, inner_add_left, inner_add_right]
  rw [real_inner_comm (lapIter (2 * m / 2) (fun Y => (b Y).1) X)]
  ring

/-- The zero-order pairing `macroPair id id` is a quadratic form. -/
theorem macroPair_id_add_bs (a b : MacroField) (X : Vel 3) :
    macroPair id id (a + b) (a + b) X =
      macroPair id id a a X + 2 * macroPair id id a b X + macroPair id id b b X := by
  simp only [macroPair, id, Pi.add_apply, Prod.fst_add, Prod.snd_add, inner_add_left,
    inner_add_right]
  rw [real_inner_comm (b X).1]
  ring

/-- **The triangle inequality of `X^{2m}_η`** (`ϖ ≥ 0`) on macro-regular fields. -/
theorem XnNorm_add_le_bs (Wt : SpatialWeight) (m : ℕ) (η : ℝ) {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    {a b : MacroField} (ha : IsMacroRegular η a) (hb : IsMacroRegular η b) :
    XnNorm Wt (2 * m) η ϖ (a + b) ≤ XnNorm Wt (2 * m) η ϖ a + XnNorm Wt (2 * m) η ϖ b := by
  have hab := Background.isMacroRegular_add_bs ha hb
  obtain ⟨ha0, hai⟩ := Background.FMAux.integrand_facts Wt m η ϖ hϖ ha
  obtain ⟨hb0, hbi⟩ := Background.FMAux.integrand_facts Wt m η ϖ hϖ hb
  obtain ⟨-, habi⟩ := Background.FMAux.integrand_facts Wt m η ϖ hϖ hab
  set xI := Background.CrossAux.xI Wt (2 * m) η ϖ
  have hexp : ∀ X, xI (a + b) (a + b) X = xI a a X + 2 * xI a b X + xI b b X := by
    intro X
    simp only [xI, Background.CrossAux.xI, topPair_even_add_bs m ha.1 hb.1,
      macroPair_id_add_bs]
    ring
  have hai' : Integrable (xI a a) := hai
  have hbi' : Integrable (xI b b) := hbi
  have habi' : Integrable (xI (a + b) (a + b)) := habi
  have hxab : Integrable (xI a b) := by
    have h := ((habi'.sub hai').sub hbi').div_const 2
    refine h.congr (Filter.Eventually.of_forall fun X => ?_)
    simp only [Pi.sub_apply, hexp]
    ring
  have hCS := Background.CrossAux.abs_XnInner_le Wt (even_two_mul m) η hϖ hai' hbi'
  have hsum : XnInner Wt (2 * m) η ϖ (a + b) (a + b) =
      XnInner Wt (2 * m) η ϖ a a + 2 * XnInner Wt (2 * m) η ϖ a b +
        XnInner Wt (2 * m) η ϖ b b := by
    have e1 : XnInner Wt (2 * m) η ϖ (a + b) (a + b) = ∫ X, xI (a + b) (a + b) X := rfl
    have e2 : XnInner Wt (2 * m) η ϖ a a = ∫ X, xI a a X := rfl
    have e3 : XnInner Wt (2 * m) η ϖ a b = ∫ X, xI a b X := rfl
    have e4 : XnInner Wt (2 * m) η ϖ b b = ∫ X, xI b b X := rfl
    have h1 : Integrable (fun X => xI a a X + 2 * xI a b X) := hai'.add (hxab.const_mul 2)
    rw [e1, e2, e3, e4]
    calc ∫ X, xI (a + b) (a + b) X = ∫ X, ((xI a a X + 2 * xI a b X) + xI b b X) :=
          integral_congr_ae (Filter.Eventually.of_forall fun X => hexp X)
      _ = (∫ X, (xI a a X + 2 * xI a b X)) + ∫ X, xI b b X := integral_add h1 hbi'
      _ = _ := by rw [integral_add hai' (hxab.const_mul 2), integral_const_mul]
  have hA : 0 ≤ XnInner Wt (2 * m) η ϖ a a := integral_nonneg ha0
  have hB : 0 ≤ XnInner Wt (2 * m) η ϖ b b := integral_nonneg hb0
  have hXa : XnNorm Wt (2 * m) η ϖ a ^ 2 = XnInner Wt (2 * m) η ϖ a a := Real.sq_sqrt hA
  have hXb : XnNorm Wt (2 * m) η ϖ b ^ 2 = XnInner Wt (2 * m) η ϖ b b := Real.sq_sqrt hB
  have hna : 0 ≤ XnNorm Wt (2 * m) η ϖ a := Real.sqrt_nonneg _
  have hnb : 0 ≤ XnNorm Wt (2 * m) η ϖ b := Real.sqrt_nonneg _
  refine Real.sqrt_le_iff.2 ⟨add_nonneg hna hnb, ?_⟩
  rw [hsum]
  have := (abs_le.1 hCS).2
  nlinarith

/-- Slices and time derivatives of a macro family with locally uniform bounds are smooth, and
`∂_s W(s)` is the derivative of `τ ↦ W(τ, X)`. -/
theorem IsMacroFamilyLoc.slice_bs {η : ℝ} {W : ℝ → MacroField} (h : IsMacroFamilyLoc η W)
    (τ : ℝ) : ContDiff ℝ ∞ (W τ) ∧ ContDiff ℝ ∞ (dtW W τ) ∧
      ∀ Y, HasDerivAt (fun σ => W σ Y) (dtW W τ Y) τ := by
  set G : ℝ × Vel 3 → Vel 3 × ℝ × ℝ := fun p => W p.1 p.2
  have hG : ContDiff ℝ ∞ G := h.1
  have hin : ContDiff ℝ ∞ (fun Y : Vel 3 => (τ, Y)) := contDiff_const.prodMk contDiff_id
  have hdt : dtW W τ = fun Y => TimeCalc.dd TimeCalc.tdir G (τ, Y) :=
    funext fun Y => (TimeCalc.hasDerivAt_slice hG τ Y).deriv
  refine ⟨hG.comp hin, ?_, fun Y => ?_⟩
  · rw [hdt]; exact (TimeCalc.contDiff_dd hG _).comp hin
  · rw [hdt]; exact TimeCalc.hasDerivAt_slice hG τ Y

/-- **Sums of macro families with locally uniform bounds** (for `W₁ + W₂` in `E_{k+1,η̄}`). -/
theorem IsMacroFamilyLoc.add_bs {η : ℝ} {W W' : ℝ → MacroField} (h : IsMacroFamilyLoc η W)
    (h' : IsMacroFamilyLoc η W') : IsMacroFamilyLoc η (fun τ => W τ + W' τ) := by
  refine ⟨h.1.add h'.1, fun T n => ?_⟩
  have hdt : ∀ τ, dtW (fun τ => W τ + W' τ) τ = dtW W τ + dtW W' τ := fun τ => funext fun Y =>
    (((h.slice_bs τ).2.2 Y).add ((h'.slice_bs τ).2.2 Y)).deriv
  set J : Vel 3 → ℝ := fun X => bracket X ^ (η + 2 * (n : ℝ))
  have hJ : ∀ X, 0 ≤ J X := fun X => Real.rpow_nonneg (bracket_pos X).le _
  have cj : Continuous J := continuous_bracket.rpow_const fun X => Or.inl (bracket_pos X).ne'
  set g : (ℝ → MacroField) → ℝ → Vel 3 → ℝ := fun V τ X => J X *
    (‖iteratedFDeriv ℝ n (V τ) X‖ ^ 2 + ‖iteratedFDeriv ℝ n (dtW V τ) X‖ ^ 2)
  have hgc : ∀ {V : ℝ → MacroField}, IsMacroFamilyLoc η V → ∀ τ, Continuous (g V τ) :=
    fun hV τ => cj.mul ((((hV.slice_bs τ).1.continuous_iteratedFDeriv
      (mod_cast le_top)).norm.pow 2).add
      (((hV.slice_bs τ).2.1.continuous_iteratedFDeriv (mod_cast le_top)).norm.pow 2))
  have hm := measurable_biSup_ofReal (hgc h) (Icc (-T) T)
  have hpt : ∀ τ X, ENNReal.ofReal (g (fun τ => W τ + W' τ) τ X) ≤
      2 * ENNReal.ofReal (g W τ X) + 2 * ENNReal.ofReal (g W' τ X) := by
    intro τ X
    have hs := h.slice_bs τ
    have hs' := h'.slice_bs τ
    have e1 : iteratedFDeriv ℝ n (W τ + W' τ) X =
        iteratedFDeriv ℝ n (W τ) X + iteratedFDeriv ℝ n (W' τ) X :=
      iteratedFDeriv_add_apply (hs.1.contDiffAt.of_le (mod_cast le_top))
        (hs'.1.contDiffAt.of_le (mod_cast le_top))
    have e2 : iteratedFDeriv ℝ n (dtW (fun τ => W τ + W' τ) τ) X =
        iteratedFDeriv ℝ n (dtW W τ) X + iteratedFDeriv ℝ n (dtW W' τ) X := by
      rw [hdt]
      exact iteratedFDeriv_add_apply (hs.2.1.contDiffAt.of_le (mod_cast le_top))
        (hs'.2.1.contDiffAt.of_le (mod_cast le_top))
    have hsq : ∀ (A B : ContinuousMultilinearMap ℝ (fun _ : Fin n => Vel 3) (Vel 3 × ℝ × ℝ)),
        ‖A + B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := fun A B => by
      have h1 := norm_add_le A B
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖A‖ - ‖B‖)]
    have hle : g (fun τ => W τ + W' τ) τ X ≤ 2 * g W τ X + 2 * g W' τ X := by
      simp only [g, e1, e2]
      have := mul_le_mul_of_nonneg_left (add_le_add (hsq (iteratedFDeriv ℝ n (W τ) X)
        (iteratedFDeriv ℝ n (W' τ) X)) (hsq (iteratedFDeriv ℝ n (dtW W τ) X)
          (iteratedFDeriv ℝ n (dtW W' τ) X))) (hJ X)
      nlinarith
    have hg0 : ∀ {V : ℝ → MacroField}, 0 ≤ g V τ X := fun {V} => mul_nonneg (hJ X) (by positivity)
    refine (ENNReal.ofReal_le_ofReal hle).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by linarith [hg0 (V := W)]) (by linarith [hg0 (V := W')]),
      ENNReal.ofReal_mul (p := (2 : ℝ)) (by norm_num),
      ENNReal.ofReal_mul (p := (2 : ℝ)) (by norm_num), ENNReal.ofReal_ofNat]
  calc ∫⁻ X, ⨆ s ∈ Icc (-T) T, ENNReal.ofReal (g (fun τ => W τ + W' τ) s X)
      ≤ ∫⁻ X, (2 * ⨆ s ∈ Icc (-T) T, ENNReal.ofReal (g W s X)) +
          2 * ⨆ s ∈ Icc (-T) T, ENNReal.ofReal (g W' s X) := by
        refine lintegral_mono fun X => iSup₂_le fun s hs => (hpt s X).trans ?_
        exact add_le_add (mul_le_mul_right (le_iSup₂ (f := fun s (_ : s ∈ Icc (-T) T) =>
          ENNReal.ofReal (g W s X)) s hs) 2) (mul_le_mul_right (le_iSup₂ (f := fun s
            (_ : s ∈ Icc (-T) T) => ENNReal.ofReal (g W' s X)) s hs) 2)
    _ = 2 * (∫⁻ X, ⨆ s ∈ Icc (-T) T, ENNReal.ofReal (g W s X)) +
          2 * ∫⁻ X, ⨆ s ∈ Icc (-T) T, ENNReal.ofReal (g W' s X) := by
        rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) (h.2 T n),
          ENNReal.mul_lt_top (by simp) (h'.2 T n)⟩

/-- The weighted pairing `Σ_g w_g |T g|²` is nonnegative. -/
theorem macroPair_self_nonneg_bs (TU : (Vel 3 → Vel 3) → Vel 3 → Vel 3)
    (TS : (Vel 3 → ℝ) → Vel 3 → ℝ) (W : MacroField) (X : Vel 3) :
    0 ≤ macroPair TU TS W W X := by
  unfold macroPair
  have := real_inner_self_nonneg (x := TU (fun Y => (W Y).1) X)
  have h1 := mul_self_nonneg (TS (fun Y => (W Y).2.1) X)
  have h2 := mul_self_nonneg (TS (fun Y => (W Y).2.2) X)
  linarith

/-- `⟨W, W⟩_{Xⁿ_η} ≥ 0` when `ϖ ≥ 0`. -/
theorem XnInner_self_nonneg_bs (Wt : SpatialWeight) (n : ℕ) (η : ℝ) {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    (W : MacroField) : 0 ≤ XnInner Wt n η ϖ W W := by
  refine integral_nonneg fun X => ?_
  have hj : 0 ≤ bracket X ^ η := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hφ : 0 ≤ Wt.φ X ^ (2 * n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have ht : 0 ≤ topPair n W W X := by
    unfold topPair
    split_ifs
    · exact macroPair_self_nonneg_bs _ _ _ _
    · exact Finset.sum_nonneg fun i _ => macroPair_self_nonneg_bs _ _ _ _
  have hm := macroPair_self_nonneg_bs id id W X
  exact mul_nonneg hj (add_nonneg (mul_nonneg hφ ht) (mul_nonneg hϖ hm))

/-! ### Scalar lemmas: Grönwall for the mixed energy, integrated dissipation -/

/-- **Integrated dissipation** (BCGJVY (9.69)): `E' ≤ −c D + b e^{−ρs}` on `(0, t)` with `D ≥ 0`,
`E ≥ 0` gives `E(s) ≤ E(0) + b/ρ` and `c ∫₀^s D ≤ E(0) + b/ρ` (the integral is the Bochner
integral; if `D` is not integrable it is `0`). -/
theorem dissip_integrate_bs {E E' D : ℝ → ℝ} {b c ρ t : ℝ} (hρ : 0 < ρ) (hb : 0 ≤ b)
    (hc : 0 < c) (hcont : ContinuousOn E (Icc 0 t)) (hder : ∀ s ∈ Ioo 0 t, HasDerivAt E (E' s) s)
    (hineq : ∀ s ∈ Ioo 0 t, E' s ≤ -c * D s + b * exp (-(ρ * s)))
    (hD : ∀ s ∈ Ioo 0 t, 0 ≤ D s) (hE : ∀ s ∈ Icc 0 t, 0 ≤ E s) :
    ∀ s ∈ Icc 0 t, E s ≤ E 0 + b / ρ ∧ c * ∫ τ in (0 : ℝ)..s, D τ ≤ E 0 + b / ρ := by
  intro s hs
  have hE1 : ∀ s ∈ Icc 0 t, E s ≤ E 0 + b / ρ := integrate_exp_bs hρ hb hcont hder
    fun τ hτ => (hineq τ hτ).trans (by nlinarith [hD τ hτ])
  refine ⟨hE1 s hs, ?_⟩
  by_cases hint : IntegrableOn D (Icc 0 s)
  · set g : ℝ → ℝ := fun τ => -E τ - b / ρ * exp (-(ρ * τ)) with hg
    have hgd : ∀ τ ∈ Ioo 0 s, HasDerivAt g (-E' τ + b * exp (-(ρ * τ))) τ := by
      intro τ hτ
      have h1 : HasDerivAt (fun τ => exp (-(ρ * τ))) (exp (-(ρ * τ)) * (-ρ)) τ := by
        simpa using ((hasDerivAt_id' τ).const_mul ρ).neg.exp
      refine ((hder τ ⟨hτ.1, hτ.2.trans_le hs.2⟩).neg.sub (h1.const_mul (b / ρ))).congr_deriv ?_
      field_simp
      ring
    have hgc : ContinuousOn g (Icc 0 s) := by
      refine ((hcont.mono (Icc_subset_Icc le_rfl hs.2)).neg).sub ?_
      exact (continuous_const.mul (continuous_exp.comp
        (continuous_const.mul continuous_id).neg)).continuousOn
    have hcD : IntegrableOn (fun τ => c * D τ) (Icc 0 s) := hint.const_mul c
    have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hs.1 hgc
      (fun τ hτ => (hgd τ hτ).hasDerivWithinAt) hcD fun τ hτ => by
        have := hineq τ ⟨hτ.1, hτ.2.trans_le hs.2⟩
        linarith
    rw [intervalIntegral.integral_const_mul] at h
    simp only [hg, mul_zero, neg_zero, exp_zero, mul_one] at h
    have h2 : 0 ≤ b / ρ * exp (-(ρ * s)) := by positivity
    linarith [hE s hs]
  · have h0 : ∫ τ in (0 : ℝ)..s, D τ = 0 := by
      rw [intervalIntegral.integral_of_le hs.1]
      refine integral_undef fun h => hint ?_
      exact (integrableOn_Icc_iff_integrableOn_Ioc).2 h
    rw [h0, mul_zero]
    have := hE 0 ⟨le_rfl, hs.1.trans hs.2⟩
    have : 0 ≤ b / ρ := div_nonneg hb hρ.le
    linarith

/-- **The mixed energy** of BCGJVY (9.61b)–(9.63) (abstract form): from
`E_L' ≤ −2λE_L − c ε⁻¹L² + C₁ε` ((9.58a)) and `(x²)' ≤ −2λx² + C₂(ε² + L)x` ((9.61a)), with
`x² ≤ ε^{4/3}` (the bootstrap assumption (9.45b)), `ε_s = δe^{−ws}`, `λ > w` and `δ` small, the
mixed energy `E_L + ε^{−a}x²` (`ε^{−a} = δ^{−a}e^{aws}`, `0 < a ≤ 1/2`) decays like `ε_s`.
This is a Grönwall argument. -/
theorem add_rpow_mul_exp_mul_sq_le_bs {EL EL' x X0' L : ℝ → ℝ} {δ w lam c C₁ C₂ a t : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hw : 0 < w) (ha0 : 0 < a) (ha1 : a ≤ 1 / 2) (hlam : w < lam)
    (hc : 0 < c) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hsmall : C₂ ^ 2 / (4 * c) * δ ^ (1 - a) ≤ (2 * lam - a * w - w) / 2)
    (hcEL : ContinuousOn EL (Icc 0 t)) (hcx : ContinuousOn x (Icc 0 t))
    (hdEL : ∀ s ∈ Ioo 0 t, HasDerivAt EL (EL' s) s)
    (hdX : ∀ s ∈ Ioo 0 t, HasDerivAt (fun τ => x τ ^ 2) (X0' s) s)
    (hiEL : ∀ s ∈ Ioo 0 t, EL' s ≤ -(2 * lam) * EL s - c * (δ * exp (-(w * s)))⁻¹ * L s ^ 2 +
      C₁ * (δ * exp (-(w * s))))
    (hiX : ∀ s ∈ Ioo 0 t,
      X0' s ≤ -(2 * lam) * x s ^ 2 + C₂ * ((δ * exp (-(w * s))) ^ 2 + L s) * x s)
    (hEL0 : ∀ s ∈ Ioo 0 t, 0 ≤ EL s) (hx0 : ∀ s ∈ Ioo 0 t, 0 ≤ x s)
    (hxb : ∀ s ∈ Ioo 0 t, x s ^ 2 ≤ (δ * exp (-(w * s))) ^ (4 / 3 : ℝ)) :
    ∀ s ∈ Icc 0 t, EL s + δ ^ (-a) * exp (a * w * s) * x s ^ 2 ≤
      exp (-((w + (2 * lam - a * w - w) / 2) * s)) * (EL 0 + δ ^ (-a) * x 0 ^ 2) +
        (C₁ + C₂) * δ / (w + (2 * lam - a * w - w) / 2 - w) * exp (-(w * s)) := by
  set μ := (2 * lam - a * w - w) / 2 with hμ
  have hμ0 : 0 < μ := by rw [hμ]; nlinarith
  set E : ℝ → ℝ := fun τ => EL τ + δ ^ (-a) * exp (a * w * τ) * x τ ^ 2 with hE
  set E' : ℝ → ℝ := fun τ => EL' τ +
    (δ ^ (-a) * (exp (a * w * τ) * (a * w)) * x τ ^ 2 + δ ^ (-a) * exp (a * w * τ) * X0' τ)
  have hEd : ∀ s ∈ Ioo 0 t, HasDerivAt E (E' s) s := by
    intro s hs
    have h1 : HasDerivAt (fun τ => exp (a * w * τ)) (exp (a * w * s) * (a * w)) s := by
      simpa using ((hasDerivAt_id' s).const_mul (a * w)).exp
    exact (hdEL s hs).add (((h1.const_mul (δ ^ (-a))).mul (hdX s hs)))
  have hEc : ContinuousOn E (Icc 0 t) := by
    refine hcEL.add (ContinuousOn.mul ?_ (hcx.pow 2))
    exact (continuous_const.mul (continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn
  have key : ∀ s ∈ Ioo 0 t, E' s ≤ -(w + μ) * E s + (C₁ + C₂) * δ * exp (-(w * s)) := by
    intro s hs
    set ε := δ * exp (-(w * s)) with hεd
    have he1 : exp (-(w * s)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [hs.1])
    have hε : 0 < ε := by positivity
    have hεδ : ε ≤ δ := mul_le_of_le_one_right hδ.le he1
    have hε1 : ε ≤ 1 := hεδ.trans hδ1
    set q := δ ^ (-a) * exp (a * w * s) with hq
    have hqε : q = ε ^ (-a) := by
      rw [hεd, Real.mul_rpow hδ.le (exp_pos _).le, ← Real.exp_mul,
        show -(w * s) * -a = a * w * s by ring]
    have hq0 : 0 < q := by rw [hqε]; exact Real.rpow_pos_of_pos hε _
    have hxs := hx0 s hs
    have hLs := hiEL s hs
    set xs := x s
    set Ls := L s
    -- `x ≤ ε^{2/3}`
    have hxε : xs ≤ ε ^ (2 / 3 : ℝ) := by
      have h := Real.sqrt_le_sqrt (hxb s hs)
      rw [Real.sqrt_sq hxs, Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le] at h
      convert h using 2; norm_num
    -- `q ε² x ≤ ε`
    have hF2 : q * ε ^ 2 * xs ≤ ε := by
      have h1 : q * ε ^ 2 * xs ≤ q * ε ^ 2 * ε ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hxε (by positivity)
      have h2 : q * ε ^ 2 * ε ^ (2 / 3 : ℝ) = ε ^ (8 / 3 - a) := by
        rw [hqε, ← Real.rpow_natCast, ← Real.rpow_add hε, ← Real.rpow_add hε]
        congr 1; push_cast; ring
      have h3 : ε ^ (8 / 3 - a) ≤ ε ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
      rw [Real.rpow_one] at h3
      linarith
    -- `ε q ≤ δ^{1−a}`
    have hF4 : ε * q ≤ δ ^ (1 - a) := by
      have h1 : ε * q = ε ^ (1 - a) := by
        rw [hqε, sub_eq_add_neg, Real.rpow_add hε, Real.rpow_one]
      rw [h1]
      exact Real.rpow_le_rpow hε.le hεδ (by linarith)
    -- Young
    have hY := young_eps_half (C := C₂) (N := q * xs) (L := Ls) hc hε
    set K := C₂ ^ 2 / (4 * c)
    have hK : 0 ≤ K := by positivity
    have hY2 : K * ε * (q * xs) ^ 2 ≤ K * δ ^ (1 - a) * (q * xs ^ 2) := by
      calc K * ε * (q * xs) ^ 2 = K * (ε * q) * (q * xs ^ 2) := by ring
        _ ≤ K * δ ^ (1 - a) * (q * xs ^ 2) := by gcongr
    have hX := hiX s hs
    have hqX : q * X0' s ≤ q * (-(2 * lam) * xs ^ 2 + C₂ * (ε ^ 2 + Ls) * xs) :=
      mul_le_mul_of_nonneg_left hX hq0.le
    have hcε : c / ε * Ls ^ 2 = c * ε⁻¹ * Ls ^ 2 := by rw [div_eq_mul_inv]
    have hsm : K * δ ^ (1 - a) * (q * xs ^ 2) ≤ μ * (q * xs ^ 2) :=
      mul_le_mul_of_nonneg_right hsmall (by positivity)
    have hlamμ : w + μ ≤ 2 * lam := by rw [hμ]; nlinarith
    have hELμ : -(2 * lam) * EL s ≤ -(w + μ) * EL s := by nlinarith [hEL0 s hs]
    have hE's : E' s = EL' s + q * (a * w) * xs ^ 2 + q * X0' s := by
      simp only [E', hq]; ring
    have hEs : E s = EL s + q * xs ^ 2 := rfl
    rw [hE's, hEs]
    have hC2F : C₂ * (q * ε ^ 2 * xs) ≤ C₂ * ε := mul_le_mul_of_nonneg_left hF2 hC₂
    have hμdef : a * w - 2 * lam + μ = -(w + μ) := by rw [hμ]; ring
    linear_combination hLs + hqX + hY + hY2 + hsm + hC2F + hELμ + (C₁ + C₂) * hεd +
      (q * xs ^ 2) * hμdef
  have hg := le_exp_mul_add_div_mul_exp_of_hasDerivAt_le_bs (a := w + μ) (c := w)
      (b := (C₁ + C₂) * δ) (by linarith)
    (by positivity) hEc hEd key
  intro s hs
  have h := hg s hs
  simp only [hE, mul_zero, exp_zero, mul_one] at h
  exact h


/-! ### Monotonicity in the weight, continuity of the energies -/

/-- `IsRegularFamily` is monotone in the decay exponent (`⟨X⟩ ≥ 1`). -/
theorem IsRegularFamily.mono_bs {η η' : ℝ} (h : η ≤ η') {g : ℝ → PhaseFn}
    (hg : IsRegularFamily η' g) : IsRegularFamily η g := by
  refine ⟨hg.1, fun T α β m j => lt_of_le_of_lt (lintegral_mono fun X => ?_)
    (hg.2 T α β m j)⟩
  refine lintegral_mono fun V => iSup₂_mono fun s _ => ENNReal.ofReal_le_ofReal ?_
  have hX : 1 ≤ bracket X := one_le_bracket X
  have hV : 0 ≤ bracket V ^ m := pow_nonneg (bracket_pos V).le _
  have hw := Real.rpow_le_rpow_of_exponent_le hX (show η + 2 * (α.abs : ℝ) ≤
    η' + 2 * (α.abs : ℝ) by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw hV) (sq_nonneg _)

open PhaseCalc in
/-- **Right-continuity at `s = 0` of `‖D_{α,β} g(s)‖²_{Y_η}`** along a regular family: dominated
convergence on `[0, 1]` with the locally uniform bound of `IsRegularFamily` (`j = 0`),
`φ₁ ≲ ⟨X⟩` and `C̄_τ ≤ K` for `τ ≥ 0` (for `s > 0` the map is differentiable,
`Background.hasDerivAt_YNormSq_Dab`). -/
theorem continuousWithinAt_YNormSq_Dab_bs {η : ℝ} {g : ℝ → PhaseFn} (hg : IsRegularFamily η g)
    (B' : Background) (α β : MI) :
    ContinuousWithinAt (fun τ => (YNormSq η (B'.Dab Wt τ α β (g τ))).toReal) (Ici 0) 0 := by
  set a := α.abs
  set b := β.abs
  have hP : SmT (fun τ => pdXV α β (g τ)) := SmT.pdXVs hg.1 α β
  set w : Vel 3 × Vel 3 → ℝ := fun z => bracket z.1 ^ η with hw
  set F : ℝ → Vel 3 × Vel 3 → ℝ := fun τ z => B'.Dab Wt τ α β (g τ) z.1 z.2 with hF
  have cP : ∀ τ, Continuous fun z : Vel 3 × Vel 3 => pdXV α β (g τ) z.1 z.2 :=
    fun τ => (hP.slice τ).continuous
  have cw : Continuous w :=
    (continuous_bracket.rpow_const fun X => Or.inl (bracket_pos X).ne').comp continuous_fst
  have cφ : Continuous fun z : Vel 3 × Vel 3 => Wt.φ z.1 := Wt.contDiff.continuous.comp
    continuous_fst
  have cC : ∀ τ, Continuous fun z : Vel 3 × Vel 3 => B'.Cs τ z.1 := fun τ =>
    (B'.continuous_Cs_ml τ).comp continuous_fst
  have cF : ∀ τ, Continuous (F τ) := fun τ => ((cφ.pow a).mul ((cC τ).pow b)).mul (cP τ)
  have cτ : ∀ z, Continuous fun τ => w z * F τ z ^ 2 := by
    intro z
    have h1 : Continuous fun τ => pdXV α β (g τ) z.1 z.2 :=
      continuous_iff_continuousAt.2 fun τ => (hasDerivAt_T hP τ z.1 z.2).continuousAt
    have h2 : Continuous fun τ => B'.Cs τ z.1 :=
      continuous_iff_continuousAt.2 fun τ => (B'.hasDerivAt_Cs_time τ z.1).continuousAt
    exact continuous_const.mul ((continuous_const.mul (h2.pow b)).mul h1 |>.pow 2)
  -- the dominating function
  obtain ⟨cφ0, Cφ, C1, hcφ, -, hφb⟩ := Background.SpAux.phi_bounds Wt
  obtain ⟨c, Kc, hc, hKc, hCb⟩ := Background.SpAux.Cs_bounds B'
  have hsib : B'.Sibling B' := ⟨rfl, rfl⟩
  set H0 : ℝ → Vel 3 × Vel 3 → ℝ := fun τ z =>
    bracket z.1 ^ (η + 2 * (a : ℝ)) * pdXV α β (g τ) z.1 z.2 ^ 2 with hH0
  have cJ : Continuous fun z : Vel 3 × Vel 3 => bracket z.1 ^ (η + 2 * (a : ℝ)) :=
    (continuous_bracket.rpow_const fun X => Or.inl (bracket_pos X).ne').comp continuous_fst
  set S0 := fun z => ⨆ τ ∈ Icc (-1 : ℝ) 1, ENNReal.ofReal (H0 τ z) with hS0
  have mS0 : Measurable S0 :=
    measurable_biSup_ofReal (fun τ => cJ.mul ((cP τ).pow 2)) _
  have fin0 : ∫⁻ z, S0 z ≠ ⊤ := by
    have h := hg.2 1 α β 0 0
    simp only [pow_zero, mul_one, iteratedDeriv_zero] at h
    rw [Measure.volume_eq_prod, lintegral_prod _ mS0.aemeasurable]
    exact h.ne
  set A : Vel 3 × Vel 3 → ℝ := fun z => Cφ ^ (2 * a) * Kc ^ (2 * b) * (S0 z).toReal
  have hA : Integrable A :=
    (integrable_toReal_of_lintegral_ne_top mS0.aemeasurable fin0).const_mul _
  have hK : 0 ≤ Cφ ^ (2 * a) * Kc ^ (2 * b) :=
    mul_nonneg (Even.pow_nonneg (even_two_mul a) Cφ) (pow_nonneg hKc.le _)
  have hb : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ᵐ z ∂(volume : Measure (Vel 3 × Vel 3)),
      ‖w z * F τ z ^ 2‖ ≤ A z := by
    intro τ hτ
    filter_upwards [ae_lt_top' mS0.aemeasurable fin0] with z h0
    have hτT : τ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hτ.1], hτ.2⟩
    have e0 : H0 τ z ≤ (S0 z).toReal := le_toReal_biSup (f := fun τ => H0 τ z) h0.ne hτT
    have hJ : 0 < bracket z.1 := bracket_pos _
    obtain ⟨hφl, hφu, -⟩ := hφb z.1
    have hφ0 : 0 ≤ Wt.φ z.1 := le_trans (by positivity) hφl
    have hC0 := B'.Cs_pos τ z.1
    have hCK : B'.Cs τ z.1 ≤ Kc := (hCb B' hsib τ z.1).2 hτ.1
    have hJφ : bracket z.1 ^ η * Wt.φ z.1 ^ (2 * a) ≤
        Cφ ^ (2 * a) * bracket z.1 ^ (η + 2 * (a : ℝ)) := by
      have e : bracket z.1 ^ (η + 2 * (a : ℝ)) = bracket z.1 ^ η * bracket z.1 ^ (2 * a) := by
        rw [Real.rpow_add hJ, ← Real.rpow_natCast]; push_cast; ring_nf
      have h2 : Wt.φ z.1 ^ (2 * a) ≤ (Cφ * bracket z.1) ^ (2 * a) := pow_le_pow_left₀ hφ0 hφu _
      rw [e, mul_pow] at *
      calc bracket z.1 ^ η * Wt.φ z.1 ^ (2 * a) ≤ bracket z.1 ^ η * (Cφ ^ (2 * a) *
          bracket z.1 ^ (2 * a)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    have hCb2 : B'.Cs τ z.1 ^ (2 * b) ≤ Kc ^ (2 * b) := pow_le_pow_left₀ hC0.le hCK _
    have hJa : 0 ≤ bracket z.1 ^ (η + 2 * (a : ℝ)) := by positivity
    have hw0 : 0 ≤ w z * F τ z ^ 2 :=
      mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hw0]
    have hwF : w z * F τ z ^ 2 = (bracket z.1 ^ η * Wt.φ z.1 ^ (2 * a)) * B'.Cs τ z.1 ^ (2 * b) *
        pdXV α β (g τ) z.1 z.2 ^ 2 := by
      simp only [hw, hF, Background.Dab]; ring
    rw [hwF]
    calc _ ≤ (Cφ ^ (2 * a) * bracket z.1 ^ (η + 2 * (a : ℝ))) * Kc ^ (2 * b) *
          pdXV α β (g τ) z.1 z.2 ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hJφ hCb2 (by positivity)
            (mul_nonneg (Even.pow_nonneg (even_two_mul a) Cφ) hJa)) (sq_nonneg _)
      _ = Cφ ^ (2 * a) * Kc ^ (2 * b) * H0 τ z := by rw [hH0]; ring
      _ ≤ A z := mul_le_mul_of_nonneg_left e0 hK
  have hev : ∀ᶠ τ in 𝓝[Ici 0] (0 : ℝ), τ ∈ Icc (0 : ℝ) 1 := Icc_mem_nhdsGE one_pos
  have hcont : ContinuousWithinAt (fun τ => ∫ z, w z * F τ z ^ 2) (Ici 0) 0 :=
    continuousWithinAt_of_dominated
      (Filter.Eventually.of_forall fun τ => (cw.mul ((cF τ).pow 2)).aestronglyMeasurable)
      (hev.mono fun τ hτ => hb τ hτ) hA
      (Filter.Eventually.of_forall fun z => (cτ z).continuousWithinAt)
  have hint : ∀ τ ∈ Icc (0 : ℝ) 1, Integrable (fun z => w z * F τ z ^ 2) := fun τ hτ =>
    hA.mono' (cw.mul ((cF τ).pow 2)).aestronglyMeasurable (hb τ hτ)
  have heq : ∀ τ ∈ Icc (0 : ℝ) 1,
      (YNormSq η (B'.Dab Wt τ α β (g τ))).toReal = ∫ z, w z * F τ z ^ 2 := by
    intro τ hτ
    rw [← integral_integral_sq_eq (B'.isPhaseRegular_Dab Wt (hg.isPhaseRegular τ) hτ.1 α β)]
    have h := integral_prod _ (hint τ hτ)
    rw [← Measure.volume_eq_prod] at h
    exact h.symm
  refine hcont.congr_of_eventuallyEq (hev.mono fun τ hτ => heq τ hτ) ?_
  exact heq 0 ⟨le_rfl, zero_le_one⟩

/-- **Right-continuity at `s = 0` of `‖g(s)‖²_{Y^k_η}`** along a regular family (from
`continuousWithinAt_YNormSq_Dab_bs` and `YkNormSq_toReal_eq`). -/
theorem continuousWithinAt_YkNormSq_zero_bs {η : ℝ} {g : ℝ → PhaseFn}
    (hg : IsRegularFamily η g) (B' : Background) {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    ContinuousWithinAt (fun τ => (B'.YkNormSq Wt τ ν k η (g τ)).toReal) (Ici 0) 0 := by
  have h : ContinuousWithinAt (fun τ => ∑ p ∈ miPairs k, Background.yCoeff ν k p.1 p.2 *
      (YNormSq η (B'.Dab Wt τ p.1 p.2 (g τ))).toReal) (Ici 0) 0 := by
    refine tendsto_finsetSum _ fun p _ => ?_
    exact (continuousWithinAt_YNormSq_Dab_bs hg B' p.1 p.2).const_mul _
  refine h.congr (fun τ hτ => ?_) ?_
  · exact B'.YkNormSq_toReal_eq Wt (hg.isPhaseRegular τ) hτ hν k
  · exact B'.YkNormSq_toReal_eq Wt (hg.isPhaseRegular 0) le_rfl hν k

/-- `s ↦ ‖g(s)‖²_{Y^k_η}` is continuous on `[0, ∞)` along a regular family. -/
theorem continuousOn_YkNorm_sq_bs {η : ℝ} {g : ℝ → PhaseFn} (hg : IsRegularFamily η g)
    (B' : Background) {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    ContinuousOn (fun τ => B'.YkNorm Wt τ ν k η (g τ) ^ 2) (Ici 0) := by
  have e : (fun τ => B'.YkNorm Wt τ ν k η (g τ) ^ 2) =
      fun τ => (B'.YkNormSq Wt τ ν k η (g τ)).toReal :=
    funext fun τ => Real.sq_sqrt ENNReal.toReal_nonneg
  rw [e]
  intro τ hτ
  rcases (mem_Ici.1 hτ).eq_or_lt with h | h
  · rw [← h]; exact continuousWithinAt_YkNormSq_zero_bs hg B' hν k
  · exact (Background.hasDerivAt_YkNormSq B' Wt hg h hν k).continuousAt.continuousWithinAt

namespace MacroStability

variable (H : MacroStability B Q Wt P)

/-- `‖W‖²_{X^{2m}_η} = ⟨W, W⟩_{X^{2m}_η}` (`ϖ > 0`). -/
theorem X_sq_bs (n : ℕ) (η : ℝ) (W : MacroField) :
    H.X n η W ^ 2 = XnInner Wt n η (H.ϖ n η) W W :=
  Real.sq_sqrt (XnInner_self_nonneg_bs Wt n η (H.ϖ_pos n η).le W)

/-- `‖W‖²_{Z^{2k+2}} ≥ 0`. -/
theorem ZNormSq_nonneg_bs (W : MacroField) : 0 ≤ H.ZNormSq W :=
  add_nonneg (XnInner_self_nonneg_bs Wt _ _ (H.ϖ_pos _ _).le W)
    (mul_nonneg H.ϖZ_pos.le (XnInner_self_nonneg_bs Wt _ _ (H.ϖ_pos _ _).le W))

/-- `H.energyLow B' s W g` is nonnegative. -/
theorem energyLow_nonneg_bs (B' : Background) (s : ℝ) (W : MacroField) (g : PhaseFn) :
    0 ≤ H.energyLow B' s W g :=
  add_nonneg (mul_nonneg (by norm_num [kappa]) (H.ZNormSq_nonneg_bs W)) (sq_nonneg _)

/-- `H.energyBar B' s W g` is nonnegative. -/
theorem energyBar_nonneg_bs (B' : Background) (s : ℝ) (W : MacroField) (g : PhaseFn) :
    0 ≤ H.energyBar B' s W g :=
  add_nonneg (mul_nonneg (by norm_num [kappa]) (sq_nonneg _)) (sq_nonneg _)

/-- **The bootstrap assumptions (9.45)** at time `s` (non-strict): `E_{k+1,η_} ≤ ε_s^{1−2ℓ}`,
`‖W₁‖²_{X^{2k}_{η_}} ≤ ε_s^{4/3}`, `E_{k+1,η̄}(W₁ + W₂, F̃_m) ≤ δ^{2ℓ}`. -/
def BootAt (B' : Background) (δ : ℝ) (W1hat W1 : ℝ → MacroField) (Fm : ℝ → PhaseFn)
    (s : ℝ) : Prop :=
  H.energyLow B' s (W1 s) (Fm s) ≤ (B'.eps Q δ s) ^ (1 - 2 * ell) ∧
  H.X (2 * P.k) P.etaLow (W1 s) ^ 2 ≤ (B'.eps Q δ s) ^ (4 / 3 : ℝ) ∧
  H.energyBar B' s (W1 s + H.A2 W1hat s) (Fm s) ≤ δ ^ (2 * ell)

/-- **Continuity of the energies** along a solution of (9.39) on `[0, T)` (on `[0, ∞)`: the
classes are families on all of `ℝ`): `E_{k+1,η_}`, `‖W₁‖_{X^{2k}_{η_}}` and
`E_{k+1,η̄}(W₁ + W₂, F̃_m)`. From the energy identities of `EnergyIdentity.lean` and
`continuousOn_YkNorm_sq_bs`. -/
theorem boot_continuous_bs {B' : Background} (hB : B.Sibling B') {ε₀ T : ℝ}
    {W1hat W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} (hW : IsMacroFamily (etaBar B.r) W1hat)
    (hsys : H.IsSystemOn B' ε₀ W1hat W1 Fm T) :
    ContinuousOn (fun τ => H.energyLow B' τ (W1 τ) (Fm τ)) (Ici 0) ∧
    Continuous (fun τ => H.X (2 * P.k) P.etaLow (W1 τ)) ∧
    ContinuousOn (fun τ => H.energyBar B' τ (W1 τ + H.A2 W1hat τ) (Fm τ)) (Ici 0) := by
  have hrr : B'.r = B.r := by simp only [Background.r, hB.1]
  have hηl : P.etaLow ≤ etaBar B.r := by
    have := P.etaLow_gt; have := P.omega_pos; have := B.P.one_lt_r
    have : 0 < 4 * omega Q.γ B.r * B.r := by positivity
    linarith
  have hloc : IsMacroFamilyLoc (etaBar B.r) W1 := by rw [← hrr]; exact hsys.2.2.2.2
  have hlocl : IsMacroFamilyLoc P.etaLow W1 := hloc.mono_eta hηl
  have hFm : IsRegularFamily (etaBar B.r) Fm := by rw [← hrr]; exact hsys.2.1
  have hν := P.ν_pos
  refine ⟨?_, ?_, ?_⟩
  · refine ContinuousOn.add (Continuous.continuousOn ?_) ?_
    · exact continuous_const.mul (continuous_iff_continuousAt.2 fun τ =>
        (H.hasDerivAt_ZNormSq_bs hlocl τ).continuousAt)
    · exact continuousOn_YkNorm_sq_bs (hFm.mono_bs hηl) B' hν _
  · have e : (fun τ => H.X (2 * P.k) P.etaLow (W1 τ)) =
        fun τ => √(XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (W1 τ) (W1 τ)) := rfl
    rw [e]
    exact Real.continuous_sqrt.comp (continuous_iff_continuousAt.2 fun τ =>
      (hasDerivAt_XnInner_even Wt P.k _ hlocl τ).continuousAt)
  · have hA := (H.A2_solves W1hat hW).2.1
    have hsum := hloc.add_bs hA
    refine ContinuousOn.add (Continuous.continuousOn ?_) (continuousOn_YkNorm_sq_bs hFm B' hν _)
    refine continuous_const.mul ?_
    have e : (fun τ => H.X (2 * P.k + 2) (etaBar B.r) (W1 τ + H.A2 W1hat τ) ^ 2) =
        fun τ => XnInner Wt (2 * (P.k + 1)) (etaBar B.r) (H.ϖ (2 * P.k + 2) (etaBar B.r))
          (W1 τ + H.A2 W1hat τ) (W1 τ + H.A2 W1hat τ) := by
      funext τ; rw [H.X_sq_bs]; rfl
    change Continuous (fun τ => H.X (2 * P.k + 2) (etaBar B.r) (W1 τ + H.A2 W1hat τ) ^ 2)
    rw [e]
    exact continuous_iff_continuousAt.2 fun τ =>
      (hasDerivAt_XnInner_even Wt (P.k + 1) _ hsum τ).continuousAt

end MacroStability

end KineticTheory.Implosion
