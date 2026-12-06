import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Setup.LEsRegular
import PDEResearchLib.KineticTheory.Implosion.CrossTerms.Main

/-!
# Proposition 9.5: auxiliary results for the pointwise differential inequalities

Part of `KineticTheory/Implosion/Bootstrap.lean`, used by `Bootstrap/Prop95/Prop95.lean` for (9.61a)
(`boot_mix_deriv_bs`). BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981, §9.5.

* regularity classes: monotonicity of `IsMacroRegular` in the weight, differences, slices and
  time derivatives of macro families with locally uniform bounds, the profile forcing
  `(C̄_s³E_U, C̄_s³E_P, 0)` (`isMacroRegular_errorMacro_bs`, from (A.6)'s pointwise bounds);
* bilinearity, symmetry and Cauchy–Schwarz of `⟨·,·⟩_{X^{2m}_η}` on macro-regular fields;
* the nestedness `‖W‖_{X^{2k+1}_η} ≲ ‖W‖_{X^{2(k+j)}_η}`, `j ≥ 1` (`XnNorm_odd_le_gen_lw`; at
  `j = 3` `XnNorm_odd_le_bs`), from the weighted elliptic estimate `FMAux.weighted_elliptic`;
* `‖g‖_{Y^k_{Λ,η}} ≤ ‖g‖_{Y^{k+1}_{Λ,η}}` for `ν ≤ 1` (`YkLamNorm_le_succ_bs`);
* the regularity of `L_{E,s}` on macro-regular fields (`MacroStability.LEs_isMacroRegular_bs`,
  from `Bootstrap/Setup/LEsRegular.lean`);
* the energy identity and bound of (9.59)–(9.61a) (`MacroStability.mix_deriv_core_bs`).
-/

open MeasureTheory Real Set Finset Metric Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos contDiff_bracket_rpow one_le_bracket)

/-! ### Regularity classes -/

/-- `IsMacroRegular` is monotone in the decay exponent (`⟨X⟩ ≥ 1`). -/
theorem isMacroRegular_mono_bs {η η' : ℝ} (h : η ≤ η') {W : MacroField}
    (hW : IsMacroRegular η' W) : IsMacroRegular η W := by
  refine ⟨hW.1, fun n => lt_of_le_of_lt (lintegral_mono fun X => ?_) (hW.2 n)⟩
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact Real.rpow_le_rpow_of_exponent_le (one_le_bracket X) (by linarith)

/-- Differences of macro-regular fields are macro-regular. -/
theorem isMacroRegular_sub_bs {η : ℝ} {a b : MacroField} (ha : IsMacroRegular η a)
    (hb : IsMacroRegular η b) : IsMacroRegular η (a - b) := by
  rw [sub_eq_add_neg]
  exact Background.isMacroRegular_add_bs ha (Background.CrossAux.isMacroRegular_neg hb)

/-- Slices and time derivatives of a macro family with locally uniform bounds are
macro-regular. -/
theorem IsMacroFamilyLoc.isMacroRegular_bs {η : ℝ} {W : ℝ → MacroField}
    (h : IsMacroFamilyLoc η W) (s : ℝ) :
    IsMacroRegular η (W s) ∧ IsMacroRegular η (dtW W s) := by
  have hs : s ∈ Icc (-|s|) |s| := ⟨neg_abs_le s, le_abs_self s⟩
  have key : ∀ n : ℕ, ∀ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
      (‖iteratedFDeriv ℝ n (W s) X‖ ^ 2 + ‖iteratedFDeriv ℝ n (dtW W s) X‖ ^ 2)) ≤
      ⨆ σ ∈ Icc (-|s|) |s|, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
        (‖iteratedFDeriv ℝ n (W σ) X‖ ^ 2 + ‖iteratedFDeriv ℝ n (dtW W σ) X‖ ^ 2)) :=
    fun n X => le_iSup₂ (f := fun σ (_ : σ ∈ Icc (-|s|) |s|) =>
      ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
        (‖iteratedFDeriv ℝ n (W σ) X‖ ^ 2 + ‖iteratedFDeriv ℝ n (dtW W σ) X‖ ^ 2))) s hs
  have hJ : ∀ (n : ℕ) (X : Vel 3), 0 ≤ bracket X ^ (η + 2 * (n : ℝ)) := fun n X =>
    Real.rpow_nonneg (bracket_pos X).le _
  have hsl : ContDiff ℝ ∞ (W s) ∧ ContDiff ℝ ∞ (dtW W s) := by
    set G : ℝ × Vel 3 → Vel 3 × ℝ × ℝ := fun p => W p.1 p.2
    have hG : ContDiff ℝ ∞ G := h.1
    have hin : ContDiff ℝ ∞ (fun Y : Vel 3 => (s, Y)) := contDiff_const.prodMk contDiff_id
    have hdt : dtW W s = fun Y => TimeCalc.dd TimeCalc.tdir G (s, Y) :=
      funext fun Y => (TimeCalc.hasDerivAt_slice hG s Y).deriv
    refine ⟨hG.comp hin, ?_⟩
    rw [hdt]; exact (TimeCalc.contDiff_dd hG _).comp hin
  refine ⟨⟨hsl.1, fun n => lt_of_le_of_lt (lintegral_mono fun X => ?_) (h.2 |s| n)⟩,
    ⟨hsl.2, fun n => lt_of_le_of_lt (lintegral_mono fun X => ?_) (h.2 |s| n)⟩⟩
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (key n X)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (hJ n X)
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (key n X)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (hJ n X)

/-- **The profile forcing is macro-regular** (from the pointwise bounds of (A.6),
`SpAux.Cs3_error_deriv_le`: `|∇ⁿ(C̄_s³E)| ≲ R_s^{3−3r}⟨X⟩^{−r−n} 1_{|X| ≥ R_s}`, and
`η − 2r < −3` for `η ≤ η̄`, `r < 3/2`). -/
theorem Background.isMacroRegular_errorMacro_bs (B : Background) {B' : Background}
    (hB : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {η : ℝ} (hη : η ≤ etaBar B.r) :
    IsMacroRegular η (B'.errorMacro s) := by
  have hr1 := B.P.one_lt_r
  have hr32 := B.r_lt_three_halves
  set p := η - 2 * B.r with hp
  have hp3 : p < -3 := by unfold etaBar at hη; linarith
  obtain ⟨I, hI⟩ := Background.LapAux.tail_integral hp3
  set R := B'.Rs s with hR
  have hR1 : 1 ≤ R := Background.SpAux.one_le_Rs B' hs
  have hR0 : 0 < R := by linarith
  set U : Vel 3 → Vel 3 := fun Y => B'.Cs s Y ^ 3 • B'.errorU s Y with hU
  set Pf : Vel 3 → ℝ := fun Y => B'.Cs s Y ^ 3 * B'.errorP s Y with hPf
  have hPe : B'.errorP s = fun Y => (3 : ℝ) • B'.errorC s Y :=
    funext fun Y => by rw [(B'.errorRho_eq s Y).2, smul_eq_mul]
  have hUc : ContDiff ℝ ∞ U :=
    ((Background.SpAux.contDiff_Cs B' s).pow 3).smul (Background.SpAux.contDiff_errorU B' s)
  have hPc : ContDiff ℝ ∞ Pf := by
    have : ContDiff ℝ ∞ (B'.errorP s) := by
      rw [hPe]; exact (Background.SpAux.contDiff_errorC B' s).const_smul _
    exact ((Background.SpAux.contDiff_Cs B' s).pow 3).mul this
  -- `errorMacro = ι₁ ∘ U + ι₂ ∘ P` with the inclusions `ι₁ = inl`, `ι₂ = inr ∘ inl`
  set L1 : Vel 3 →L[ℝ] Vel 3 × ℝ × ℝ := ContinuousLinearMap.inl ℝ (Vel 3) (ℝ × ℝ) with hL1
  set L2 : ℝ →L[ℝ] Vel 3 × ℝ × ℝ :=
    (ContinuousLinearMap.inr ℝ (Vel 3) (ℝ × ℝ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) with hL2
  have he : B'.errorMacro s = (L1 ∘ U) + (L2 ∘ Pf) := by
    funext X
    simp only [Background.errorMacro, Pi.add_apply, Function.comp_apply, hL1, hL2, hU, hPf,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
  have hc1 : ContDiff ℝ ∞ (L1 ∘ U) := L1.contDiff.comp hUc
  have hc2 : ContDiff ℝ ∞ (L2 ∘ Pf) := L2.contDiff.comp hPc
  rw [he]
  refine ⟨hc1.add hc2, fun n => ?_⟩
  obtain ⟨K, hK0, hK⟩ := Background.SpAux.Cs3_error_deriv_le B n
  set Q0 : Vel 3 → ℝ := fun X => R ^ (3 - 3 * B.r) * bracket X ^ (-B.r) *
    Set.indicator {Y : Vel 3 | R ≤ ‖Y‖} 1 X with hQ0
  have hnorm : ∀ X, ‖iteratedFDeriv ℝ n ((L1 ∘ U) + (L2 ∘ Pf)) X‖ ≤
      (‖L1‖ + ‖L2‖) * (K * Q0 X * (bracket X)⁻¹ ^ n) := by
    intro X
    rw [iteratedFDeriv_add_apply (hc1.contDiffAt.of_le (mod_cast le_top))
      (hc2.contDiffAt.of_le (mod_cast le_top))]
    have h1 := L1.norm_iteratedFDeriv_comp_left (f := U) (x := X) (n := n) hUc.contDiffAt
      (by exact_mod_cast le_top)
    have h2 := L2.norm_iteratedFDeriv_comp_left (f := Pf) (x := X) (n := n) hPc.contDiffAt
      (by exact_mod_cast le_top)
    obtain ⟨hKU, hKP⟩ := hK B' hB s hs X
    refine (norm_add_le _ _).trans ?_
    calc ‖iteratedFDeriv ℝ n (L1 ∘ U) X‖ + ‖iteratedFDeriv ℝ n (L2 ∘ Pf) X‖
        ≤ ‖L1‖ * ‖iteratedFDeriv ℝ n U X‖ + ‖L2‖ * ‖iteratedFDeriv ℝ n Pf X‖ :=
          add_le_add h1 h2
      _ ≤ ‖L1‖ * (K * Q0 X * (bracket X)⁻¹ ^ n) + ‖L2‖ * (K * Q0 X * (bracket X)⁻¹ ^ n) :=
          add_le_add (mul_le_mul_of_nonneg_left hKU (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hKP (norm_nonneg _))
      _ = _ := by ring
  set A := ((‖L1‖ + ‖L2‖) * K) ^ 2 * R ^ (6 - 6 * B.r) with hA
  have hA0 : 0 ≤ A := by positivity
  have hpt : ∀ X : Vel 3, bracket X ^ (η + 2 * (n : ℝ)) *
      ‖iteratedFDeriv ℝ n ((L1 ∘ U) + (L2 ∘ Pf)) X‖ ^ 2 ≤
      A * Set.indicator {X : Vel 3 | R ≤ ‖X‖} (fun X => ‖X‖ ^ p) X := by
    intro X
    have hJ := bracket_pos X
    have hJn : 0 ≤ bracket X ^ (η + 2 * (n : ℝ)) := Real.rpow_nonneg hJ.le _
    have hn0 : 0 ≤ (‖L1‖ + ‖L2‖) * (K * Q0 X * (bracket X)⁻¹ ^ n) := by
      simp only [hQ0]
      have : 0 ≤ Set.indicator {Y : Vel 3 | R ≤ ‖Y‖} (1 : Vel 3 → ℝ) X :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) X
      positivity
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hnorm X) 2
    refine (mul_le_mul_of_nonneg_left h2 hJn).trans ?_
    by_cases hX : R ≤ ‖X‖
    · have hi1 : Set.indicator {Y : Vel 3 | R ≤ ‖Y‖} (1 : Vel 3 → ℝ) X = 1 := by
        simp [Set.indicator_of_mem (show X ∈ {Y : Vel 3 | R ≤ ‖Y‖} from hX)]
      rw [Set.indicator_of_mem (show X ∈ {X : Vel 3 | R ≤ ‖X‖} from hX)]
      have hXn : 0 < ‖X‖ := by linarith
      simp only [hQ0, hi1, mul_one]
      -- `⟨X⟩^{η+2n} (⟨X⟩^{−r} ⟨X⟩^{−n})² = ⟨X⟩^{η−2r} ≤ ‖X‖^{η−2r}`
      have e1 : bracket X ^ (η + 2 * (n : ℝ)) * ((‖L1‖ + ‖L2‖) * (K * (R ^ (3 - 3 * B.r) *
          bracket X ^ (-B.r)) * (bracket X)⁻¹ ^ n)) ^ 2 =
          A * bracket X ^ p := by
        have hR3 : (R ^ (3 - 3 * B.r)) ^ 2 = R ^ (6 - 6 * B.r) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; norm_num; ring_nf
        have hJr : (bracket X ^ (-B.r)) ^ 2 = bracket X ^ (-2 * B.r) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hJ.le]; norm_num; ring_nf
        have hJn' : ((bracket X)⁻¹ ^ n) ^ 2 = bracket X ^ (-2 * (n : ℝ)) := by
          rw [← pow_mul, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hJ.le]
          push_cast; ring_nf
        have hsplit : bracket X ^ (η + 2 * (n : ℝ)) = bracket X ^ p * bracket X ^ (2 * B.r) *
            bracket X ^ (2 * (n : ℝ)) := by
          rw [← Real.rpow_add hJ, ← Real.rpow_add hJ, hp]; ring_nf
        have hc1 : bracket X ^ (2 * B.r) * bracket X ^ (-2 * B.r) = 1 := by
          rw [← Real.rpow_add hJ]; ring_nf; exact Real.rpow_zero _
        have hc2 : bracket X ^ (2 * (n : ℝ)) * bracket X ^ (-2 * (n : ℝ)) = 1 := by
          rw [← Real.rpow_add hJ]; ring_nf; exact Real.rpow_zero _
        rw [mul_pow, mul_pow, mul_pow, mul_pow, hR3, hJr, hJn', hsplit, hA]
        linear_combination (((‖L1‖ + ‖L2‖) * K) ^ 2 * R ^ (6 - 6 * B.r) * bracket X ^ p) *
          (bracket X ^ (2 * (n : ℝ)) * bracket X ^ (-2 * (n : ℝ)) * hc1 + hc2)
      rw [e1]
      refine mul_le_mul_of_nonneg_left ?_ hA0
      have hle : ‖X‖ ≤ bracket X := by
        unfold bracket
        exact Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg X])
      exact Real.rpow_le_rpow_of_nonpos hXn hle (by linarith)
    · have hi0 : Set.indicator {Y : Vel 3 | R ≤ ‖Y‖} (1 : Vel 3 → ℝ) X = 0 :=
        Set.indicator_of_notMem (show X ∉ {Y : Vel 3 | R ≤ ‖Y‖} from hX) _
      rw [Set.indicator_of_notMem (show X ∉ {X : Vel 3 | R ≤ ‖X‖} from hX)]
      simp [hQ0, hi0]
  obtain ⟨hint, -⟩ := hI R hR1
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
        ‖iteratedFDeriv ℝ n ((L1 ∘ U) + (L2 ∘ Pf)) X‖ ^ 2)
      ≤ ∫⁻ X, ENNReal.ofReal (A * Set.indicator {X : Vel 3 | R ≤ ‖X‖}
          (fun X => ‖X‖ ^ p) X) := lintegral_mono fun X => ENNReal.ofReal_le_ofReal (hpt X)
    _ < ⊤ := (hint.const_mul A).lintegral_lt_top

/-! ### Bilinearity, symmetry and Cauchy–Schwarz of `⟨·,·⟩_{X^{2m}_η}` -/

/-- `Δᵏ` is additive on smooth functions. -/
theorem lapIter_add_aux_bs {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Vel 3 → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    lapIter k (f + g) = lapIter k f + lapIter k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Background.LapAux.lapIter_succ, Background.LapAux.lapIter_succ,
      Background.LapAux.lapIter_succ, ih]
    funext X
    have h2 : ∀ {u : Vel 3 → F}, ContDiff ℝ ∞ u → ContDiffAt ℝ 2 (lapIter k u) X := fun hu =>
      (Background.LapAux.contDiff_lapIter hu k).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    exact (h2 hf).laplacian_add (h2 hg)

/-- `macroPair` is symmetric. -/
theorem macroPair_comm_bs (TU : (Vel 3 → Vel 3) → Vel 3 → Vel 3)
    (TS : (Vel 3 → ℝ) → Vel 3 → ℝ) (a b : MacroField) (X : Vel 3) :
    macroPair TU TS a b X = macroPair TU TS b a X := by
  simp only [macroPair, real_inner_comm (TU (fun Y => (a Y).1) X)]
  ring

/-- `⟨a, b⟩_{Xⁿ_η} = ⟨b, a⟩_{Xⁿ_η}`. -/
theorem XnInner_comm_bs (Wt : SpatialWeight) (n : ℕ) (η ϖ : ℝ) (a b : MacroField) :
    XnInner Wt n η ϖ a b = XnInner Wt n η ϖ b a := by
  unfold XnInner
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  have ht : topPair n a b X = topPair n b a X := by
    unfold topPair
    split_ifs
    · exact macroPair_comm_bs _ _ a b X
    · exact Finset.sum_congr rfl fun i _ => macroPair_comm_bs _ _ a b X
  simp only [ht, macroPair_comm_bs id id a b X]

/-- The top-order pairing of `X^{2m}_η` is additive in its first argument on smooth fields. -/
theorem topPair_even_add_left_bs (m : ℕ) {a b c : MacroField} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (X : Vel 3) :
    topPair (2 * m) (a + b) c X = topPair (2 * m) a c X + topPair (2 * m) b c X := by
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
  simp only [Pi.add_apply, inner_add_left]
  ring

/-- The integrand of `X^{2m}_η` on a macro-regular field is integrable. -/
theorem integrable_xI_bs (Wt : SpatialWeight) (m : ℕ) (η : ℝ) {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    {a : MacroField} (ha : IsMacroRegular η a) :
    Integrable (Background.CrossAux.xI Wt (2 * m) η ϖ a a) :=
  (Background.FMAux.integrand_facts Wt m η ϖ hϖ ha).2

/-- **`⟨·,·⟩_{X^{2m}_η}` is additive in the first argument** on macro-regular fields. -/
theorem XnInner_add_left_bs (Wt : SpatialWeight) (m : ℕ) (η : ℝ) {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    {a b c : MacroField} (ha : IsMacroRegular η a) (hb : IsMacroRegular η b)
    (hc : IsMacroRegular η c) :
    XnInner Wt (2 * m) η ϖ (a + b) c = XnInner Wt (2 * m) η ϖ a c + XnInner Wt (2 * m) η ϖ b c := by
  set xI := Background.CrossAux.xI Wt (2 * m) η ϖ
  have iac : Integrable (xI a c) := Background.CrossAux.integrable_xI Wt (even_two_mul m) η hϖ
    ha.1 hc.1 (integrable_xI_bs Wt m η hϖ ha) (integrable_xI_bs Wt m η hϖ hc)
  have ibc : Integrable (xI b c) := Background.CrossAux.integrable_xI Wt (even_two_mul m) η hϖ
    hb.1 hc.1 (integrable_xI_bs Wt m η hϖ hb) (integrable_xI_bs Wt m η hϖ hc)
  have hpt : ∀ X, xI (a + b) c X = xI a c X + xI b c X := fun X => by
    simp only [xI, Background.CrossAux.xI, topPair_even_add_left_bs m ha.1 hb.1, macroPair, id,
      Pi.add_apply, Prod.fst_add, Prod.snd_add, inner_add_left]
    ring
  have e1 : XnInner Wt (2 * m) η ϖ (a + b) c = ∫ X, xI (a + b) c X := rfl
  have e2 : XnInner Wt (2 * m) η ϖ a c = ∫ X, xI a c X := rfl
  have e3 : XnInner Wt (2 * m) η ϖ b c = ∫ X, xI b c X := rfl
  rw [e1, e2, e3, ← integral_add iac ibc]
  exact integral_congr_ae (Eventually.of_forall hpt)

/-- **Cauchy–Schwarz in `X^{2m}_η`** on macro-regular fields. -/
theorem abs_XnInner_le_bs (Wt : SpatialWeight) (m : ℕ) (η : ℝ) {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    {a b : MacroField} (ha : IsMacroRegular η a) (hb : IsMacroRegular η b) :
    |XnInner Wt (2 * m) η ϖ a b| ≤ XnNorm Wt (2 * m) η ϖ a * XnNorm Wt (2 * m) η ϖ b :=
  Background.CrossAux.abs_XnInner_le Wt (even_two_mul m) η hϖ (integrable_xI_bs Wt m η hϖ ha)
    (integrable_xI_bs Wt m η hϖ hb)

/-! ### Nestedness of the `Xⁿ_η` norms -/

/-- `Σ_c (∂_c Δᵏ u)² φ^{2(2k+1)} ≤ 3ᵏ Eₙ(u)` and `u² ≤ Eₙ(u)` for `2k + 1 ≤ n`
(`2k + 1 ≤ n`). -/
theorem odd_top_le_En_gen_lw (Wt : SpatialWeight) (k n : ℕ) (hn : 2 * k + 1 ≤ n)
    {u : Vel 3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (X : Vel 3) :
    Wt.φ X ^ (2 * (2 * k + 1)) * ∑ c : Fin 3,
        fderiv ℝ (lapIter k u) X (EuclideanSpace.single c 1) ^ 2 ≤
      3 ^ k * Background.FMAux.En Wt (n) u X ∧
    u X ^ 2 ≤ Background.FMAux.En Wt (n) u X := by
  have hφ : 0 ≤ Wt.φ X ^ (2 * (2 * k + 1)) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have hG := Background.WEAux.G_lapIter_le hu k 1 X
  rw [Background.CrossAux.G_one] at hG
  have hterm : ∀ j ∈ Finset.range (n + 1), 0 ≤ ∑ r : Fin j → Fin 3,
      (Wt.φ X ^ j * PhaseCalc.dXL (List.ofFn r) u X) ^ 2 := fun j _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hj : Wt.φ X ^ (2 * (2 * k + 1)) * Background.WEAux.G (1 + 2 * k) u X ≤
      Background.FMAux.En Wt (n) u X := by
    have e : Wt.φ X ^ (2 * (2 * k + 1)) * Background.WEAux.G (1 + 2 * k) u X =
        ∑ r : Fin (2 * k + 1) → Fin 3,
          (Wt.φ X ^ (2 * k + 1) * PhaseCalc.dXL (List.ofFn r) u X) ^ 2 := by
      rw [show 1 + 2 * k = 2 * k + 1 by ring, Background.WEAux.G, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_pow, ← pow_mul, mul_comm (2 * k + 1) 2]
    rw [e]
    exact Finset.single_le_sum (f := fun j => ∑ r : Fin j → Fin 3,
      (Wt.φ X ^ j * PhaseCalc.dXL (List.ofFn r) u X) ^ 2) hterm
      (Finset.mem_range.2 (by omega))
  refine ⟨?_, ?_⟩
  · calc Wt.φ X ^ (2 * (2 * k + 1)) * ∑ c : Fin 3,
          fderiv ℝ (lapIter k u) X (EuclideanSpace.single c 1) ^ 2
        ≤ Wt.φ X ^ (2 * (2 * k + 1)) * (3 ^ k * Background.WEAux.G (1 + 2 * k) u X) :=
          mul_le_mul_of_nonneg_left hG hφ
      _ = 3 ^ k * (Wt.φ X ^ (2 * (2 * k + 1)) * Background.WEAux.G (1 + 2 * k) u X) := by ring
      _ ≤ 3 ^ k * Background.FMAux.En Wt (n) u X :=
          mul_le_mul_of_nonneg_left hj (by positivity)
  · have h0 := Finset.single_le_sum (f := fun j => ∑ r : Fin j → Fin 3,
      (Wt.φ X ^ j * PhaseCalc.dXL (List.ofFn r) u X) ^ 2) hterm
      (Finset.mem_range.2 (show 0 < n + 1 by omega))
    have e : ∑ r : Fin 0 → Fin 3, (Wt.φ X ^ 0 * PhaseCalc.dXL (List.ofFn r) u X) ^ 2 =
        u X ^ 2 := by
      simp [PhaseCalc.dXL]
    rw [e] at h0
    exact h0

/-- **Nestedness** `‖W‖_{X^{2k+1}_η} ≲ ‖W‖_{X^{2(k+j)}_η}`, `j ≥ 1`, on macro-regular fields
(`ϖ' > 0`), from the weighted elliptic estimate
(`FMAux.weighted_elliptic`) applied to the coordinates `cᵢ(W)`. Used at `2k + 3 ≤ 2k + 6`. -/
theorem XnNorm_odd_le_gen_lw (Wt : SpatialWeight) (k j : ℕ) (hj : 1 ≤ j) (η : ℝ) {ϖ ϖ' : ℝ}
    (hϖ : 0 ≤ ϖ) (hϖ' : 0 < ϖ') : ∃ C : ℝ, 0 ≤ C ∧ ∀ W, IsMacroRegular η W →
      XnNorm Wt (2 * k + 1) η ϖ W ≤ C * XnNorm Wt (2 * (k + j)) η ϖ' W := by
  obtain ⟨K, hK0, hK⟩ := Background.FMAux.weighted_elliptic Wt (k + j) η
  set c1 : ℝ := 3 / 5 * (3 ^ k + ϖ) with hc1
  set c2 : ℝ := 5 / 3 * max 1 ϖ'⁻¹ with hc2
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2 := by positivity
  refine ⟨√(c1 * K * c2), Real.sqrt_nonneg _, fun W hW => ?_⟩
  set w : Fin 5 → Vel 3 → ℝ := fun i => Background.FMAux.wc W i with hw
  have hwc : ∀ i, ContDiff ℝ ∞ (w i) := fun i => Background.FMAux.contDiff_wc hW.1 i
  set J : Vel 3 → ℝ := fun X => bracket X ^ η with hJ
  have hJ0 : ∀ X, 0 ≤ J X := fun X => Real.rpow_nonneg (bracket_pos X).le _
  obtain ⟨h1n, h1i⟩ := Background.CrossAux.integrand_facts_odd Wt k η ϖ hϖ hW
  obtain ⟨h2n, h2i⟩ := Background.FMAux.integrand_facts Wt (k + j) η ϖ' hϖ'.le hW
  set I1 : Vel 3 → ℝ := fun X => bracket X ^ η * (Wt.φ X ^ (2 * (2 * k + 1)) *
    topPair (2 * k + 1) W W X + ϖ * macroPair id id W W X) with hI1
  set I2 : Vel 3 → ℝ := fun X => bracket X ^ η * (Wt.φ X ^ (2 * (2 * (k + j))) *
    topPair (2 * (k + j)) W W X + ϖ' * macroPair id id W W X) with hI2
  -- pointwise: `I₁ ≤ c₁ Σᵢ J E_{2k+6}(cᵢ)`, `Σᵢ J (φ^{..}(Δ^{k+3}cᵢ)² + cᵢ²) ≤ c₂ I₂`
  have hp1 : ∀ X, I1 X ≤ c1 * ∑ i, J X * Background.FMAux.En Wt (2 * (k + j)) (w i) X := by
    intro X
    have e1 := Background.CrossAux.topPair_odd_eq hW.1 k X
    have e2 := Background.FMAux.macroPair_eq W X
    simp only [hI1, e1, e2]
    have hb := fun i => odd_top_le_En_gen_lw Wt k (2 * (k + j)) (by omega) (hwc i) X
    have hE : ∀ i, 0 ≤ Background.FMAux.En Wt (2 * (k + j)) (w i) X := fun i =>
      Background.FMAux.En_nonneg _ _ _ _
    have hs1 : Wt.φ X ^ (2 * (2 * k + 1)) * (3 / 5 * ∑ c : Fin 3, ∑ i,
        fderiv ℝ (lapIter k (Background.FMAux.wc W i)) X (EuclideanSpace.single c 1) ^ 2) ≤
        3 / 5 * (3 ^ k * ∑ i, Background.FMAux.En Wt (2 * (k + j)) (w i) X) := by
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := (hb i).1
      nlinarith
    have hs2 : ϖ * (3 / 5 * ∑ i, Background.FMAux.wc W i X ^ 2) ≤
        3 / 5 * (ϖ * ∑ i, Background.FMAux.En Wt (2 * (k + j)) (w i) X) := by
      have : ∑ i, Background.FMAux.wc W i X ^ 2 ≤ ∑ i, Background.FMAux.En Wt (2 * (k + j))
          (w i) X := Finset.sum_le_sum fun i _ => (hb i).2
      nlinarith
    have hsum : 0 ≤ ∑ i, Background.FMAux.En Wt (2 * (k + j)) (w i) X :=
      Finset.sum_nonneg fun i _ => hE i
    rw [← Finset.mul_sum]
    have := hJ0 X
    simp only [hJ] at this ⊢
    have h := mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) this
    rw [hc1]
    set S := ∑ i, Background.FMAux.En Wt (2 * (k + j)) (w i) X
    linarith [h, show bracket X ^ η * (3 / 5 * (3 ^ k * S) + 3 / 5 * (ϖ * S)) =
      3 / 5 * (3 ^ k + ϖ) * (bracket X ^ η * S) by ring]
  have hp2 : ∀ X, ∑ i, J X * (Wt.φ X ^ (2 * (2 * (k + j))) * lapIter (k + j) (w i) X ^ 2 +
      w i X ^ 2) ≤ c2 * I2 X := by
    intro X
    have e1 := Background.FMAux.topPair_eq hW.1 (k + j) X
    have e2 := Background.FMAux.macroPair_eq W X
    simp only [hI2, e1, e2]
    have hφ : 0 ≤ Wt.φ X ^ (2 * (2 * (k + j))) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    set A := ∑ i, Background.FMAux.wc W i X ^ 2
    set T := ∑ i, lapIter (k + j) (Background.FMAux.wc W i) X ^ 2
    have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hl : ∑ i, J X * (Wt.φ X ^ (2 * (2 * (k + j))) * lapIter (k + j) (w i) X ^ 2 +
        w i X ^ 2) = J X * (Wt.φ X ^ (2 * (2 * (k + j))) * T + A) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hl]
    have hm1 : (1 : ℝ) ≤ max 1 ϖ'⁻¹ := le_max_left _ _
    have hm2 : ϖ'⁻¹ ≤ max 1 ϖ'⁻¹ := le_max_right _ _
    have hA' : A ≤ max 1 ϖ'⁻¹ * (ϖ' * A) := by
      have : ϖ'⁻¹ * (ϖ' * A) = A := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right hm2 (mul_nonneg hϖ'.le hA)]
    have hT' : Wt.φ X ^ (2 * (2 * (k + j))) * T ≤
        max 1 ϖ'⁻¹ * (Wt.φ X ^ (2 * (2 * (k + j))) * T) := by
      nlinarith [mul_nonneg hφ hT]
    have hJX := hJ0 X
    simp only [hJ] at hJX ⊢
    rw [hc2]
    have key : Wt.φ X ^ (2 * (2 * (k + j))) * T + A ≤
        5 / 3 * max 1 ϖ'⁻¹ * (Wt.φ X ^ (2 * (2 * (k + j))) * (3 / 5 * T) +
          ϖ' * (3 / 5 * A)) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left key hJX]
  -- integrate
  have hX1 : XnInner Wt (2 * k + 1) η ϖ W W = ∫ X, I1 X := rfl
  have hX2 : XnInner Wt (2 * (k + j)) η ϖ' W W = ∫ X, I2 X := rfl
  have hI10 : 0 ≤ ∫ X, I1 X := integral_nonneg h1n
  have hI20 : 0 ≤ ∫ X, I2 X := integral_nonneg h2n
  have hmeas : ∀ i, Measurable fun X => ENNReal.ofReal (J X *
      Background.FMAux.En Wt (2 * (k + j)) (w i) X) := fun i =>
    (((contDiff_bracket_rpow η).continuous.mul
      (Background.FMAux.continuous_En Wt _ (hwc i))).measurable).ennreal_ofReal
  have hmeas2 : ∀ i, Measurable fun X => ENNReal.ofReal (J X *
      (Wt.φ X ^ (2 * (2 * (k + j))) * lapIter (k + j) (w i) X ^ 2 + w i X ^ 2)) := fun i =>
    (((contDiff_bracket_rpow η).continuous.mul
      (((Wt.contDiff.continuous.pow _).mul ((Background.LapAux.contDiff_lapIter (hwc i)
        (k + j)).continuous.pow 2)).add ((hwc i).continuous.pow 2))).measurable).ennreal_ofReal
  have key : ENNReal.ofReal (∫ X, I1 X) ≤ ENNReal.ofReal (c1 * K * c2) *
      ENNReal.ofReal (∫ X, I2 X) := by
    rw [ofReal_integral_eq_lintegral_ofReal h1i (Eventually.of_forall h1n),
      ofReal_integral_eq_lintegral_ofReal h2i (Eventually.of_forall h2n)]
    calc ∫⁻ X, ENNReal.ofReal (I1 X)
        ≤ ∫⁻ X, ENNReal.ofReal c1 * ∑ i, ENNReal.ofReal (J X *
            Background.FMAux.En Wt (2 * (k + j)) (w i) X) := by
          refine lintegral_mono fun X => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hJ0 X)
            (Background.FMAux.En_nonneg _ _ _ _)), ← ENNReal.ofReal_mul hc10]
          exact ENNReal.ofReal_le_ofReal (hp1 X)
      _ = ENNReal.ofReal c1 * ∑ i, ∫⁻ X, ENNReal.ofReal (J X *
            Background.FMAux.En Wt (2 * (k + j)) (w i) X) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _
            fun i _ => hmeas i]
      _ ≤ ENNReal.ofReal c1 * ∑ i, ENNReal.ofReal K * ∫⁻ X, ENNReal.ofReal (J X *
            (Wt.φ X ^ (2 * (2 * (k + j))) * lapIter (k + j) (w i) X ^ 2 + w i X ^ 2)) := by
          gcongr with i
          exact hK (w i) (hwc i)
      _ = ENNReal.ofReal (c1 * K) * ∫⁻ X, ∑ i, ENNReal.ofReal (J X *
            (Wt.φ X ^ (2 * (2 * (k + j))) * lapIter (k + j) (w i) X ^ 2 + w i X ^ 2)) := by
          rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul hc10,
            lintegral_finsetSum _ fun i _ => hmeas2 i]
      _ ≤ ENNReal.ofReal (c1 * K) * ∫⁻ X, ENNReal.ofReal (c2 * I2 X) := by
          gcongr with X
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hJ0 X) (add_nonneg
            (mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) (sq_nonneg _))
            (sq_nonneg _))]
          exact ENNReal.ofReal_le_ofReal (hp2 X)
      _ = ENNReal.ofReal (c1 * K * c2) * ∫⁻ X, ENNReal.ofReal (I2 X) := by
          simp_rw [ENNReal.ofReal_mul hc20]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            ← ENNReal.ofReal_mul (mul_nonneg hc10 hK0)]
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  have hN1 : XnNorm Wt (2 * k + 1) η ϖ W = √(∫ X, I1 X) := by rw [XnNorm, hX1]
  have hN2 : XnNorm Wt (2 * (k + j)) η ϖ' W = √(∫ X, I2 X) := by rw [XnNorm, hX2]
  rw [hN1, hN2, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt key

/-- **Nestedness** `‖W‖_{X^{2k+1}_η} ≲ ‖W‖_{X^{2k+6}_η}` on macro-regular fields (`ϖ' > 0`):
`XnNorm_odd_le_gen_lw` at `j = 3`. -/
theorem XnNorm_odd_le_bs (Wt : SpatialWeight) (k : ℕ) (η : ℝ) {ϖ ϖ' : ℝ} (hϖ : 0 ≤ ϖ)
    (hϖ' : 0 < ϖ') : ∃ C : ℝ, 0 ≤ C ∧ ∀ W, IsMacroRegular η W →
      XnNorm Wt (2 * k + 1) η ϖ W ≤ C * XnNorm Wt (2 * k + 6) η ϖ' W := by
  simpa only [show 2 * (k + 3) = 2 * k + 6 by ring] using
    XnNorm_odd_le_gen_lw Wt k 3 (by norm_num) η hϖ hϖ'

/-- `‖g‖_{Y^k_{Λ,η}} ≤ ‖g‖_{Y^{k+1}_{Λ,η}}` for `ν ≤ 1` (as `YkNorm_le_succ`). -/
theorem YkLamNorm_le_succ_bs (B' : Background) (Q : CollisionOperator) (Wt : SpatialWeight)
    (s : ℝ) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) (k : ℕ) (η : ℝ) {g : PhaseFn}
    (hfin : B'.YkLamNormSq Q Wt s ν (k + 1) η g < ⊤) :
    B'.YkLamNorm Q Wt s ν k η g ≤ B'.YkLamNorm Q Wt s ν (k + 1) η g := by
  refine Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin.ne ?_)
  have hsub : miPairs k ⊆ miPairs (k + 1) := fun q hq =>
    Background.mem_miPairs_iff_ml.2 ((Background.mem_miPairs_iff_ml.1 hq).trans (Nat.le_succ k))
  refine (Finset.sum_le_sum fun q _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by simp)
  gcongr ?_ * _
  refine ENNReal.ofReal_le_ofReal ?_
  unfold Background.yCoeff
  refine mul_le_mul_of_nonneg_right (zpow_le_zpow_right_of_le_one₀ hν hν1 (by push_cast; omega))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- **`⟨·,·⟩_{X^{2m}_η}` is additive in the first argument** for smooth fields with integrable
diagonal integrands. -/
theorem XnInner_add_left_gen_bs (Wt : SpatialWeight) (m : ℕ) (η : ℝ) {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    {a b c : MacroField} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (ia : Integrable (Background.CrossAux.xI Wt (2 * m) η ϖ a a))
    (ib : Integrable (Background.CrossAux.xI Wt (2 * m) η ϖ b b))
    (ic : Integrable (Background.CrossAux.xI Wt (2 * m) η ϖ c c)) :
    XnInner Wt (2 * m) η ϖ (a + b) c =
      XnInner Wt (2 * m) η ϖ a c + XnInner Wt (2 * m) η ϖ b c := by
  set xI := Background.CrossAux.xI Wt (2 * m) η ϖ
  have iac : Integrable (xI a c) :=
    Background.CrossAux.integrable_xI Wt (even_two_mul m) η hϖ ha hc ia ic
  have ibc : Integrable (xI b c) :=
    Background.CrossAux.integrable_xI Wt (even_two_mul m) η hϖ hb hc ib ic
  have hpt : ∀ X, xI (a + b) c X = xI a c X + xI b c X := fun X => by
    simp only [xI, Background.CrossAux.xI, topPair_even_add_left_bs m ha hb, macroPair, id,
      Pi.add_apply, Prod.fst_add, Prod.snd_add, inner_add_left]
    ring
  have e1 : XnInner Wt (2 * m) η ϖ (a + b) c = ∫ X, xI (a + b) c X := rfl
  have e2 : XnInner Wt (2 * m) η ϖ a c = ∫ X, xI a c X := rfl
  have e3 : XnInner Wt (2 * m) η ϖ b c = ∫ X, xI b c X := rfl
  rw [e1, e2, e3, ← integral_add iac ibc]
  exact integral_congr_ae (Eventually.of_forall hpt)

/-- `IsPhaseRegular` is monotone in the decay exponent (`⟨X⟩ ≥ 1`). -/
theorem isPhaseRegular_mono_bs {η η' : ℝ} (h : η ≤ η') {g : PhaseFn}
    (hg : IsPhaseRegular η' g) : IsPhaseRegular η g := by
  refine ⟨hg.1, fun α β m => lt_of_le_of_lt (lintegral_mono fun X => lintegral_mono fun V => ?_)
    (hg.2 α β m)⟩
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (bracket_pos V).le _)) (sq_nonneg _))
  exact Real.rpow_le_rpow_of_exponent_le (one_le_bracket X) (by linarith)

/-! ### The regularity of `L_{E,s}` -/

namespace MacroStability

variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}

/-- **`L_{E,s}` maps macro-regular fields to macro-regular fields**, derived from
`macro_identity` (`MacroStability.LEs_isMacroRegular_lr`, `Bootstrap/Setup/LEsRegular.lean`). Used for
`w = W₁(s)`, `W₂(s)` in (9.61a) (`mix_deriv_core_bs`): without it the pairing
`⟨(L_{E,s} − L_E)W₂, W₁⟩_{X^{2k}_{η_}}` cannot be split off, and Proposition 4.10 (`error`), a
bound on `‖·‖_{X^{2k}_{η_}}` (a Bochner integral, `0` for non-integrable integrands), gives no
information. -/
theorem LEs_isMacroRegular_bs (H : MacroStability B Q Wt P) {B' : Background}
    (hB : B.Sibling B') {s : ℝ} (hs : 0 < s) {w : MacroField}
    (hw : IsMacroRegular (etaBar B.r) w) : IsMacroRegular (etaBar B.r) (H.LEs B' s w) :=
  H.LEs_isMacroRegular_lr hB hs hw

/-- `η_ ≤ η̄`. -/
theorem etaLow_le_etaBar_bs (P : Parameters B Q) : P.etaLow ≤ etaBar B.r := by
  have := P.etaLow_gt; have := P.omega_pos; have := B.P.one_lt_r
  have : 0 < 4 * omega Q.γ B.r * B.r := by positivity
  linarith

/-- `L_E A₂(Ŵ)(s) = ∂_sA₂(Ŵ)(s) − K_kŴ(s)` is macro-regular for `s > 0` (`A2_solves`,
`K_regular`). -/
theorem LE_A2_regular_bs (H : MacroStability B Q Wt P) {W : ℝ → MacroField}
    (hW : IsMacroFamily (etaBar B.r) W) {s : ℝ} (hs : 0 < s) :
    IsMacroRegular (etaBar B.r) (H.LE (H.A2 W s)) := by
  have hA2 := H.A2_solves W hW
  have hLE : H.LE (H.A2 W s) = dtW (H.A2 W) s - H.K (W s) := by
    funext X
    have h := (hA2.2.2 s hs X).deriv
    simp only [Pi.sub_apply, dtW, h, add_sub_cancel_right]
  rw [hLE]
  exact isMacroRegular_sub_bs (hA2.2.1.isMacroRegular_bs s).2 (H.K_regular _).1

/-- **The energy identity of (9.59)–(9.61a), generic form**: for a macro family `W₁` with
locally uniform bounds solving, at `s > 0`,
`∂_sW₁ = (L_{E,s} − K_k)W₁ + (L_{E,s} − L_E)W₂ + (−I₁, −I₂, I₂)(g) − D` for macro-regular `W₂`,
`L_E W₂`, `D` and a phase-regular `g`, and for `R₀ ≥ R₀₁`,
`d/ds ‖W₁‖²_{X^{2k}_{η_}} = 2⟨∂_sW₁, W₁⟩` and
`⟨∂_sW₁, W₁⟩ ≤ −λ₁‖W₁‖² + (‖(L_{E,s} − L_E)W₂‖ + ‖D‖)‖W₁‖ + ⟨W₁, (−I₁, −I₂, I₂)(g)⟩`
(all in `X^{2k}_{η_}`). Used for (9.39) (`mix_deriv_core_bs`, `D` the profile forcing) and for
the difference system (9.73) of §9.6 (`D = 0`). -/
theorem mix_deriv_core_gen_bs (hQ : TransportAdmissible Q B.r) (H : MacroStability B Q Wt P)
    {B' : Background} (hB : B.Sibling B') (hR01 : H.R01 ≤ B'.R0) {W1 : ℝ → MacroField}
    {W2 Df : MacroField} {g : PhaseFn} {s : ℝ} (hs : 0 < s)
    (hW1 : IsMacroRegular (etaBar B.r) (W1 s)) (hrad : IsRadialMacro (W1 s))
    (hloc : IsMacroFamilyLoc (etaBar B.r) W1) (hW2 : IsMacroRegular (etaBar B.r) W2)
    (hLEr : IsMacroRegular (etaBar B.r) (H.LE W2)) (hDr : IsMacroRegular P.etaLow Df)
    (hg : IsPhaseRegular P.etaLow g)
    (hWeq : ∀ X, HasDerivAt (fun τ => W1 τ X) (H.LEs B' s (W1 s) X - H.K (W1 s) X +
      (H.LEs B' s W2 X - H.LE W2 X) + B'.microForcing s g X - Df X) s) :
    HasDerivAt (fun τ => H.X (2 * P.k) P.etaLow (W1 τ) ^ 2)
      (2 * XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (dtW W1 s) (W1 s)) s ∧
    XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (dtW W1 s) (W1 s) ≤
      -P.lam1 * H.X (2 * P.k) P.etaLow (W1 s) ^ 2 +
        (H.X (2 * P.k) P.etaLow (H.LEs B' s W2 - H.LE W2) +
          H.X (2 * P.k) P.etaLow Df) * H.X (2 * P.k) P.etaLow (W1 s) +
        XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (W1 s) (B'.microForcing s g) := by
  set η := P.etaLow with hηdef
  set ϖ := H.ϖ (2 * P.k) P.etaLow with hϖdef
  have hϖ : 0 ≤ ϖ := (H.ϖ_pos _ _).le
  have hηl : η ≤ etaBar B.r := etaLow_le_etaBar_bs P
  have hs0 : 0 ≤ s := hs.le
  have hW1l : IsMacroRegular η (W1 s) := isMacroRegular_mono_bs hηl hW1
  -- the derivative
  have hX2 : ∀ V : MacroField, H.X (2 * P.k) η V ^ 2 = XnInner Wt (2 * P.k) η ϖ V V := fun V =>
    Real.sq_sqrt (integral_nonneg fun X =>
      Background.CrossAux.xI_nonneg Wt (even_two_mul P.k) η hϖ V X)
  have hder : HasDerivAt (fun τ => H.X (2 * P.k) η (W1 τ) ^ 2)
      (2 * XnInner Wt (2 * P.k) η ϖ (dtW W1 s) (W1 s)) s := by
    have e : (fun τ => H.X (2 * P.k) η (W1 τ) ^ 2) =
        fun τ => XnInner Wt (2 * P.k) η ϖ (W1 τ) (W1 τ) := funext fun τ => hX2 (W1 τ)
    rw [e]
    exact hasDerivAt_XnInner_even Wt P.k ϖ (hloc.mono_eta hηl) s
  refine ⟨hder, ?_⟩
  -- the equation
  set A : MacroField := H.LEs B' s (W1 s) - H.K (W1 s) with hAdef
  set Bf : MacroField := H.LEs B' s W2 - H.LE W2 with hBfdef
  set Cf : MacroField := B'.microForcing s g with hCfdef
  have hdt : dtW W1 s + Df = (A + Bf) + Cf := by
    funext X
    have h := (hWeq X).deriv
    simp only [Pi.add_apply, Pi.sub_apply, hAdef, hBfdef, hCfdef, dtW, h]
    abel
  -- regularity of the pieces
  have hAr : IsMacroRegular η A := isMacroRegular_mono_bs hηl
    (isMacroRegular_sub_bs (H.LEs_isMacroRegular_bs hB hs hW1) (H.K_regular _).1)
  have hBr : IsMacroRegular η Bf := isMacroRegular_mono_bs hηl
    (isMacroRegular_sub_bs (H.LEs_isMacroRegular_bs hB hs hW2) hLEr)
  have hdtr : IsMacroRegular η (dtW W1 s) :=
    isMacroRegular_mono_bs hηl (hloc.isMacroRegular_bs s).2
  have hCc : ContDiff ℝ ∞ Cf := Background.CrossAux.contDiff_microForcing B Wt hB hs0 hg
  obtain ⟨Cx, -, hCx⟩ := Background.CrossAux.XnSq_microForcing_le B Q Wt hQ (even_two_mul P.k)
    η P.ν ϖ P.ν_pos P.ν_le_one hϖ
  have hCi := (hCx B' hB s hs0 g hg).1
  -- the splitting
  have hABr : IsMacroRegular η (A + Bf) := Background.isMacroRegular_add_bs hAr hBr
  have s1 := XnInner_add_left_bs Wt P.k η hϖ hdtr hDr hW1l
  have s2 := XnInner_add_left_gen_bs Wt P.k η hϖ hABr.1 hCc hW1l.1
    (integrable_xI_bs Wt P.k η hϖ hABr) hCi (integrable_xI_bs Wt P.k η hϖ hW1l)
  have s3 := XnInner_add_left_bs Wt P.k η hϖ hAr hBr hW1l
  rw [hdt, s2, s3] at s1
  -- the bounds
  have hcoer := H.coercive_low B' hB hR01 s hs0 (W1 s) hW1 hrad
  have hBb := abs_XnInner_le_bs Wt P.k η hϖ hBr hW1l
  have hDb := abs_XnInner_le_bs Wt P.k η hϖ hDr hW1l
  have hXW : H.X (2 * P.k) η (W1 s) = XnNorm Wt (2 * P.k) η ϖ (W1 s) := rfl
  have hXB : H.X (2 * P.k) η Bf = XnNorm Wt (2 * P.k) η ϖ Bf := rfl
  have hXD : H.X (2 * P.k) η Df = XnNorm Wt (2 * P.k) η ϖ Df := rfl
  rw [hX2 (W1 s), XnInner_comm_bs Wt (2 * P.k) η ϖ (W1 s) Cf, hXW, hXB, hXD]
  have h1 := (abs_le.1 hBb).2
  have h2 := (abs_le.1 hDb).1
  linarith

/-- **The energy identity of (9.59)–(9.61a)** (BCGJVY §9.5.2): along a solution of (9.39) on
`[0, T)`, at `s ∈ (0, T)` and for `R₀ ≥ R₀₁`,
`d/ds ‖W₁‖²_{X^{2k}_{η_}} = 2⟨∂_sW₁, W₁⟩_{X^{2k}_{η_}}`
and, with (4.18) (`coercive_low`) for `(L_{E,s} − K_k)W₁` and Cauchy–Schwarz for
`(L_{E,s} − L_E)W₂` and the profile forcing,
`⟨∂_sW₁, W₁⟩ ≤ −λ₁‖W₁‖² + (‖(L_{E,s} − L_E)W₂‖ + ‖(C̄_s³E_U, C̄_s³E_P, 0)‖)‖W₁‖ +
⟨W₁, (−I₁, −I₂, I₂)(F̃_m)⟩` (all in `X^{2k}_{η_}`). -/
theorem mix_deriv_core_bs (hQ : TransportAdmissible Q B.r) (H : MacroStability B Q Wt P)
    {B' : Background} (hB : B.Sibling B') (hR01 : H.R01 ≤ B'.R0) {ε₀ : ℝ}
    {W1hat W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} {T s : ℝ}
    (hW : IsMacroFamily (etaBar B.r) W1hat) (hsys : H.IsSystemOn B' ε₀ W1hat W1 Fm T)
    (hs : s ∈ Ioo 0 T) :
    HasDerivAt (fun τ => H.X (2 * P.k) P.etaLow (W1 τ) ^ 2)
      (2 * XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (dtW W1 s) (W1 s)) s ∧
    XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (dtW W1 s) (W1 s) ≤
      -P.lam1 * H.X (2 * P.k) P.etaLow (W1 s) ^ 2 +
        (H.X (2 * P.k) P.etaLow (H.LEs B' s (H.A2 W1hat s) - H.LE (H.A2 W1hat s)) +
          H.X (2 * P.k) P.etaLow (B'.errorMacro s)) * H.X (2 * P.k) P.etaLow (W1 s) +
        XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (W1 s)
          (B'.microForcing s (Fm s)) := by
  have hrr : B'.r = B.r := by show B'.P.r = B.P.r; rw [hB.1]
  have hηl : P.etaLow ≤ etaBar B.r := etaLow_le_etaBar_bs P
  have hfam : IsMacroFamily (etaBar B.r) W1 := by rw [← hrr]; exact hsys.1
  have hloc : IsMacroFamilyLoc (etaBar B.r) W1 := by rw [← hrr]; exact hsys.2.2.2.2
  have hFm : IsRegularFamily (etaBar B.r) Fm := by rw [← hrr]; exact hsys.2.1
  have hA2 := H.A2_solves W1hat hW
  exact H.mix_deriv_core_gen_bs hQ hB hR01 hs.1 (hfam.2.1 s).1 (hfam.2.1 s).2 hloc
    (hA2.1.2.1 s).1 (H.LE_A2_regular_bs hW hs.1)
    (B.isMacroRegular_errorMacro_bs hB hs.1.le hηl)
    (isPhaseRegular_mono_bs hηl (hFm.isPhaseRegular s)) (hsys.2.2.2.1 s hs).1

end MacroStability

end KineticTheory.Implosion
