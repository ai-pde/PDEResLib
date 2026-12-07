import PDEResearchLib.KineticTheory.Implosion.CrossTerms.TopIBPAlpha

/-!
# Top-order cross terms: BCGJVY (7.8)–(7.11) assembled

`TopIBP.top_cross` is the content of `CrossAux.top_cross_ibp` (`CrossTerms/Main.lean`): for even
`k = 2n ≥ 2`, `κ⟨W, (−I₁, −I₂, I₂)(g)⟩_{X^k_η}` (without the `ϖ`-term) equals the top-order cross
term `crossTop` of (6.8d) up to `O(‖W‖_{X^k_η} ‖g‖_{Y^k_{Λ,η}})`:

* `κ⟨W, mf⟩` is `Σᵢ ∫ ⟨X⟩^η φ₁^{4n} Δⁿcᵢ(W) Δⁿcᵢ(mf)` (`topPair_eq₂`, `κ · 3/5 = 1`);
* `TopIBP.lap_pair` turns `Δⁿ ⊗ Δⁿ` into `Σ_{|α| = 2n} (2n)!/α! ∂^α ⊗ ∂^α` ((2.30), integration
  by parts), the error being `J = ∫ ⟨X⟩^η E_{2n}(c(W))^{1/2} ‖D^{≤2n}g‖_Λ` (`En_mf_le`);
* `TopIBP.alpha_term` identifies each `α`-term with the corresponding term of `crossTop` up to `J`;
* `J ≲ ‖W‖_{X^k_η} ‖g‖_{Y^k_{Λ,η}}` (`Jl_le`, the weighted elliptic estimate `lint_PW_le` and
  `CrossAux.lintegral_DleLamSq_le`).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos contDiff_bracket_rpow)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

namespace TopIBP

open PhaseCalc CrossAux

/-- `∑ i, fmCoef w i * fmCoef w' i` equals `5 / 3 * (⟪w.1, w'.1⟫ + w.2.1 * w'.2.1 + 3 / 2 * (w.2.2
* w'.2.2))`. -/
theorem sum_fmCoef_mul (w w' : Vel 3 × ℝ × ℝ) :
    ∑ i, fmCoef w i * fmCoef w' i =
      5 / 3 * (⟪w.1, w'.1⟫ + w.2.1 * w'.2.1 + 3 / 2 * (w.2.2 * w'.2.2)) := by
  have h6 : (√6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hk : (√kappa) ^ 2 = 5 / 3 := by rw [Real.sq_sqrt (by norm_num [kappa])]; rfl
  have hn : ⟪w.1, w'.1⟫ = w.1 0 * w'.1 0 + w.1 1 * w'.1 1 + w.1 2 * w'.1 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  have e0 : ∀ v : Vel 3 × ℝ × ℝ, fmCoef v 0 = v.2.1 + v.2.2 := fun v => rfl
  have e1 : ∀ v : Vel 3 × ℝ × ℝ, fmCoef v 1 = √kappa * v.1 0 := fun v => rfl
  have e2 : ∀ v : Vel 3 × ℝ × ℝ, fmCoef v 2 = √kappa * v.1 1 := fun v => rfl
  have e3 : ∀ v : Vel 3 × ℝ × ℝ, fmCoef v 3 = √kappa * v.1 2 := fun v => rfl
  have e4 : ∀ v : Vel 3 × ℝ × ℝ, fmCoef v 4 = (2 * v.2.1 - 3 * v.2.2) / √6 := fun v => rfl
  have hk' : √kappa * √kappa = 5 / 3 := by
    rw [Real.mul_self_sqrt (by norm_num [kappa])]; rfl
  have h6' : (√6)⁻¹ * (√6)⁻¹ = (1 / 6 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [Fin.sum_univ_five, e0, e0, e1, e1, e2, e2, e3, e3, e4, e4, hn]
  simp only [div_eq_mul_inv]
  linear_combination (w.1 0 * w'.1 0 + w.1 1 * w'.1 1 + w.1 2 * w'.1 2) * hk' +
    ((2 * w.2.1 - 3 * w.2.2) * (2 * w'.2.1 - 3 * w'.2.2)) * h6'

/-- `topPair` of two fields in the coordinates `cᵢ`. -/
theorem topPair_eq₂ {Wa Wb : MacroField} (ha : ContDiff ℝ ∞ Wa) (hb : ContDiff ℝ ∞ Wb) (n : ℕ)
    (X : Vel 3) : topPair (2 * n) Wa Wb X =
      3 / 5 * ∑ i, lapIter n (FMAux.wc Wa i) X * lapIter n (FMAux.wc Wb i) X := by
  have h1 : ∀ {W : MacroField}, ContDiff ℝ ∞ W →
      lapIter n (fun Y => (W Y).1) = fun Y => (lapIter n W Y).1 := fun hW =>
    FMAux.lapIter_clm (ContinuousLinearMap.fst ℝ (Vel 3) (ℝ × ℝ)) hW n
  have h2 : ∀ {W : MacroField}, ContDiff ℝ ∞ W →
      lapIter n (fun Y => (W Y).2.1) = fun Y => (lapIter n W Y).2.1 := fun hW =>
    FMAux.lapIter_clm ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (Vel 3) (ℝ × ℝ))) hW n
  have h3 : ∀ {W : MacroField}, ContDiff ℝ ∞ W →
      lapIter n (fun Y => (W Y).2.2) = fun Y => (lapIter n W Y).2.2 := fun hW =>
    FMAux.lapIter_clm ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (Vel 3) (ℝ × ℝ))) hW n
  have hw : ∀ {W : MacroField}, ContDiff ℝ ∞ W → ∀ i,
      lapIter n (FMAux.wc W i) X = fmCoef (lapIter n W X) i := fun hW i =>
    congrFun (FMAux.lapIter_clm (FMAux.fmL i) hW n) X
  simp only [topPair, if_pos (even_two_mul n), Nat.mul_div_cancel_left n two_pos, macroPair,
    h1 ha, h1 hb, h2 ha, h2 hb, h3 ha, h3 hb, hw ha, hw hb, sum_fmCoef_mul]
  ring

/-- `∫ ⟨X⟩^η φ₁^{4n} Δⁿu Δⁿv` has an integrable integrand. -/
theorem integrable_lap {η : ℝ} {u v : Vel 3 → ℝ} (hu : WReg Wt η u) (hv : WReg Wt η v) (n : ℕ) :
    Integrable (fun X => bracket X ^ η * Wt.φ X ^ (4 * n) * lapIter n u X * lapIter n v X) := by
  have one_c : Continuous fun _ : Vel 3 => (1 : ℝ) := continuous_const
  have one_b : ∀ X : Vel 3, |(fun _ : Vel 3 => (1 : ℝ)) X| ≤ 1 := fun X => by simp
  refine (integrable_finsetSum Finset.univ fun S _ => integrable_finsetSum Finset.univ
    fun T _ => intP' Wt hu hv (List.ofFn S ++ List.ofFn S) (List.ofFn T ++ List.ofFn T)
      (N := 4 * n) (by simp; ring) one_c one_b).congr
    (Filter.Eventually.of_forall fun X => ?_)
  simp only [lapIter_eq_sum n hu.1, lapIter_eq_sum n hv.1, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by ring

include Q in
/-- `E_m(cᵢ(mf)) ≲ ‖D^{≤m+1}g‖²_Λ` pointwise. -/
theorem En_mf_le (hQ : TransportAdmissible Q B.r) (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ (η : ℝ) (g : PhaseFn), IsPhaseRegular η g →
      ∀ (i : Fin 5) X, FMAux.En Wt m (FMAux.wc (B'.microForcing s g) i) X ≤
        K * B'.DleLamSq Q Wt s (m + 1) g X := by
  choose C hC0 hC using fun j : ℕ => CrossAux.wc_deriv_le B Q Wt hQ j
  refine ⟨∑ j ∈ Finset.range (m + 1), (3 : ℝ) ^ j * C j ^ 2, Finset.sum_nonneg fun j _ =>
    by positivity, fun B' hB' s hs η g hg i X => ?_⟩
  have hD := CrossAux.DleLamSq_nonneg Q Wt B' s (m + 1) g X
  unfold FMAux.En
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjm : j + 1 ≤ m + 1 := by have := Finset.mem_range.1 hj; omega
  calc ∑ r : Fin j → Fin 3, (Wt.φ X ^ j * dXL (List.ofFn r)
        (FMAux.wc (B'.microForcing s g) i) X) ^ 2
      ≤ ∑ _r : Fin j → Fin 3, C j ^ 2 * B'.DleLamSq Q Wt s (m + 1) g X := by
        refine Finset.sum_le_sum fun r _ => ?_
        have h := hC j B' hB' s hs η g hg i X r
        have hmono := CrossAux.DleLamSq_mono Q Wt B' s hjm g X
        have hD' := CrossAux.DleLamSq_nonneg Q Wt B' s (j + 1) g X
        rw [← sq_abs]
        calc |Wt.φ X ^ j * dXL (List.ofFn r) (FMAux.wc (B'.microForcing s g) i) X| ^ 2
            ≤ (C j * √(B'.DleLamSq Q Wt s (j + 1) g X)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) h 2
          _ = C j ^ 2 * B'.DleLamSq Q Wt s (j + 1) g X := by rw [mul_pow, Real.sq_sqrt hD']
          _ ≤ _ := mul_le_mul_of_nonneg_left hmono (sq_nonneg _)
    _ = _ := by simp; ring

/-- **The weighted elliptic estimate for the coefficients**:
`∫ ⟨X⟩^η Σᵢ E_{2n}(cᵢ(W)) ≲ ‖W‖²_{X^{2n}_η}`. -/
theorem lint_PW_le (n : ℕ) (η ϖ : ℝ) (hϖ : 0 < ϖ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ W : MacroField,
    IsMacroRegular η W → ∫⁻ X, ENNReal.ofReal (bracket X ^ η * PW Wt (2 * n) W X) ≤
      ENNReal.ofReal (K * XnNorm Wt (2 * n) η ϖ W ^ 2) := by
  obtain ⟨KE, hKE0, hKE⟩ := FMAux.weighted_elliptic Wt n η
  set cϖ := 5 / 3 * max 1 ϖ⁻¹
  have hcϖ : 0 ≤ cϖ := by positivity
  refine ⟨KE * cϖ, by positivity, fun W hW => ?_⟩
  have hWc := hW.1
  obtain ⟨hnn, hint⟩ := FMAux.integrand_facts Wt n η ϖ hϖ.le hW
  have hEm : ∀ i, Measurable fun X => ENNReal.ofReal (bracket X ^ η * FMAux.En Wt (2 * n)
      (FMAux.wc W i) X) := fun i => ENNReal.measurable_ofReal.comp
    ((contDiff_bracket_rpow η).continuous.mul (FMAux.continuous_En Wt _
      (FMAux.contDiff_wc hWc i))).measurable
  have hRm : ∀ i, Measurable fun X => ENNReal.ofReal (bracket X ^ η * (Wt.φ X ^ (2 * (2 * n)) *
      lapIter n (FMAux.wc W i) X ^ 2 + FMAux.wc W i X ^ 2)) := fun i =>
    ENNReal.measurable_ofReal.comp ((contDiff_bracket_rpow η).continuous.mul
      (((Wt.contDiff.continuous.pow _).mul ((FMAux.contDiff_lapIter_wc hWc n i).continuous.pow
        2)).add ((FMAux.contDiff_wc hWc i).continuous.pow 2))).measurable
  have hpt : ∀ X : Vel 3, ENNReal.ofReal (bracket X ^ η * PW Wt (2 * n) W X) =
      ∑ i, ENNReal.ofReal (bracket X ^ η * FMAux.En Wt (2 * n) (FMAux.wc W i) X) := by
    intro X
    have hJ := Real.rpow_nonneg (bracket_pos X).le η
    rw [PW, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg hJ (FMAux.En_nonneg _ _ _ _)]
  have hsum : ∀ X : Vel 3, ∑ i, ENNReal.ofReal (bracket X ^ η * (Wt.φ X ^ (2 * (2 * n)) *
      lapIter n (FMAux.wc W i) X ^ 2 + FMAux.wc W i X ^ 2)) ≤
      ENNReal.ofReal (cϖ * (bracket X ^ η * (Wt.φ X ^ (2 * (2 * n)) * topPair (2 * n) W W X +
        ϖ * macroPair id id W W X))) := by
    intro X
    have hJ := Real.rpow_nonneg (bracket_pos X).le η
    have hφ : 0 ≤ Wt.φ X ^ (2 * (2 * n)) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [FMAux.topPair_eq hWc n X, FMAux.macroPair_eq W X]
    set T := ∑ i, lapIter n (FMAux.wc W i) X ^ 2
    set M := ∑ i, FMAux.wc W i X ^ 2
    have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have e : ∑ i, bracket X ^ η * (Wt.φ X ^ (2 * (2 * n)) * lapIter n (FMAux.wc W i) X ^ 2 +
        FMAux.wc W i X ^ 2) = bracket X ^ η * (Wt.φ X ^ (2 * (2 * n)) * T + M) := by
      simp only [T, M, Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    rw [e]
    have h1 : (1 : ℝ) ≤ max 1 ϖ⁻¹ := le_max_left _ _
    have h2 : ϖ⁻¹ ≤ max 1 ϖ⁻¹ := le_max_right _ _
    have h3 : M ≤ max 1 ϖ⁻¹ * (ϖ * M) := by
      have : M = ϖ⁻¹ * (ϖ * M) := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
        |>.trans_eq' (by rw [← this]; field_simp)
    simp only [cϖ]
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hφ hT), mul_nonneg hJ (mul_nonneg hφ hT),
      mul_le_mul_of_nonneg_left h3 hJ, mul_nonneg hJ hM]
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ η * PW Wt (2 * n) W X)
      = ∑ i, ∫⁻ X, ENNReal.ofReal (bracket X ^ η * FMAux.En Wt (2 * n) (FMAux.wc W i) X) := by
        simp_rw [hpt]; exact lintegral_finsetSum _ fun i _ => hEm i
    _ ≤ ∑ i, ENNReal.ofReal KE * ∫⁻ X, ENNReal.ofReal (bracket X ^ η * (Wt.φ X ^ (2 * (2 * n)) *
          lapIter n (FMAux.wc W i) X ^ 2 + FMAux.wc W i X ^ 2)) :=
        Finset.sum_le_sum fun i _ => hKE _ (FMAux.contDiff_wc hWc i)
    _ = ENNReal.ofReal KE * ∫⁻ X, ∑ i, ENNReal.ofReal (bracket X ^ η * (Wt.φ X ^ (2 * (2 * n)) *
          lapIter n (FMAux.wc W i) X ^ 2 + FMAux.wc W i X ^ 2)) := by
        rw [← Finset.mul_sum, lintegral_finsetSum _ fun i _ => hRm i]
    _ ≤ ENNReal.ofReal KE * ∫⁻ X, ENNReal.ofReal (cϖ * (bracket X ^ η *
          (Wt.φ X ^ (2 * (2 * n)) * topPair (2 * n) W W X + ϖ * macroPair id id W W X))) := by
        gcongr with X; exact hsum X
    _ = ENNReal.ofReal KE * (ENNReal.ofReal cϖ * ENNReal.ofReal
          (XnInner Wt (2 * n) η ϖ W W)) := by
        congr 1
        simp_rw [ENNReal.ofReal_mul hcϖ]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact (ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall hnn)).symm
    _ = ENNReal.ofReal (KE * cϖ * XnNorm Wt (2 * n) η ϖ W ^ 2) := by
        rw [XnNorm, Real.sq_sqrt (show 0 ≤ XnInner Wt (2 * n) η ϖ W W from integral_nonneg hnn),
          ← ENNReal.ofReal_mul hcϖ, ← ENNReal.ofReal_mul hKE0]
        congr 1; simp only [cϖ]; ring

/-- **BCGJVY (7.8)–(7.11)** (the statement of `CrossAux.top_cross_ibp`). -/
theorem top_cross (hQ : TransportAdmissible Q B.r) (k : ℕ) (hk : Even k) (hk2 : 2 ≤ k)
    {η : ℝ} (ν ϖ : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1) (hϖ : 0 < ϖ) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W, IsMacroRegular η W →
      ∀ g, IsPhaseRegular η g → B'.projMicro s g = g →
      |kappa * XnInner Wt k η 0 W (B'.microForcing s g) -
          B'.crossTop Wt s k η (B'.FM s W) g| ≤
        C * XnNorm Wt k η ϖ W * B'.YkLamNorm Q Wt s ν k η g := by
  obtain ⟨n, rfl⟩ := hk
  have hn : 1 ≤ n := by omega
  rw [show n + n = 2 * n by ring]
  obtain ⟨CM, hCM0, hCM⟩ := lap_pair Wt η n hn
  choose Cα hCα0 hCα using fun α : MI => alpha_term B Q Wt hQ α η
  obtain ⟨Kd, hKd0, hKd⟩ := En_mf_le B Q Wt hQ (2 * n - 1)
  obtain ⟨KW, hKW0, hKW⟩ := lint_PW_le Wt n η ϖ hϖ
  obtain ⟨Cl, hCl0, hCl⟩ := CrossAux.lintegral_DleLamSq_le Q Wt
  set SA := ∑ p ∈ miPairs (2 * n), ((2 * n).factorial : ℝ) * Cα p.1 with hSAdef
  have hSA : 0 ≤ SA := Finset.sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (hCα0 _)
  refine ⟨(5 * (CM * √Kd) + SA) * (√KW * √Cl), fun B' hB' s hs W hW g hg hm => ?_⟩
  have hn1 : 2 * n - 1 + 1 = 2 * n := by omega
  set J := (Jl Q Wt B' s η (2 * n) W g).toReal with hJdef
  have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
  set XN := XnNorm Wt (2 * n) η ϖ W with hXN
  set YL := B'.YkLamNorm Q Wt s ν (2 * n) η g with hYL
  have hXN0 : 0 ≤ XN := Real.sqrt_nonneg _
  have hYL0 : 0 ≤ YL := Real.sqrt_nonneg _
  -- `J ≲ ‖W‖ ‖g‖`
  have hJb : J ≤ √KW * √Cl * (XN * YL) := by
    have h1 := Jl_le Q Wt B' s η (2 * n) hW.1 hg.1
    have hA := hKW W hW
    have hfinY : B'.YkLamNormSq Q Wt s ν (2 * n) η g < ⊤ :=
      ENNReal.sum_lt_top.2 fun p _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (B'.YLamNormSq_lt_top_ml Q (B'.isPhaseRegular_Dab Wt hg hs p.1 p.2) hs)
    have hB : ∫⁻ X, ENNReal.ofReal (bracket X ^ η * B'.DleLamSq Q Wt s (2 * n) g X) ≤
        ENNReal.ofReal (Cl * YL ^ 2) := by
      rw [hYL, YkLamNorm, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_mul hCl0,
        ENNReal.ofReal_toReal hfinY.ne]
      exact hCl B' s hs hν hν1 (2 * n) η g hg
    have hle : Jl Q Wt B' s η (2 * n) W g ≤
        ENNReal.ofReal (√(KW * XN ^ 2) * √(Cl * YL ^ 2)) := by
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      gcongr
    have h2 := ENNReal.toReal_le_of_le_ofReal (by positivity) hle
    rw [Real.sqrt_mul hKW0, Real.sqrt_mul hCl0, Real.sqrt_sq hXN0, Real.sqrt_sq hYL0] at h2
    calc J ≤ √KW * XN * (√Cl * YL) := h2
      _ = _ := by ring
  -- step M for each coefficient
  have hwc : ∀ i, WReg Wt η (FMAux.wc W i) := wreg_wc Wt hW
  have hwm : ∀ i, WReg Wt η (FMAux.wc (B'.microForcing s g) i) := wreg_mf B Q Wt hQ hB' hs hg
  have hJf : ∀ i, ∫ X, Jf Wt η (2 * n) (2 * n - 1) (FMAux.wc W i)
      (FMAux.wc (B'.microForcing s g) i) X ≤ √Kd * J := by
    intro i
    have h := abs_int_le_Jl Q Wt B' hs (2 * n) hW hg (F := Jf Wt η (2 * n) (2 * n - 1)
      (FMAux.wc W i) (FMAux.wc (B'.microForcing s g) i)) (Real.sqrt_nonneg Kd) (fun X => by
        rw [abs_of_nonneg (Jf_nonneg Wt η _ _ _ _ X)]
        have hJ := Real.rpow_nonneg (bracket_pos X).le η
        have h1 : √(FMAux.En Wt (2 * n) (FMAux.wc W i) X) ≤ √(PW Wt (2 * n) W X) :=
          Real.sqrt_le_sqrt (Finset.single_le_sum
            (f := fun i => FMAux.En Wt (2 * n) (FMAux.wc W i) X)
            (fun i _ => FMAux.En_nonneg _ _ _ _) (Finset.mem_univ i))
        have h2 : √(FMAux.En Wt (2 * n - 1) (FMAux.wc (B'.microForcing s g) i) X) ≤
            √Kd * √(B'.DleLamSq Q Wt s (2 * n) g X) := by
          rw [← Real.sqrt_mul hKd0]
          refine Real.sqrt_le_sqrt ?_
          have := hKd B' hB' s hs η g hg i X
          rwa [hn1] at this
        simp only [Jf]
        calc bracket X ^ η * (√(FMAux.En Wt (2 * n) (FMAux.wc W i) X) *
              √(FMAux.En Wt (2 * n - 1) (FMAux.wc (B'.microForcing s g) i) X))
            ≤ bracket X ^ η * (√(PW Wt (2 * n) W X) *
              (√Kd * √(B'.DleLamSq Q Wt s (2 * n) g X))) := by gcongr
          _ = _ := by ring)
    exact (le_abs_self _).trans h
  -- the `X^k` pairing as a sum over the coefficients
  have hX : kappa * XnInner Wt (2 * n) η 0 W (B'.microForcing s g) =
      ∑ i, ∫ X, bracket X ^ η * Wt.φ X ^ (4 * n) * lapIter n (FMAux.wc W i) X *
        lapIter n (FMAux.wc (B'.microForcing s g) i) X := by
    rw [← integral_finsetSum _ fun i _ => integrable_lap Wt (hwc i) (hwm i) n, XnInner,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    simp only
    rw [topPair_eq₂ hW.1 (CrossAux.contDiff_microForcing B Wt hB' hs hg) n X,
      show 2 * (2 * n) = 4 * n by ring]
    have hκ : kappa * (3 / 5) = 1 := by norm_num [kappa]
    simp only [zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (bracket X ^ η * Wt.φ X ^ (4 * n) * lapIter n (FMAux.wc W i) X *
      lapIter n (FMAux.wc (B'.microForcing s g) i) X) * hκ
  -- regrouping the multi-index sums
  have one_c : Continuous fun _ : Vel 3 => (1 : ℝ) := continuous_const
  have one_b : ∀ X : Vel 3, |(fun _ : Vel 3 => (1 : ℝ)) X| ≤ 1 := fun X => by simp
  have hswap : ∑ i, ∑ p ∈ miPairs (2 * n), (if p.1.abs = 2 * n ∧ p.2 = 0 then
      ((p.1.abs.factorial : ℝ) / p.1.fact) * ∫ X : Vel 3, bracket X ^ η * Wt.φ X ^ (4 * n) *
        dXL (lX p.1) (FMAux.wc W i) X * dXL (lX p.1) (FMAux.wc (B'.microForcing s g) i) X
      else 0) = ∑ p ∈ miPairs (2 * n), (if p.1.abs = 2 * n ∧ p.2 = 0 then
      ((p.1.abs.factorial : ℝ) / p.1.fact) * ∫ X : Vel 3, bracket X ^ η * ∑ i, aC Wt W p.1 i X *
        (Wt.φ X ^ p.1.abs * dXL (lX p.1) (FMAux.wc (B'.microForcing s g) i) X) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ =>
        (intP' Wt (hwc i) (hwm i) (lX p.1) (lX p.1) (N := 4 * n)
          (by rw [length_lX, hp.1]; ring) one_c one_b).congr
          (Filter.Eventually.of_forall fun X => by simp only [mul_one])]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
      simp only [Finset.mul_sum, aC, hp.1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show 4 * n = 2 * n + 2 * n by ring, pow_add]; ring
    · simp
  have hdiff : (∑ p ∈ miPairs (2 * n), (if p.1.abs = 2 * n ∧ p.2 = 0 then
      ((p.1.abs.factorial : ℝ) / p.1.fact) * ∫ X : Vel 3, bracket X ^ η * ∑ i, aC Wt W p.1 i X *
        (Wt.φ X ^ p.1.abs * dXL (lX p.1) (FMAux.wc (B'.microForcing s g) i) X) else 0)) -
      B'.crossTop Wt s (2 * n) η (B'.FM s W) g =
      ∑ p ∈ miPairs (2 * n), (if p.1.abs = 2 * n ∧ p.2 = 0 then
        ((p.1.abs.factorial : ℝ) / p.1.fact) * ((∫ X : Vel 3, bracket X ^ η * ∑ i, aC Wt W p.1 i X *
          (Wt.φ X ^ p.1.abs * dXL (lX p.1) (FMAux.wc (B'.microForcing s g) i) X)) -
          ∫ X : Vel 3, bracket X ^ η * ∫ V, freeTransport (B'.Dab Wt s p.1 0 (B'.FM s W)) X V *
            B'.Dab Wt s p.1 0 g X V) else 0) := by
    unfold crossTop
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> ring
  set L : Fin 5 → ℝ := fun i => ∫ X, bracket X ^ η * Wt.φ X ^ (4 * n) * lapIter n (FMAux.wc W i) X *
    lapIter n (FMAux.wc (B'.microForcing s g) i) X with hL
  set LP : Fin 5 → ℝ := fun i => ∑ p ∈ miPairs (2 * n), (if p.1.abs = 2 * n ∧ p.2 = 0 then
      ((p.1.abs.factorial : ℝ) / p.1.fact) * ∫ X : Vel 3, bracket X ^ η * Wt.φ X ^ (4 * n) *
        dXL (lX p.1) (FMAux.wc W i) X * dXL (lX p.1) (FMAux.wc (B'.microForcing s g) i) X
      else 0) with hLP
  have e : kappa * XnInner Wt (2 * n) η 0 W (B'.microForcing s g) -
      B'.crossTop Wt s (2 * n) η (B'.FM s W) g = ∑ i, (L i - LP i) +
      ∑ p ∈ miPairs (2 * n), (if p.1.abs = 2 * n ∧ p.2 = 0 then
        ((p.1.abs.factorial : ℝ) / p.1.fact) * ((∫ X : Vel 3, bracket X ^ η * ∑ i, aC Wt W p.1 i X *
          (Wt.φ X ^ p.1.abs * dXL (lX p.1) (FMAux.wc (B'.microForcing s g) i) X)) -
          ∫ X : Vel 3, bracket X ^ η * ∫ V, freeTransport (B'.Dab Wt s p.1 0 (B'.FM s W)) X V *
            B'.Dab Wt s p.1 0 g X V) else 0) := by
    rw [hX, ← hdiff, Finset.sum_sub_distrib]
    simp only [L, LP]
    rw [hswap]; ring
  rw [e]
  have b1 : |∑ i, (L i - LP i)| ≤ 5 * (CM * (√Kd * J)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |L i - LP i| ≤ ∑ _i : Fin 5, CM * (√Kd * J) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact (hCM _ _ (hwc i) (hwm i)).trans (mul_le_mul_of_nonneg_left (hJf i) hCM0)
      _ = _ := by simp
  have b2 : |∑ p ∈ miPairs (2 * n), (if p.1.abs = 2 * n ∧ p.2 = 0 then
        ((p.1.abs.factorial : ℝ) / p.1.fact) * ((∫ X : Vel 3, bracket X ^ η * ∑ i, aC Wt W p.1 i X *
          (Wt.φ X ^ p.1.abs * dXL (lX p.1) (FMAux.wc (B'.microForcing s g) i) X)) -
          ∫ X : Vel 3, bracket X ^ η * ∫ V, freeTransport (B'.Dab Wt s p.1 0 (B'.FM s W)) X V *
            B'.Dab Wt s p.1 0 g X V) else 0)| ≤ SA * J := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hSAdef, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs with hp
    · have h := hCα p.1 B' hB' s hs W hW g hg hm
      rw [show Jl Q Wt B' s η p.1.abs W g = Jl Q Wt B' s η (2 * n) W g by rw [hp.1]] at h
      have hf1 : (1 : ℝ) ≤ p.1.fact := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 (by
          unfold MI.fact; exact Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _)
      have hc0 : 0 ≤ ((p.1.abs.factorial : ℝ) / p.1.fact) := by positivity
      have hc1 : ((p.1.abs.factorial : ℝ) / p.1.fact) ≤ (2 * n).factorial := by
        rw [hp.1, div_le_iff₀ (by linarith)]
        nlinarith [Nat.cast_nonneg (α := ℝ) (2 * n).factorial]
      rw [abs_mul, abs_of_nonneg hc0]
      calc ((p.1.abs.factorial : ℝ) / p.1.fact) * |(∫ X : Vel 3, bracket X ^ η *
            ∑ i, aC Wt W p.1 i X * (Wt.φ X ^ p.1.abs * dXL (lX p.1)
              (FMAux.wc (B'.microForcing s g) i) X)) -
            ∫ X : Vel 3, bracket X ^ η * ∫ V, freeTransport (B'.Dab Wt s p.1 0 (B'.FM s W)) X V *
              B'.Dab Wt s p.1 0 g X V|
          ≤ (2 * n).factorial * (Cα p.1 * J) :=
            mul_le_mul hc1 h (abs_nonneg _) (Nat.cast_nonneg _)
        _ = _ := by ring
    · simp only [abs_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCα0 _)) hJ0
  calc _ ≤ 5 * (CM * (√Kd * J)) + SA * J := (abs_add_le _ _).trans (add_le_add b1 b2)
    _ = (5 * (CM * √Kd) + SA) * J := by ring
    _ ≤ (5 * (CM * √Kd) + SA) * (√KW * √Cl * (XN * YL)) :=
        mul_le_mul_of_nonneg_left hJb (by positivity)
    _ = _ := by ring

end TopIBP

end Background

end KineticTheory.Implosion
