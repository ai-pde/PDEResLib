import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.Prop95Base

/-!
# Proposition 9.5, (9.66)–(9.68): generic lemmas on the `Xⁿ_η` norms

Part of `KineticTheory/Implosion/Bootstrap.lean`, used for the `E_{k+1,η̄}` inequality
`boot_bar_deriv_bs` (`Prop95Bar.lean`). BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang,
arXiv 2602.05981, §9.5.3.

* homogeneity of `Δᵐ`, `⟨·,·⟩_{X^{2m}_η}`, `‖·‖_{X^{2m}_η}` (`XnNorm_smul_bs`);
* definiteness of `‖·‖_{X^{2m}_η}` on macro-regular fields (`eq_zero_of_XnNorm_eq_zero_bs`);
* the zero-order part: `∫⟨X⟩^η|W|² ≤ ϖ⁻¹‖W‖²_{X^{2m}_η}` (`integral_sqW_le_bs`) and
  `‖W‖_{X⁰_η} ≲ ‖W‖_{X^{2m}_η}` (`XnNorm_zero_le_bs`);
* the even nestedness `‖W‖_{X^{2m}_η} ≲ ‖W‖_{X^{2(m+j)}_η}` (`XnNorm_even_le_bs`);
* on a finite-dimensional space every seminorm is bounded by a norm
  (`exists_le_mul_of_finiteDimensional_bs`), giving the bound of `K_k` in `X^{2k+2}_{η̄}`
  (`MacroStability.K_bar_bound_bs`, BCGJVY §9.5.3, the estimate of `I_{L,M,4}`).
-/

open MeasureTheory Real Set Finset Metric Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos contDiff_bracket_rpow)

/-! ### Homogeneity -/

/-- `Δᵏ` is homogeneous on smooth functions. -/
theorem lapIter_smul_bs {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Vel 3 → F}
    (hf : ContDiff ℝ ∞ f) (c : ℝ) (k : ℕ) : lapIter k (c • f) = c • lapIter k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Background.LapAux.lapIter_succ, Background.LapAux.lapIter_succ, ih]
    funext X
    exact InnerProductSpace.laplacian_smul c
      ((Background.LapAux.contDiff_lapIter hf k).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))

/-- `⟨cW, cW⟩_{X^{2m}_η} = c²⟨W, W⟩_{X^{2m}_η}` on smooth fields. -/
theorem XnInner_smul_bs (Wt : SpatialWeight) (m : ℕ) (η ϖ c : ℝ) {W : MacroField}
    (hW : ContDiff ℝ ∞ W) :
    XnInner Wt (2 * m) η ϖ (c • W) (c • W) = c ^ 2 * XnInner Wt (2 * m) η ϖ W W := by
  have hU : ContDiff ℝ ∞ (fun Y => (W Y).1) :=
    (ContinuousLinearMap.fst ℝ (Vel 3) (ℝ × ℝ)).contDiff.comp hW
  have hP : ContDiff ℝ ∞ (fun Y => (W Y).2.1) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (Vel 3) (ℝ × ℝ))).contDiff.comp hW
  have hB : ContDiff ℝ ∞ (fun Y => (W Y).2.2) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (Vel 3) (ℝ × ℝ))).contDiff.comp hW
  have eU : (fun Y => ((c • W) Y).1) = c • fun Y => (W Y).1 := rfl
  have eP : (fun Y => ((c • W) Y).2.1) = c • fun Y => (W Y).2.1 := rfl
  have eB : (fun Y => ((c • W) Y).2.2) = c • fun Y => (W Y).2.2 := rfl
  unfold XnInner
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [topPair, show Even (2 * m) from even_two_mul m, if_true, macroPair, id]
  rw [eU, eP, eB, lapIter_smul_bs hU, lapIter_smul_bs hP, lapIter_smul_bs hB]
  simp only [Pi.smul_apply, smul_eq_mul, inner_smul_left, inner_smul_right, Prod.smul_fst,
    Prod.smul_snd, RCLike.conj_to_real]
  ring

/-- `‖cW‖_{X^{2m}_η} = |c|‖W‖_{X^{2m}_η}` on smooth fields. -/
theorem XnNorm_smul_bs (Wt : SpatialWeight) (m : ℕ) (η ϖ c : ℝ) {W : MacroField}
    (hW : ContDiff ℝ ∞ W) :
    XnNorm Wt (2 * m) η ϖ (c • W) = |c| * XnNorm Wt (2 * m) η ϖ W := by
  rw [XnNorm, XnInner_smul_bs Wt m η ϖ c hW, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rfl

/-! ### The zero-order part of `X^{2m}_η` -/

/-- The pointwise `|W|² = ‖U‖² + P² + B²` is bounded by `macroPair id id W W`. -/
theorem sqW_le_macroPair_bs (W : MacroField) (X : Vel 3) :
    ‖(W X).1‖ ^ 2 + (W X).2.1 ^ 2 + (W X).2.2 ^ 2 ≤ macroPair id id W W X := by
  simp only [macroPair, id, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg (W X).2.2]

/-- **The zero-order part of `X^{2m}_η`**: `∫⟨X⟩^η|W|² ≤ ϖ⁻¹‖W‖²_{X^{2m}_η}` (with integrability)
on macro-regular fields, `ϖ > 0`. -/
theorem integral_sqW_le_bs (Wt : SpatialWeight) (m : ℕ) (η : ℝ) {ϖ : ℝ} (hϖ : 0 < ϖ)
    {W : MacroField} (hW : IsMacroRegular η W) :
    Integrable (fun X => bracket X ^ η * (‖(W X).1‖ ^ 2 + (W X).2.1 ^ 2 + (W X).2.2 ^ 2)) ∧
    ∫ X, bracket X ^ η * (‖(W X).1‖ ^ 2 + (W X).2.1 ^ 2 + (W X).2.2 ^ 2) ≤
      ϖ⁻¹ * XnInner Wt (2 * m) η ϖ W W := by
  have hI := integrable_xI_bs Wt m η hϖ.le hW
  have hpt : ∀ X : Vel 3, bracket X ^ η * (‖(W X).1‖ ^ 2 + (W X).2.1 ^ 2 + (W X).2.2 ^ 2) ≤
      ϖ⁻¹ * Background.CrossAux.xI Wt (2 * m) η ϖ W W X := by
    intro X
    have hj : 0 ≤ bracket X ^ η := Real.rpow_nonneg (bracket_pos X).le _
    have hφ : 0 ≤ Wt.φ X ^ (2 * (2 * m)) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    have ht : 0 ≤ topPair (2 * m) W W X := by
      simp only [topPair, show Even (2 * m) from even_two_mul m, if_true]
      exact macroPair_self_nonneg_bs _ _ _ _
    have hm := sqW_le_macroPair_bs W X
    simp only [Background.CrossAux.xI]
    rw [← mul_assoc, mul_comm ϖ⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hj
    rw [mul_add, ← mul_assoc ϖ⁻¹ ϖ, inv_mul_cancel₀ hϖ.ne', one_mul]
    nlinarith [mul_nonneg (inv_nonneg.2 hϖ.le) (mul_nonneg hφ ht)]
  have hnn : ∀ X : Vel 3, 0 ≤ bracket X ^ η * (‖(W X).1‖ ^ 2 + (W X).2.1 ^ 2 + (W X).2.2 ^ 2) :=
      fun X =>
    mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _) (by positivity)
  have hc : Continuous fun X => bracket X ^ η * (‖(W X).1‖ ^ 2 + (W X).2.1 ^ 2 + (W X).2.2 ^ 2) :=
    (contDiff_bracket_rpow η).continuous.mul (by
      have h := hW.1.continuous
      exact (((continuous_fst.comp h).norm.pow 2).add
        ((continuous_fst.comp (continuous_snd.comp h)).pow 2)).add
        ((continuous_snd.comp (continuous_snd.comp h)).pow 2))
  have hint : Integrable (fun X => bracket X ^ η * (‖(W X).1‖ ^ 2 + (W X).2.1 ^ 2 +
      (W X).2.2 ^ 2)) :=
    (hI.const_mul ϖ⁻¹).mono' hc.aestronglyMeasurable (Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn X)]; exact hpt X)
  refine ⟨hint, ?_⟩
  have e : XnInner Wt (2 * m) η ϖ W W = ∫ X, Background.CrossAux.xI Wt (2 * m) η ϖ W W X := rfl
  rw [e, ← integral_const_mul]
  exact integral_mono hint (hI.const_mul _) hpt

/-- `‖W‖_{X⁰_η} ≲ ‖W‖_{X^{2m}_η}` on macro-regular fields (`ϖ₀ ≥ 0`, `ϖ > 0`). -/
theorem XnNorm_zero_le_bs (Wt : SpatialWeight) (m : ℕ) (η : ℝ) {ϖ₀ ϖ : ℝ} (hϖ₀ : 0 ≤ ϖ₀)
    (hϖ : 0 < ϖ) {W : MacroField} (hW : IsMacroRegular η W) :
    XnNorm Wt 0 η ϖ₀ W ≤ √((1 + ϖ₀) * ϖ⁻¹) * XnNorm Wt (2 * m) η ϖ W := by
  obtain ⟨hint, hle⟩ := integral_sqW_le_bs Wt m η hϖ hW
  have h0 : XnInner Wt 0 η ϖ₀ W W = (1 + ϖ₀) * ∫ X, bracket X ^ η * macroPair id id W W X := by
    unfold XnInner
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    have e0 : topPair 0 W W X = macroPair id id W W X := by simp [topPair]; rfl
    simp only [e0, mul_zero, pow_zero, one_mul]
    ring
  have hm : ∫ X, bracket X ^ η * macroPair id id W W X ≤ ϖ⁻¹ * XnInner Wt (2 * m) η ϖ W W := by
    have hI := integrable_xI_bs Wt m η hϖ.le hW
    have hI0 := integrable_xI_bs Wt 0 η (le_refl (0 : ℝ)) hW
    have e : XnInner Wt (2 * m) η ϖ W W =
        ∫ X, Background.CrossAux.xI Wt (2 * m) η ϖ W W X := rfl
    rw [e, ← integral_const_mul]
    have hI0' : Integrable fun X => bracket X ^ η * macroPair id id W W X := by
      refine hI0.congr (Eventually.of_forall fun X => ?_)
      simp only [Background.CrossAux.xI, mul_zero, zero_mul, add_zero]
      have e0 : topPair 0 W W X = macroPair id id W W X := by simp [topPair]; rfl
      simp [e0]
    refine integral_mono hI0' (hI.const_mul _) fun X => ?_
    have hj : 0 ≤ bracket X ^ η := Real.rpow_nonneg (bracket_pos X).le _
    have hφ : 0 ≤ Wt.φ X ^ (2 * (2 * m)) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    have ht : 0 ≤ topPair (2 * m) W W X := by
      simp only [topPair, show Even (2 * m) from even_two_mul m, if_true]
      exact macroPair_self_nonneg_bs _ _ _ _
    simp only [Background.CrossAux.xI]
    rw [← mul_assoc, mul_comm ϖ⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hj
    rw [mul_add, ← mul_assoc ϖ⁻¹ ϖ, inv_mul_cancel₀ hϖ.ne', one_mul]
    nlinarith [mul_nonneg (inv_nonneg.2 hϖ.le) (mul_nonneg hφ ht)]
  rw [XnNorm, XnNorm, ← Real.sqrt_mul (by positivity), h0]
  refine Real.sqrt_le_sqrt ?_
  calc (1 + ϖ₀) * ∫ X, bracket X ^ η * macroPair id id W W X
      ≤ (1 + ϖ₀) * (ϖ⁻¹ * XnInner Wt (2 * m) η ϖ W W) :=
        mul_le_mul_of_nonneg_left hm (by linarith)
    _ = _ := by ring

/-- **Definiteness**: a macro-regular field with `‖W‖_{X^{2m}_η} = 0` (`ϖ > 0`) vanishes. -/
theorem eq_zero_of_XnNorm_eq_zero_bs (Wt : SpatialWeight) (m : ℕ) (η : ℝ) {ϖ : ℝ}
    (hϖ : 0 < ϖ) {W : MacroField} (hW : IsMacroRegular η W)
    (h0 : XnNorm Wt (2 * m) η ϖ W = 0) : W = 0 := by
  obtain ⟨hint, hle⟩ := integral_sqW_le_bs Wt m η hϖ hW
  have hX : XnInner Wt (2 * m) η ϖ W W ≤ 0 := Real.sqrt_eq_zero'.1 h0
  set f := fun X => bracket X ^ η * (‖(W X).1‖ ^ 2 + (W X).2.1 ^ 2 + (W X).2.2 ^ 2) with hf
  have hnn : ∀ X, 0 ≤ f X := fun X =>
    mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _) (by positivity)
  have hint0 : ∫ X, f X = 0 := by
    refine le_antisymm (hle.trans ?_) (integral_nonneg hnn)
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hϖ.le) hX
  have hae : f =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hnn hint).1 hint0
  have hc : Continuous f :=
    (contDiff_bracket_rpow η).continuous.mul (by
      have h := hW.1.continuous
      exact (((continuous_fst.comp h).norm.pow 2).add
        ((continuous_fst.comp (continuous_snd.comp h)).pow 2)).add
        ((continuous_snd.comp (continuous_snd.comp h)).pow 2))
  have hf0 : f = 0 := (Continuous.ae_eq_iff_eq volume hc continuous_const).1 hae
  funext X
  have hX0 : f X = 0 := congrFun hf0 X
  have hj : 0 < bracket X ^ η := Real.rpow_pos_of_pos (bracket_pos X) _
  have hs : ‖(W X).1‖ ^ 2 + (W X).2.1 ^ 2 + (W X).2.2 ^ 2 = 0 := by
    rcases mul_eq_zero.1 hX0 with h | h
    · exact absurd h hj.ne'
    · exact h
  have q1 := sq_nonneg ‖(W X).1‖
  have q2 := sq_nonneg (W X).2.1
  have q3 := sq_nonneg (W X).2.2
  have h1 : ‖(W X).1‖ ^ 2 = 0 := by linarith
  have h2 : (W X).2.1 ^ 2 = 0 := by linarith
  have h3 : (W X).2.2 ^ 2 = 0 := by linarith
  have hU : (W X).1 = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
  have hP : (W X).2.1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 h2
  have hB : (W X).2.2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 h3
  exact Prod.ext hU (Prod.ext hP hB)

/-! ### Even nestedness of the `X^{2m}_η` norms -/

/-- `φ^{2·2m}(Δᵐu)² ≤ 3ᵐ E_{2(m+j)}(u)` and `u² ≤ E_{2(m+j)}(u)`. -/
theorem even_top_le_En_bs (Wt : SpatialWeight) (m j : ℕ) {u : Vel 3 → ℝ}
    (hu : ContDiff ℝ ∞ u) (X : Vel 3) :
    Wt.φ X ^ (2 * (2 * m)) * lapIter m u X ^ 2 ≤
      3 ^ m * Background.FMAux.En Wt (2 * (m + j)) u X ∧
    u X ^ 2 ≤ Background.FMAux.En Wt (2 * (m + j)) u X := by
  have hφ : 0 ≤ Wt.φ X ^ (2 * (2 * m)) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have hG := Background.WEAux.G_lapIter_le hu m 0 X
  have hG0 : Background.WEAux.G 0 (lapIter m u) X = lapIter m u X ^ 2 := by
    simp [Background.WEAux.G, PhaseCalc.dXL]
  rw [hG0, zero_add] at hG
  have hterm : ∀ i ∈ Finset.range (2 * (m + j) + 1), 0 ≤ ∑ r : Fin i → Fin 3,
      (Wt.φ X ^ i * PhaseCalc.dXL (List.ofFn r) u X) ^ 2 := fun i _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hj : Wt.φ X ^ (2 * (2 * m)) * Background.WEAux.G (2 * m) u X ≤
      Background.FMAux.En Wt (2 * (m + j)) u X := by
    have e : Wt.φ X ^ (2 * (2 * m)) * Background.WEAux.G (2 * m) u X =
        ∑ r : Fin (2 * m) → Fin 3, (Wt.φ X ^ (2 * m) * PhaseCalc.dXL (List.ofFn r) u X) ^ 2 := by
      rw [Background.WEAux.G, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_pow, ← pow_mul, mul_comm (2 * m) 2]
    rw [e]
    exact Finset.single_le_sum (f := fun i => ∑ r : Fin i → Fin 3,
      (Wt.φ X ^ i * PhaseCalc.dXL (List.ofFn r) u X) ^ 2) hterm
      (Finset.mem_range.2 (by omega))
  refine ⟨?_, ?_⟩
  · calc Wt.φ X ^ (2 * (2 * m)) * lapIter m u X ^ 2
        ≤ Wt.φ X ^ (2 * (2 * m)) * (3 ^ m * Background.WEAux.G (2 * m) u X) :=
          mul_le_mul_of_nonneg_left hG hφ
      _ = 3 ^ m * (Wt.φ X ^ (2 * (2 * m)) * Background.WEAux.G (2 * m) u X) := by ring
      _ ≤ 3 ^ m * Background.FMAux.En Wt (2 * (m + j)) u X :=
          mul_le_mul_of_nonneg_left hj (by positivity)
  · have h0 := Finset.single_le_sum (f := fun i => ∑ r : Fin i → Fin 3,
      (Wt.φ X ^ i * PhaseCalc.dXL (List.ofFn r) u X) ^ 2) hterm
      (Finset.mem_range.2 (show 0 < 2 * (m + j) + 1 by omega))
    have e : ∑ r : Fin 0 → Fin 3, (Wt.φ X ^ 0 * PhaseCalc.dXL (List.ofFn r) u X) ^ 2 =
        u X ^ 2 := by
      simp [PhaseCalc.dXL]
    rw [e] at h0
    exact h0

/-- **Even nestedness** `‖W‖_{X^{2m}_η} ≲ ‖W‖_{X^{2(m+j)}_η}` on macro-regular fields
(`ϖ' > 0`), from the weighted elliptic estimate (`FMAux.weighted_elliptic`) applied to the
coordinates `cᵢ(W)` (as `XnNorm_odd_le_bs`). -/
theorem XnNorm_even_le_bs (Wt : SpatialWeight) (m j : ℕ) (η : ℝ) {ϖ ϖ' : ℝ} (hϖ : 0 ≤ ϖ)
    (hϖ' : 0 < ϖ') : ∃ C : ℝ, 0 ≤ C ∧ ∀ W, IsMacroRegular η W →
      XnNorm Wt (2 * m) η ϖ W ≤ C * XnNorm Wt (2 * (m + j)) η ϖ' W := by
  obtain ⟨K, hK0, hK⟩ := Background.FMAux.weighted_elliptic Wt (m + j) η
  set c1 : ℝ := 3 / 5 * (3 ^ m + ϖ) with hc1
  set c2 : ℝ := 5 / 3 * max 1 ϖ'⁻¹ with hc2
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2 := by positivity
  refine ⟨√(c1 * K * c2), Real.sqrt_nonneg _, fun W hW => ?_⟩
  set w : Fin 5 → Vel 3 → ℝ := fun i => Background.FMAux.wc W i with hw
  have hwc : ∀ i, ContDiff ℝ ∞ (w i) := fun i => Background.FMAux.contDiff_wc hW.1 i
  set J : Vel 3 → ℝ := fun X => bracket X ^ η with hJ
  have hJ0 : ∀ X, 0 ≤ J X := fun X => Real.rpow_nonneg (bracket_pos X).le _
  obtain ⟨h1n, h1i⟩ := Background.FMAux.integrand_facts Wt m η ϖ hϖ hW
  obtain ⟨h2n, h2i⟩ := Background.FMAux.integrand_facts Wt (m + j) η ϖ' hϖ'.le hW
  set I1 : Vel 3 → ℝ := fun X => bracket X ^ η * (Wt.φ X ^ (2 * (2 * m)) *
    topPair (2 * m) W W X + ϖ * macroPair id id W W X) with hI1
  set I2 : Vel 3 → ℝ := fun X => bracket X ^ η * (Wt.φ X ^ (2 * (2 * (m + j))) *
    topPair (2 * (m + j)) W W X + ϖ' * macroPair id id W W X) with hI2
  have hp1 : ∀ X, I1 X ≤ c1 * ∑ i, J X * Background.FMAux.En Wt (2 * (m + j)) (w i) X := by
    intro X
    have e1 := Background.FMAux.topPair_eq hW.1 m X
    have e2 := Background.FMAux.macroPair_eq W X
    simp only [hI1, e1, e2]
    have hb := fun i => even_top_le_En_bs Wt m j (hwc i) X
    have hE : ∀ i, 0 ≤ Background.FMAux.En Wt (2 * (m + j)) (w i) X := fun i =>
      Background.FMAux.En_nonneg _ _ _ _
    have hs1 : Wt.φ X ^ (2 * (2 * m)) * (3 / 5 * ∑ i,
        lapIter m (Background.FMAux.wc W i) X ^ 2) ≤
        3 / 5 * (3 ^ m * ∑ i, Background.FMAux.En Wt (2 * (m + j)) (w i) X) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := (hb i).1
      nlinarith
    have hs2 : ϖ * (3 / 5 * ∑ i, Background.FMAux.wc W i X ^ 2) ≤
        3 / 5 * (ϖ * ∑ i, Background.FMAux.En Wt (2 * (m + j)) (w i) X) := by
      have : ∑ i, Background.FMAux.wc W i X ^ 2 ≤ ∑ i, Background.FMAux.En Wt (2 * (m + j))
          (w i) X := Finset.sum_le_sum fun i _ => (hb i).2
      nlinarith
    have hsum : 0 ≤ ∑ i, Background.FMAux.En Wt (2 * (m + j)) (w i) X :=
      Finset.sum_nonneg fun i _ => hE i
    rw [← Finset.mul_sum]
    have := hJ0 X
    simp only [hJ] at this ⊢
    have h := mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) this
    rw [hc1]
    set S := ∑ i, Background.FMAux.En Wt (2 * (m + j)) (w i) X
    linarith [h, show bracket X ^ η * (3 / 5 * (3 ^ m * S) + 3 / 5 * (ϖ * S)) =
      3 / 5 * (3 ^ m + ϖ) * (bracket X ^ η * S) by ring]
  have hp2 : ∀ X, ∑ i, J X * (Wt.φ X ^ (2 * (2 * (m + j))) * lapIter (m + j) (w i) X ^ 2 +
      w i X ^ 2) ≤ c2 * I2 X := by
    intro X
    have e1 := Background.FMAux.topPair_eq hW.1 (m + j) X
    have e2 := Background.FMAux.macroPair_eq W X
    simp only [hI2, e1, e2]
    have hφ : 0 ≤ Wt.φ X ^ (2 * (2 * (m + j))) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    set A := ∑ i, Background.FMAux.wc W i X ^ 2
    set T := ∑ i, lapIter (m + j) (Background.FMAux.wc W i) X ^ 2
    have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hl : ∑ i, J X * (Wt.φ X ^ (2 * (2 * (m + j))) * lapIter (m + j) (w i) X ^ 2 +
        w i X ^ 2) = J X * (Wt.φ X ^ (2 * (2 * (m + j))) * T + A) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hl]
    have hm1 : (1 : ℝ) ≤ max 1 ϖ'⁻¹ := le_max_left _ _
    have hm2 : ϖ'⁻¹ ≤ max 1 ϖ'⁻¹ := le_max_right _ _
    have hA' : A ≤ max 1 ϖ'⁻¹ * (ϖ' * A) := by
      have : ϖ'⁻¹ * (ϖ' * A) = A := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right hm2 (mul_nonneg hϖ'.le hA)]
    have hT' : Wt.φ X ^ (2 * (2 * (m + j))) * T ≤
        max 1 ϖ'⁻¹ * (Wt.φ X ^ (2 * (2 * (m + j))) * T) := by
      nlinarith [mul_nonneg hφ hT]
    have hJX := hJ0 X
    simp only [hJ] at hJX ⊢
    rw [hc2]
    have key : Wt.φ X ^ (2 * (2 * (m + j))) * T + A ≤
        5 / 3 * max 1 ϖ'⁻¹ * (Wt.φ X ^ (2 * (2 * (m + j))) * (3 / 5 * T) +
          ϖ' * (3 / 5 * A)) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left key hJX]
  have hX1 : XnInner Wt (2 * m) η ϖ W W = ∫ X, I1 X := rfl
  have hX2 : XnInner Wt (2 * (m + j)) η ϖ' W W = ∫ X, I2 X := rfl
  have hI10 : 0 ≤ ∫ X, I1 X := integral_nonneg h1n
  have hI20 : 0 ≤ ∫ X, I2 X := integral_nonneg h2n
  have hmeas : ∀ i, Measurable fun X => ENNReal.ofReal (J X *
      Background.FMAux.En Wt (2 * (m + j)) (w i) X) := fun i =>
    (((contDiff_bracket_rpow η).continuous.mul
      (Background.FMAux.continuous_En Wt _ (hwc i))).measurable).ennreal_ofReal
  have hmeas2 : ∀ i, Measurable fun X => ENNReal.ofReal (J X *
      (Wt.φ X ^ (2 * (2 * (m + j))) * lapIter (m + j) (w i) X ^ 2 + w i X ^ 2)) := fun i =>
    (((contDiff_bracket_rpow η).continuous.mul
      (((Wt.contDiff.continuous.pow _).mul ((Background.LapAux.contDiff_lapIter (hwc i)
        (m + j)).continuous.pow 2)).add ((hwc i).continuous.pow 2))).measurable).ennreal_ofReal
  have key : ENNReal.ofReal (∫ X, I1 X) ≤ ENNReal.ofReal (c1 * K * c2) *
      ENNReal.ofReal (∫ X, I2 X) := by
    rw [ofReal_integral_eq_lintegral_ofReal h1i (Eventually.of_forall h1n),
      ofReal_integral_eq_lintegral_ofReal h2i (Eventually.of_forall h2n)]
    calc ∫⁻ X, ENNReal.ofReal (I1 X)
        ≤ ∫⁻ X, ENNReal.ofReal c1 * ∑ i, ENNReal.ofReal (J X *
            Background.FMAux.En Wt (2 * (m + j)) (w i) X) := by
          refine lintegral_mono fun X => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hJ0 X)
            (Background.FMAux.En_nonneg _ _ _ _)), ← ENNReal.ofReal_mul hc10]
          exact ENNReal.ofReal_le_ofReal (hp1 X)
      _ = ENNReal.ofReal c1 * ∑ i, ∫⁻ X, ENNReal.ofReal (J X *
            Background.FMAux.En Wt (2 * (m + j)) (w i) X) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _
            fun i _ => hmeas i]
      _ ≤ ENNReal.ofReal c1 * ∑ i, ENNReal.ofReal K * ∫⁻ X, ENNReal.ofReal (J X *
            (Wt.φ X ^ (2 * (2 * (m + j))) * lapIter (m + j) (w i) X ^ 2 + w i X ^ 2)) := by
          gcongr with i
          exact hK (w i) (hwc i)
      _ = ENNReal.ofReal (c1 * K) * ∫⁻ X, ∑ i, ENNReal.ofReal (J X *
            (Wt.φ X ^ (2 * (2 * (m + j))) * lapIter (m + j) (w i) X ^ 2 + w i X ^ 2)) := by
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
  have hN1 : XnNorm Wt (2 * m) η ϖ W = √(∫ X, I1 X) := by rw [XnNorm, hX1]
  have hN2 : XnNorm Wt (2 * (m + j)) η ϖ' W = √(∫ X, I2 X) := by rw [XnNorm, hX2]
  rw [hN1, hN2, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt key

/-! ### Seminorms on a finite-dimensional space -/

/-- **On a finite-dimensional subspace every seminorm is bounded by a norm**: `p`, `q`
subadditive and absolutely homogeneous on `V`, `q` definite on `V`. (Norm equivalence via a basis
`b`: `p(Σ yᵢbᵢ) ≤ (Σ p(bᵢ))‖y‖_∞`, and `y ↦ q(Σ yᵢbᵢ)` is Lipschitz, positive on the compact unit
sphere of `ℝⁿ`.) -/
theorem exists_le_mul_of_finiteDimensional_bs {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (p q : E → ℝ)
    (hp_add : ∀ x ∈ V, ∀ y ∈ V, p (x + y) ≤ p x + p y)
    (hp_smul : ∀ (c : ℝ), ∀ x ∈ V, p (c • x) = |c| * p x)
    (hq_add : ∀ x ∈ V, ∀ y ∈ V, q (x + y) ≤ q x + q y)
    (hq_smul : ∀ (c : ℝ), ∀ x ∈ V, q (c • x) = |c| * q x)
    (hq_pos : ∀ x ∈ V, q x = 0 → x = 0) :
    ∃ C : ℝ, ∀ x ∈ V, p x ≤ C * q x := by
  -- generic facts on subadditive, homogeneous functions
  have hzero : ∀ r : E → ℝ, (∀ (c : ℝ), ∀ x ∈ V, r (c • x) = |c| * r x) → r 0 = 0 := by
    intro r hr
    have := hr 0 0 V.zero_mem
    simpa using this
  have hnn : ∀ r : E → ℝ, (∀ x ∈ V, ∀ y ∈ V, r (x + y) ≤ r x + r y) →
      (∀ (c : ℝ), ∀ x ∈ V, r (c • x) = |c| * r x) → ∀ x ∈ V, 0 ≤ r x := by
    intro r ha hs x hx
    have h1 := ha x hx ((-1 : ℝ) • x) (V.smul_mem _ hx)
    rw [hs (-1) x hx, show x + (-1 : ℝ) • x = 0 by simp, hzero r hs] at h1
    simp at h1
    linarith
  have hsum : ∀ r : E → ℝ, (∀ x ∈ V, ∀ y ∈ V, r (x + y) ≤ r x + r y) →
      (∀ (c : ℝ), ∀ x ∈ V, r (c • x) = |c| * r x) → ∀ {ι : Type} (S : Finset ι) (z : ι → E),
      (∀ i, z i ∈ V) → r (∑ i ∈ S, z i) ≤ ∑ i ∈ S, r (z i) := by
    intro r ha hs ι S z hz
    classical
    induction S using Finset.induction_on with
    | empty => simp [hzero r hs]
    | insert a S ha' ih =>
      rw [Finset.sum_insert ha', Finset.sum_insert ha']
      exact (ha _ (hz a) _ (V.sum_mem fun i _ => hz i)).trans (by linarith)
  set n := Module.finrank ℝ V
  set b : Module.Basis (Fin n) ℝ V := Module.finBasis ℝ V
  set φ : (Fin n → ℝ) → E := fun y => ∑ i, y i • (b i : E) with hφ
  have hφV : ∀ y, φ y ∈ V := fun y => V.sum_mem fun i _ => V.smul_mem _ (b i).2
  have hφadd : ∀ y z, φ (y + z) = φ y + φ z := fun y z => by
    simp only [hφ, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hφsmul : ∀ (c : ℝ) y, φ (c • y) = c • φ y := fun c y => by
    simp only [hφ, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]
  -- upper bounds
  have hup : ∀ r : E → ℝ, (∀ x ∈ V, ∀ y ∈ V, r (x + y) ≤ r x + r y) →
      (∀ (c : ℝ), ∀ x ∈ V, r (c • x) = |c| * r x) →
      ∀ y, r (φ y) ≤ (∑ i, r (b i)) * ‖y‖ := by
    intro r ha hs y
    refine (hsum r ha hs Finset.univ _ fun i => V.smul_mem _ (b i).2).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hs _ _ (b i).2, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hnn r ha hs _ (b i).2)
    exact (Real.norm_eq_abs (y i)).symm ▸ norm_le_pi_norm y i
  set Aq := ∑ i, q (b i)
  have hAq : ∀ y, q (φ y) ≤ Aq * ‖y‖ := hup q hq_add hq_smul
  -- `g = q ∘ φ` is Lipschitz
  have hlip : ∀ y z, q (φ y) - q (φ z) ≤ Aq * ‖y - z‖ := by
    intro y z
    have e : φ y = φ (y - z) + φ z := by rw [← hφadd, sub_add_cancel]
    have := hq_add _ (hφV (y - z)) _ (hφV z)
    rw [← e] at this
    linarith [hAq (y - z)]
  have hcont : Continuous fun y => q (φ y) := by
    have hA0 : 0 ≤ Aq := Finset.sum_nonneg fun i _ => hnn q hq_add hq_smul _ (b i).2
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Aq) fun y z => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hA0, abs_le]
    constructor
    · have := hlip z y
      rw [norm_sub_rev] at this
      linarith
    · exact hlip y z
  -- `q ∘ φ ≥ m ‖·‖`
  have hpos : ∀ y, φ y = 0 → y = 0 := by
    intro y hy
    have h0 : ∑ i, y i • b i = 0 := by
      apply Subtype.ext
      simpa [hφ, Submodule.coe_sum] using hy
    exact (Fintype.linearIndependent_iff.1 b.linearIndependent y h0) |> funext
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ y, m * ‖y‖ ≤ q (φ y) := by
    rcases (sphere (0 : Fin n → ℝ) 1).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun y => ?_⟩
      by_cases hy : y = 0
      · rw [hy, norm_zero, mul_zero]; exact hnn q hq_add hq_smul _ (hφV 0)
      · exfalso
        have : ‖y‖⁻¹ • y ∈ sphere (0 : Fin n → ℝ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
        rw [he] at this
        exact this
    · obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hne
        hcont.continuousOn
      have hy₀1 : ‖y₀‖ = 1 := mem_sphere_zero_iff_norm.1 hy₀
      have hm0 : 0 < q (φ y₀) := by
        rcases (hnn q hq_add hq_smul _ (hφV y₀)).eq_or_lt with h | h
        · exfalso
          have := hpos y₀ (hq_pos _ (hφV y₀) h.symm)
          rw [this, norm_zero] at hy₀1
          exact zero_ne_one hy₀1
        · exact h
      refine ⟨q (φ y₀), hm0, fun y => ?_⟩
      by_cases hy : y = 0
      · rw [hy, norm_zero, mul_zero]; exact hnn q hq_add hq_smul _ (hφV 0)
      · have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
        have hu : ‖y‖⁻¹ • y ∈ sphere (0 : Fin n → ℝ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
        have h1 := hmin hu
        simp only [Set.mem_setOf_eq] at h1
        have e : q (φ y) = ‖y‖ * q (φ (‖y‖⁻¹ • y)) := by
          rw [hφsmul, hq_smul _ _ (hφV y), abs_inv, abs_norm, ← mul_assoc,
            mul_inv_cancel₀ hn.ne', one_mul]
        rw [e, mul_comm]
        exact mul_le_mul_of_nonneg_left h1 hn.le
  -- conclusion
  refine ⟨(∑ i, p (b i)) / m, fun x hx => ?_⟩
  have hx' : x = φ (b.equivFun ⟨x, hx⟩) := by
    have := b.sum_equivFun ⟨x, hx⟩
    have h2 := congrArg Subtype.val this
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    exact h2.symm
  rw [hx']
  set y := b.equivFun ⟨x, hx⟩
  have hAp0 : 0 ≤ ∑ i, p (b i) := Finset.sum_nonneg fun i _ => hnn p hp_add hp_smul _ (b i).2
  calc p (φ y) ≤ (∑ i, p (b i)) * ‖y‖ := hup p hp_add hp_smul y
    _ = (∑ i, p (b i)) / m * (m * ‖y‖) := by field_simp
    _ ≤ (∑ i, p (b i)) / m * q (φ y) := mul_le_mul_of_nonneg_left (hm y) (by positivity)

/-! ### The compact part `K_k` in `X^{2k+2}_{η̄}` -/

namespace MacroStability

variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}

/-- **`K_k` is bounded `X⁰_{η_} → X^{2k+2}_{η̄}`** on macro-regular fields (BCGJVY §9.5.3, the
estimate of `I_{L,M,4}`; the paper uses `supp K_k f ⊂ B(0, 4R_η)`, Prop. 4.6 (a)). Here: on the
finite-dimensional range of `K_k` (`K_finiteRank`), whose elements are regular
(`K_regular`), the seminorm `‖·‖_{X^{2k+2}_{η̄}}` is bounded by the norm `‖·‖_{X^{2k+6}_{η_}}`
(`exists_le_mul_of_finiteDimensional_bs`), and `‖K_k f‖_{X^{2k+6}_{η_}} ≲ ‖f‖_{X⁰_{η_}}`
(`K_bound`). -/
theorem K_bar_bound_bs (H : MacroStability B Q Wt P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f, IsMacroRegular (etaBar B.r) f →
      H.X (2 * P.k + 2) (etaBar B.r) (H.K f) ≤ C * H.X 0 P.etaLow f := by
  obtain ⟨CK, hCK⟩ := H.K_bound
  haveI := H.K_finiteRank
  have hreg : ∀ x ∈ LinearMap.range H.K, IsMacroRegular (etaBar B.r) x := by
    rintro x ⟨f, rfl⟩; exact (H.K_regular f).1
  have hηl := etaLow_le_etaBar_bs P
  have hregl : ∀ x ∈ LinearMap.range H.K, IsMacroRegular P.etaLow x := fun x hx =>
    isMacroRegular_mono_bs hηl (hreg x hx)
  have e2 : 2 * (P.k + 1) = 2 * P.k + 2 := by ring
  have e6 : 2 * (P.k + 3) = 2 * P.k + 6 := by ring
  obtain ⟨C, hC⟩ := exists_le_mul_of_finiteDimensional_bs (LinearMap.range H.K)
    (fun x => XnNorm Wt (2 * P.k + 2) (etaBar B.r) (H.ϖ (2 * P.k + 2) (etaBar B.r)) x)
    (fun x => XnNorm Wt (2 * P.k + 6) P.etaLow (H.ϖ (2 * P.k + 6) P.etaLow) x)
    (fun x hx y hy => by
      have := XnNorm_add_le_bs Wt (P.k + 1) (etaBar B.r) (H.ϖ_pos (2 * P.k + 2) (etaBar B.r)).le
        (hreg x hx) (hreg y hy)
      rwa [e2] at this)
    (fun c x hx => by
      have := XnNorm_smul_bs Wt (P.k + 1) (etaBar B.r) (H.ϖ (2 * P.k + 2) (etaBar B.r)) c
        (hreg x hx).1
      rwa [e2] at this)
    (fun x hx y hy => by
      have := XnNorm_add_le_bs Wt (P.k + 3) P.etaLow (H.ϖ_pos (2 * P.k + 6) P.etaLow).le
        (hregl x hx) (hregl y hy)
      rwa [e6] at this)
    (fun c x hx => by
      have := XnNorm_smul_bs Wt (P.k + 3) P.etaLow (H.ϖ (2 * P.k + 6) P.etaLow) c (hreg x hx).1
      rwa [e6] at this)
    (fun x hx h0 => by
      rw [← e6] at h0
      exact eq_zero_of_XnNorm_eq_zero_bs Wt (P.k + 3) P.etaLow (H.ϖ_pos _ _) (hregl x hx) h0)
  refine ⟨max C 0 * |CK|, by positivity, fun f hf => ?_⟩
  have h1 := hC (H.K f) ⟨f, rfl⟩
  have h2 := hCK f hf
  have hq0 : 0 ≤ XnNorm Wt (2 * P.k + 6) P.etaLow (H.ϖ (2 * P.k + 6) P.etaLow) (H.K f) :=
    Real.sqrt_nonneg _
  have hx0 : 0 ≤ XnNorm Wt 0 P.etaLow (H.ϖ 0 P.etaLow) f := Real.sqrt_nonneg _
  calc H.X (2 * P.k + 2) (etaBar B.r) (H.K f)
      ≤ C * XnNorm Wt (2 * P.k + 6) P.etaLow (H.ϖ (2 * P.k + 6) P.etaLow) (H.K f) := h1
    _ ≤ max C 0 * XnNorm Wt (2 * P.k + 6) P.etaLow (H.ϖ (2 * P.k + 6) P.etaLow) (H.K f) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hq0
    _ ≤ max C 0 * (|CK| * XnNorm Wt 0 P.etaLow (H.ϖ 0 P.etaLow) f) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hx0))
          (le_max_right _ _)
    _ = _ := by rw [mul_assoc]; rfl

end MacroStability

end KineticTheory.Implosion
