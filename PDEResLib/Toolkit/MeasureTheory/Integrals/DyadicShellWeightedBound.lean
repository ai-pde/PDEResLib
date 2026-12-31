import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Dyadic shell summation of a local `L²`-type bound against the weight `(1 + |y|/a)^{-2s}`

A recurring step in local smoothing / restriction arguments (e.g. the Agmon–Hörmander estimate
feeding the Kato smoothing estimate): if a nonnegative function `F` on a normed space satisfies the
**local bound** `∫_{|y|<R} F ≤ A·R` for every `R > 0`, then for `s > 1/2` and `a > 0` the weighted
integral is controlled by decomposing space into the ball `|y| < a` and the dyadic shells
`2^{k-1}a ≤ |y| < 2^k a` (`k ≥ 1`), on which `(1 + |y|/a)^{-2s} ≤ 2^{-2s(k-1)}`, and summing the
geometric series (convergent because `2s > 1`):

  `∫ (1 + |y|/a)^{-2s} F(y) dy ≤ C_s · A · a`,  `C_s = 2^{2s} / (1 − 2^{1−2s})`

(`DyadicShellBound.lintegral_weight_mul_le`, with `dyadicConst s = C_s`). The proof works with
lower (`ℝ≥0∞`) integrals, so no integrability hypothesis is needed and the conclusion contains the
finiteness statement. Via the scaling `y = a x` of an additive Haar measure
(`Measure.map_addHaar_smul`) this gives the **scaled weighted bound**

  `∫ (1 + |x|)^{-2s} F(a x) dx ≤ C_s · a^{1−d} · A`,  `d = dim E`

(`DyadicShellBound.lintegral_weight_mul_comp_smul_le`), which is the form used in the smoothing
argument (there `F = |ℰg|²` and `A = C_n ‖g‖²_{L²(𝕊^{d−1})}`).
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace DyadicShellBound

/-- The dyadic constant `C_s = 2^{2s} / (1 − 2^{1−2s})` (finite for `s > 1/2`). -/
noncomputable def dyadicConst (s : ℝ) : ℝ := 2 ^ (2 * s) / (1 - 2 ^ (1 - 2 * s))

/-- The coefficient `c_k = 2^{2s} · 2^{-2sk} = 2^{-2s(k-1)}` dominating `(1 + |y|/a)^{-2s}` on the
`k`-th dyadic shell. -/
noncomputable def coef (s : ℝ) (k : ℕ) : ℝ := 2 ^ (2 * s) * (2 ^ (-(2 * s))) ^ k

/-- For `s > 1/2` the ratio `2^{1-2s}` is less than `1`. -/
lemma two_rpow_one_sub_lt_one {s : ℝ} (hs : 1 / 2 < s) : (2 : ℝ) ^ (1 - 2 * s) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)

/-- The ratio `2^{1-2s}` is nonnegative. -/
lemma two_rpow_one_sub_nonneg (s : ℝ) : 0 ≤ (2 : ℝ) ^ (1 - 2 * s) :=
  (Real.rpow_pos_of_pos two_pos _).le

/-- The constant of the dyadic sum is positive for `s > 1/2`. -/
lemma dyadicConst_pos {s : ℝ} (hs : 1 / 2 < s) : 0 < dyadicConst s :=
  div_pos (Real.rpow_pos_of_pos two_pos _) (by linarith [two_rpow_one_sub_lt_one hs])

/-- The coefficients of the dyadic shells are nonnegative. -/
lemma coef_nonneg (s : ℝ) (k : ℕ) : 0 ≤ coef s k :=
  mul_nonneg (Real.rpow_pos_of_pos two_pos _).le (pow_nonneg (Real.rpow_pos_of_pos two_pos _).le _)

/-- The coefficient of the first shell is at least `1`. -/
lemma one_le_coef_zero {s : ℝ} (hs : 0 ≤ s) : 1 ≤ coef s 0 := by
  unfold coef; rw [pow_zero, mul_one]
  exact Real.one_le_rpow one_le_two (by linarith)

/-- `(2^m)^{-2s} = c_{m+1}`. -/
lemma pow_rpow_neg_eq_coef (s : ℝ) (m : ℕ) :
    ((2 : ℝ) ^ m) ^ (-(2 * s)) = coef s (m + 1) := by
  unfold coef
  rw [pow_succ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    mul_comm (m : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have h : (2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (-(2 * s)) = 1 := by
    rw [← Real.rpow_add two_pos]; simp
  calc ((2 : ℝ) ^ (-(2 * s))) ^ m = 1 * ((2 : ℝ) ^ (-(2 * s))) ^ m := by ring
    _ = 2 ^ (2 * s) * (((2 : ℝ) ^ (-(2 * s))) ^ m * 2 ^ (-(2 * s))) := by rw [← h]; ring

/-- `c_k · 2^k a = (2^{2s} a) · (2^{1−2s})^k`. -/
lemma coef_mul_pow (s a : ℝ) (k : ℕ) :
    coef s k * (2 ^ k * a) = (2 ^ (2 * s) * a) * ((2 : ℝ) ^ (1 - 2 * s)) ^ k := by
  unfold coef
  have h : (2 : ℝ) ^ (1 - 2 * s) = 2 * 2 ^ (-(2 * s)) := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
  rw [h, mul_pow]; ring

section Weight

variable {E : Type*} [NormedAddCommGroup E]

/-- Every `y` lies in some dyadic ball `|y| < 2^k a`. -/
lemma exists_norm_lt_pow_mul {a : ℝ} (ha : 0 < a) (y : E) : ∃ k : ℕ, ‖y‖ < 2 ^ k * a := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖y‖ / a) (one_lt_two (α := ℝ))
  exact ⟨k, by rwa [div_lt_iff₀ ha] at hk⟩

/-- **Pointwise dyadic domination.** For every `y` there is `k` with `|y| < 2^k a` and
`(1 + |y|/a)^{-2s} ≤ c_k`. -/
lemma exists_weight_le_coef {s a : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (y : E) :
    ∃ k : ℕ, ‖y‖ < 2 ^ k * a ∧ (1 + ‖y‖ / a) ^ (-(2 * s)) ≤ coef s k := by
  classical
  have hex := exists_norm_lt_pow_mul ha y
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h0 | hsucc
  · rw [h0]
    refine le_trans (Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith)) (one_le_coef_zero hs)
    have : 0 ≤ ‖y‖ / a := div_nonneg (norm_nonneg _) ha.le
    linarith
  · set m := (Nat.find hex).pred with hm
    rw [hsucc, ← pow_rpow_neg_eq_coef]
    have hmin : 2 ^ m * a ≤ ‖y‖ :=
      not_lt.mp (Nat.find_min hex (by rw [hsucc]; exact Nat.lt_succ_self m))
    have h1 : (2 : ℝ) ^ m ≤ 1 + ‖y‖ / a := by
      have : (2 : ℝ) ^ m ≤ ‖y‖ / a := by rw [le_div_iff₀ ha]; exact hmin
      linarith
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)

/-- Pointwise domination of the weighted integrand by the dyadic series of ball indicators. -/
lemma weight_mul_le_tsum {s a : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (F : E → ℝ≥0∞) (y : E) :
    ENNReal.ofReal ((1 + ‖y‖ / a) ^ (-(2 * s))) * F y ≤
      ∑' k : ℕ, ENNReal.ofReal (coef s k) * (ball (0 : E) (2 ^ k * a)).indicator F y := by
  obtain ⟨k, hk, hle⟩ := exists_weight_le_coef hs ha y
  refine le_trans ?_ (le_tsum _ k)
  have hy : y ∈ ball (0 : E) (2 ^ k * a) := by rwa [mem_ball_zero_iff]
  rw [indicator_of_mem hy]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl

/-- The geometric series `∑ c_k · 2^k a = C_s · a` in `ℝ≥0∞`. -/
lemma tsum_coef_mul_pow {s : ℝ} (hs : 1 / 2 < s) {a : ℝ} (ha : 0 ≤ a) :
    ∑' k : ℕ, ENNReal.ofReal (coef s k * (2 ^ k * a)) = ENNReal.ofReal (dyadicConst s * a) := by
  have hr0 := two_rpow_one_sub_nonneg s
  have hr1 := two_rpow_one_sub_lt_one hs
  have h2s : 0 ≤ (2 : ℝ) ^ (2 * s) * a := mul_nonneg (Real.rpow_pos_of_pos two_pos _).le ha
  calc ∑' k : ℕ, ENNReal.ofReal (coef s k * (2 ^ k * a))
      = ∑' k : ℕ, ENNReal.ofReal (2 ^ (2 * s) * a) *
      (ENNReal.ofReal ((2 : ℝ) ^ (1 - 2 * s))) ^ k := by
        refine tsum_congr fun k ↦ ?_
        rw [coef_mul_pow, ENNReal.ofReal_mul h2s, ENNReal.ofReal_pow hr0]
    _ = ENNReal.ofReal (2 ^ (2 * s) * a) * (1 - ENNReal.ofReal ((2 : ℝ) ^ (1 - 2 * s)))⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ = ENNReal.ofReal (dyadicConst s * a) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr0,
          ← ENNReal.ofReal_inv_of_pos (by linarith),
          ← ENNReal.ofReal_mul h2s]
        congr 1
        unfold dyadicConst; ring

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}

/-- **Dyadic shell bound.** If `∫_{|y|<R} F ≤ A·R` for all `R > 0`, then for `s > 1/2`, `a > 0`,
`∫ (1 + |y|/a)^{-2s} F(y) dμ ≤ C_s · a · A` with `C_s = dyadicConst s`. -/
theorem lintegral_weight_mul_le {F : E → ℝ≥0∞} (hF : AEMeasurable F μ) {A : ℝ≥0∞} {s a : ℝ}
    (hs : 1 / 2 < s) (ha : 0 < a)
    (hball : ∀ R : ℝ, 0 < R → ∫⁻ y in ball (0 : E) R, F y ∂μ ≤ A * ENNReal.ofReal R) :
    ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖ / a) ^ (-(2 * s))) * F y ∂μ ≤
      ENNReal.ofReal (dyadicConst s * a) * A := by
  have hs0 : 0 ≤ s := by linarith
  calc ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖ / a) ^ (-(2 * s))) * F y ∂μ
      ≤ ∫⁻ y, ∑' k : ℕ, ENNReal.ofReal (coef s k) * (ball (0 : E) (2 ^ k * a)).indicator F y ∂μ :=
        lintegral_mono fun y ↦ weight_mul_le_tsum hs0 ha F y
    _ = ∑' k : ℕ, ∫⁻ y, ENNReal.ofReal (coef s k) * (ball (0 : E) (2 ^ k * a)).indicator F y ∂μ :=
        lintegral_tsum fun k ↦ aemeasurable_const.mul (hF.indicator measurableSet_ball)
    _ = ∑' k : ℕ, ENNReal.ofReal (coef s k) * ∫⁻ y in ball (0 : E) (2 ^ k * a), F y ∂μ := by
        refine tsum_congr fun k ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_ball]
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (coef s k) * (A * ENNReal.ofReal (2 ^ k * a)) := by
        refine tsum_le_tsum fun k ↦ ?_
        exact mul_le_mul' le_rfl (hball _ (by positivity))
    _ = ∑' k : ℕ, A * ENNReal.ofReal (coef s k * (2 ^ k * a)) := by
        refine tsum_congr fun k ↦ ?_
        rw [ENNReal.ofReal_mul (coef_nonneg s k)]; ring
    _ = ENNReal.ofReal (dyadicConst s * a) * A := by
        rw [ENNReal.tsum_mul_left, tsum_coef_mul_pow hs ha.le, mul_comm]

end Weight

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Scaling of a lower integral under `x ↦ a • x` for an additive Haar measure:
`∫ H(a x) dμ(x) = a^{-d} ∫ H dμ`. -/
theorem lintegral_comp_smul {H : E → ℝ≥0∞} (hH : AEMeasurable H μ) {a : ℝ} (ha : 0 < a) :
    ∫⁻ x, H (a • x) ∂μ = ENNReal.ofReal ((a ^ Module.finrank ℝ E)⁻¹) * ∫⁻ y, H y ∂μ := by
  have hmap := Measure.map_addHaar_smul μ ha.ne'
  have hmeas : Measurable (fun x : E ↦ a • x) := measurable_const_smul a
  have hH' : AEMeasurable H (Measure.map (fun x : E ↦ a • x) μ) := by
    rw [hmap]; exact hH.smul_measure _
  rw [← lintegral_map' hH' hmeas.aemeasurable, hmap, lintegral_smul_measure,
    abs_of_pos (by positivity), smul_eq_mul]

/-- **Scaled weighted bound.** If `∫_{|y|<R} F ≤ A·R` for all `R > 0`, then for `s > 1/2`,
`a > 0`, `∫ (1 + |x|)^{-2s} F(a x) dμ(x) ≤ C_s · a^{1−d} · A`, `d = dim E`
(`a^{1−d}` written as `a / a^d`). -/
theorem lintegral_weight_mul_comp_smul_le {F : E → ℝ≥0∞} (hF : AEMeasurable F μ) {A : ℝ≥0∞}
    {s a : ℝ} (hs : 1 / 2 < s) (ha : 0 < a)
    (hball : ∀ R : ℝ, 0 < R → ∫⁻ y in ball (0 : E) R, F y ∂μ ≤ A * ENNReal.ofReal R) :
    ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖) ^ (-(2 * s))) * F (a • x) ∂μ ≤
      ENNReal.ofReal (dyadicConst s * (a / a ^ Module.finrank ℝ E)) * A := by
  have hW : ∀ x : E, ENNReal.ofReal ((1 + ‖x‖) ^ (-(2 * s))) * F (a • x) =
      (fun y ↦ ENNReal.ofReal ((1 + ‖y‖ / a) ^ (-(2 * s))) * F y) (a • x) := by
    intro x
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_div_cancel_left₀ _ ha.ne']
  have hmeasW : AEMeasurable (fun y ↦ ENNReal.ofReal ((1 + ‖y‖ / a) ^ (-(2 * s))) * F y) μ := by
    refine AEMeasurable.mul ?_ hF
    have hc : Continuous fun y : E ↦ (1 + ‖y‖ / a) ^ (-(2 * s)) :=
      (continuous_const.add (continuous_norm.div_const a)).rpow_const fun y ↦
        Or.inl (show (1 : ℝ) + ‖y‖ / a ≠ 0 by positivity)
    exact (ENNReal.measurable_ofReal.comp hc.measurable).aemeasurable
  calc ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖) ^ (-(2 * s))) * F (a • x) ∂μ
      = ∫⁻ x, (fun y ↦ ENNReal.ofReal ((1 + ‖y‖ / a) ^ (-(2 * s))) * F y) (a • x) ∂μ :=
        lintegral_congr hW
    _ = ENNReal.ofReal ((a ^ Module.finrank ℝ E)⁻¹) *
          ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖ / a) ^ (-(2 * s))) * F y ∂μ :=
        lintegral_comp_smul μ hmeasW ha
    _ ≤ ENNReal.ofReal ((a ^ Module.finrank ℝ E)⁻¹) * (ENNReal.ofReal (dyadicConst s * a) * A) :=
        mul_le_mul' le_rfl (lintegral_weight_mul_le hF hs ha hball)
    _ = ENNReal.ofReal (dyadicConst s * (a / a ^ Module.finrank ℝ E)) * A := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; field_simp

end Scaling

end DyadicShellBound
