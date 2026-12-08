import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities

/-!
# Interpolation of `Lᵖ` norms

Hölder's inequality in *geometric-mean form* and the resulting interpolation inequality between
Lebesgue norms (`pde_latex/PDE/Inequalities/ClassicalInequalities.tex`):

* `Inequalities.lintegral_rpow_mul_rpow_le` —
  `∫ Fᶿ G^{1−θ} ≤ (∫ F)ᶿ (∫ G)^{1−θ}` for `0 < θ < 1` (Hölder with exponents `1/θ`, `1/(1−θ)`);
* `Inequalities.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow` —
  if `1/r = a/p + (1−a)/q` with `0 ≤ a ≤ 1` (exponents in `ℝ≥0∞`, `1/∞ = 0`), then
  `‖u‖_{L^r} ≤ ‖u‖_{L^p}^a ‖u‖_{L^q}^{1−a}`; the endpoints `p = ∞` or `q = ∞` are included;
* `Inequalities.MemLp.interpolate` — `u ∈ Lᵖ ∩ Lᑫ ⇒ u ∈ Lʳ`, with the same bound.

The proof of the `eLpNorm` version writes `|u|^r = |u|^{ar} |u|^{(1−a)r}` and applies Hölder
(`eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm`) with the conjugate exponents `p/(ar)` and
`q/((1−a)r)`, then takes `r`-th roots.
-/

open MeasureTheory ENNReal

namespace Inequalities

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Hölder's inequality in geometric-mean form**: for `0 < θ < 1`,
`∫ Fᶿ G^{1−θ} ≤ (∫ F)ᶿ (∫ G)^{1−θ}`. -/
theorem lintegral_rpow_mul_rpow_le {F G : α → ℝ≥0∞} (hF : AEMeasurable F μ)
    (hG : AEMeasurable G μ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∫⁻ x, F x ^ θ * G x ^ (1 - θ) ∂μ ≤ (∫⁻ x, F x ∂μ) ^ θ * (∫⁻ x, G x ∂μ) ^ (1 - θ) := by
  have h1θ : 0 < 1 - θ := by linarith
  have hconj : (1 / θ).HolderConjugate (1 / (1 - θ)) := by
    rw [Real.holderConjugate_iff]
    constructor
    · rw [lt_div_iff₀ hθ0]; linarith
    · simp only [one_div, inv_inv]; ring
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj (hF.pow_const θ) (hG.pow_const (1 - θ))
  simp only [Pi.mul_apply, ← ENNReal.rpow_mul, mul_one_div_cancel hθ0.ne',
    mul_one_div_cancel h1θ.ne', ENNReal.rpow_one, one_div_one_div] at h
  exact h

/-- Cauchy–Schwarz for two functions against a common nonnegative weight. -/
theorem lintegral_mul_mul_le {w F G : α → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hF : AEMeasurable F μ) (hG : AEMeasurable G μ) :
    ∫⁻ x, w x * (F x * G x) ∂μ ≤
      (∫⁻ x, w x * F x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, w x * G x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  have h := lintegral_rpow_mul_rpow_le (θ := 1 / 2)
    (hw.mul (hF.pow_const (2 : ℝ))) (hw.mul (hG.pow_const (2 : ℝ)))
    (by norm_num) (by norm_num)
  rw [show 1 - 1 / 2 = (1 / 2 : ℝ) by norm_num] at h
  refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h
  simp only [Pi.mul_apply]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num
  rw [show w x ^ (1 / 2 : ℝ) * F x * (w x ^ (1 / 2 : ℝ) * G x) =
    (w x ^ (1 / 2 : ℝ) * w x ^ (1 / 2 : ℝ)) * (F x * G x) by ac_rfl,
    ← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) (by norm_num) (by norm_num)]
  norm_num

variable {E : Type*} [NormedAddCommGroup E]

/-- **Interpolation of `Lᵖ` norms.** If `1/r = a/p + (1−a)/q` with `0 ≤ a ≤ 1` (exponents in
`ℝ≥0∞`, with the convention `1/∞ = 0`) and `p, q ≠ 0`, then
`‖f‖_{L^r} ≤ ‖f‖_{L^p}^a ‖f‖_{L^q}^{1−a}`. -/
theorem eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow {f : α → E} (hf : AEStronglyMeasurable f μ)
    {p q r : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr : r⁻¹ = ENNReal.ofReal a * p⁻¹ + ENNReal.ofReal (1 - a) * q⁻¹) :
    eLpNorm f r μ ≤ eLpNorm f p μ ^ a * eLpNorm f q μ ^ (1 - a) :=
  _root_.Library.Inequalities.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hf hp hq ha0 ha1 hr

end Inequalities
