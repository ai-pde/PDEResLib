import PDEResLib.ConvexIntegration.Torus.LpNorm

/-!
# `L^p` seminorms on the torus as real integrals

For a continuous `h : ℝ^ι → ℝ` and a real exponent `1 ≤ p < ∞`,

  `‖h‖_{L^p(𝕋^ι)} = (∫_𝕋 |h|^p)^{1/p}`

(`Torus.eLpNorm_ofReal_eq`, in the form `eLpNorm h (ENNReal.ofReal p) (vol ι)
= (ENNReal.ofReal (∫ x, |h x| ^ p ∂vol ι)) ^ (1 / p)`). This is the bridge between Mathlib's
`eLpNorm` and the real-variable estimates of the convex-integration literature.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Torus

variable {ι : Type*} [Fintype ι]

/-- The `p`-th power of the absolute value of a continuous function is integrable on the torus. -/
theorem integrable_abs_rpow {h : (ι → ℝ) → ℝ} (hc : Continuous h) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun x ↦ |h x| ^ p) (vol ι) :=
  integrable_vol_of_continuous (hc.abs.rpow_const fun _ ↦ Or.inr hp)

/-- `‖h‖_{L^p} = (∫ |h|^p)^{1/p}` for continuous `h` and real `p ≥ 1`. -/
theorem eLpNorm_ofReal_eq {h : (ι → ℝ) → ℝ} (hc : Continuous h) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm h (ENNReal.ofReal p) (vol ι)
      = (ENNReal.ofReal (∫ x, |h x| ^ p ∂vol ι)) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  rw [eLpNorm_eq_eLpNorm' (by simpa using hp0) ENNReal.ofReal_ne_top hc.aestronglyMeasurable,
    eLpNorm',
    ENNReal.toReal_ofReal hp0.le]
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_abs_rpow hc hp0.le)
    (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]

/-- `‖h‖_{L^p}^p = ∫ |h|^p` as extended reals. -/
theorem eLpNorm_ofReal_rpow_eq {h : (ι → ℝ) → ℝ} (hc : Continuous h) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm h (ENNReal.ofReal p) (vol ι) ^ p = ENNReal.ofReal (∫ x, |h x| ^ p ∂vol ι) := by
  have hp0 : 0 < p := by linarith
  rw [eLpNorm_ofReal_eq hc hp, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne',
    ENNReal.rpow_one]

end Torus
