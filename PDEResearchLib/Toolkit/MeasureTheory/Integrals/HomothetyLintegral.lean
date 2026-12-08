import PDEResearchLib.Toolkit.MeasureTheory.Integrals.DyadicShellWeightedBound
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Lower integrals under homotheties `y ↦ x + t (y − x)`

For an additive Haar measure `μ` on a finite-dimensional real normed space `E` (dimension `n`),
the homothety `T_t y = x + t • (y − x)` with centre `x` and ratio `t > 0` satisfies

  `∫⁻ H(x + t (y − x)) dμ(y) = t^{−n} ∫⁻ H dμ`

(`Homothety.lintegral_comp_homothety`); this is the change of variables `z = x + t(y − x)`,
`dy = t^{−n} dz`, used in the Riesz-potential estimates (Evans §5.6.2, Kentucky June 2004 Problem 1).
It is obtained from the dilation formula `DyadicShellBound.lintegral_comp_smul` and translation
invariance.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Homothety

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The homothety `x + t • (y − x) = (x − t • x) + t • y`. -/
theorem homothety_eq (x y : E) (t : ℝ) : x + t • (y - x) = (x - t • x) + t • y := by
  rw [smul_sub]; abel

omit [FiniteDimensional ℝ E] in
/-- The homothety `y ↦ x + t • (y − x)` is measurable. -/
theorem measurable_homothety (x : E) (t : ℝ) : Measurable fun y : E => x + t • (y - x) :=
  (continuous_const.add ((continuous_id.sub continuous_const).const_smul t)).measurable

/-- **Change of variables under a homothety**: for `t > 0`,
`∫⁻ H(x + t (y − x)) dμ(y) = t^{−n} ∫⁻ H dμ`, `n = dim E`. -/
theorem lintegral_comp_homothety {H : E → ℝ≥0∞} (hH : AEMeasurable H μ) (x : E) {t : ℝ}
    (ht : 0 < t) :
    ∫⁻ y, H (x + t • (y - x)) ∂μ =
      ENNReal.ofReal ((t ^ Module.finrank ℝ E)⁻¹) * ∫⁻ z, H z ∂μ := by
  have h1 : (fun y : E => H (x + t • (y - x))) = fun y => (fun z => H ((x - t • x) + z)) (t • y) := by
    funext y; rw [homothety_eq]
  have hH' : AEMeasurable (fun z : E => H ((x - t • x) + z)) μ := by
    have hmp : MeasurePreserving (fun z : E => (x - t • x) + z) μ μ :=
      measurePreserving_add_left μ (x - t • x)
    exact hH.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  rw [h1, DyadicShellBound.lintegral_comp_smul μ hH' ht, lintegral_add_left_eq_self]

/-- Change of variables under a homothety, dilation-constant form: `ofReal (t^n) * ∫⁻ H ∘ T_t = ∫⁻ H`. -/
theorem lintegral_eq_mul_lintegral_comp_homothety {H : E → ℝ≥0∞} (hH : AEMeasurable H μ) (x : E)
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ z, H z ∂μ = ENNReal.ofReal (t ^ Module.finrank ℝ E) * ∫⁻ y, H (x + t • (y - x)) ∂μ := by
  rw [lintegral_comp_homothety μ hH x ht, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (pow_pos ht _).ne', ENNReal.ofReal_one, one_mul]

end Homothety
