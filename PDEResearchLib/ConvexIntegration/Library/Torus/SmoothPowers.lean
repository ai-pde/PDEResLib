import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.Cutoffs
import PDEResearchLib.ConvexIntegration.Library.Torus.LpTools
import PDEResearchLib.ConvexIntegration.Library.Torus.LpReal

/-!
# `L^p` bounds for the smooth signed powers

`‖spow(1/p)(f)‖_{L^p} ≤ ‖f‖_{L¹}^{1/p}` and `‖apow(1/p)(f)‖_{L^p} ≤ ‖f‖_{L¹}^{1/p}` for continuous
`f` (the coefficient bounds of the perturbations; used by the 2018 and 2020 papers).
-/

open MeasureTheory Set Torus Filter Topology
open scoped ContDiff ENNReal

namespace Torus

variable {ι : Type*} [Fintype ι]

/-- `‖spow(1/p)(f)‖_{L^p} ≤ ‖f‖_{L¹}^{1/p}` for continuous `f` and real `p ≥ 1`. -/
theorem eLpNorm_spow_le {f : (ι → ℝ) → ℝ} (hc : Continuous f) {p : ℝ} (hp : 1 ≤ p) {ε : ℝ}
    (hε : 0 < ε) :
    eLpNorm (fun x => ConvexIntegration.spow (1 / p) hε (f x)) (ENNReal.ofReal p) (vol ι)
      ≤ eLpNorm f 1 (vol ι) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hcs : Continuous fun x => ConvexIntegration.spow (1 / p) hε (f x) :=
    (ConvexIntegration.contDiff_spow hε (1 / p)).continuous.comp hc
  rw [eLpNorm_ofReal_eq hcs hp, Torus.eLpNorm_one_eq hc]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  refine ENNReal.ofReal_le_ofReal (integral_mono (integrable_abs_rpow hcs hp0.le)
    (integrable_vol_of_continuous hc.abs) fun x => ?_)
  calc |ConvexIntegration.spow (1 / p) hε (f x)| ^ p ≤ (|f x| ^ (1 / p)) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) (ConvexIntegration.abs_spow_le hε _ _) hp0.le
    _ = |f x| := by rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hp0.ne', Real.rpow_one]

/-- `‖apow(1/p)(f)‖_{L^p} ≤ ‖f‖_{L¹}^{1/p}` for continuous `f` and real `p ≥ 1`. -/
theorem eLpNorm_apow_le {f : (ι → ℝ) → ℝ} (hc : Continuous f) {p : ℝ} (hp : 1 ≤ p) {ε : ℝ}
    (hε : 0 < ε) :
    eLpNorm (fun x => ConvexIntegration.apow (1 / p) hε (f x)) (ENNReal.ofReal p) (vol ι)
      ≤ eLpNorm f 1 (vol ι) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hcs : Continuous fun x => ConvexIntegration.apow (1 / p) hε (f x) :=
    (ConvexIntegration.contDiff_apow hε (1 / p)).continuous.comp hc
  rw [eLpNorm_ofReal_eq hcs hp, Torus.eLpNorm_one_eq hc]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  refine ENNReal.ofReal_le_ofReal (integral_mono (integrable_abs_rpow hcs hp0.le)
    (integrable_vol_of_continuous hc.abs) fun x => ?_)
  calc |ConvexIntegration.apow (1 / p) hε (f x)| ^ p ≤ (|f x| ^ (1 / p)) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) (ConvexIntegration.abs_apow_le hε _ _) hp0.le
    _ = |f x| := by rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hp0.ne', Real.rpow_one]

end Torus
