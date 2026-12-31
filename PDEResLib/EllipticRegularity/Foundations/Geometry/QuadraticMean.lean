import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Quadratic means on balls

The quadratic mean `(⨍_{B_r} |k|²)^{1/2}` of a square integrable function, its relation to the `L²`
norm, and the comparison of the means on two balls.

## Main results

* `sqrt_setAverage_norm_sq_le_of_eLpNorm_le`: an estimate for the `L²` norms on two balls gives one
  for the quadratic means.
* `exists_norm_le_sqrt_setAverage`: a function is somewhere at most its quadratic mean.
* `toReal_setLAverage_rpow_eq_sqrt`: the quadratic mean as a lower Lebesgue integral.
-/

open MeasureTheory Set Metric Module
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

/-- The square of the `L²` norm as a real integral. -/
theorem integral_norm_sq_eq_toReal_eLpNorm_sq {X G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup G] {ν : Measure X} {k : X → G} (hk : MemLp k 2 ν) :
    ∫ x, ‖k x‖ ^ 2 ∂ν = (eLpNorm k 2 ν).toReal ^ 2 := by
  have h0 : 0 ≤ ∫ x, ‖k x‖ ^ 2 ∂ν := integral_nonneg fun x ↦ by positivity
  rw [hk.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h0]
  simp

/-- The quadratic mean as a lower Lebesgue integral. -/
theorem toReal_setLAverage_rpow_eq_sqrt {X : Type*} [MeasurableSpace X] {ν : Measure X} {S : Set X}
    {w : X → ℝ} (hw : AEStronglyMeasurable w (ν.restrict S)) :
    ((⨍⁻ y in S, ENNReal.ofReal (|w y| ^ (2 : ℝ)) ∂ν) ^ (1 / (2 : ℝ))).toReal =
      √(⨍ y in S, ‖w y‖ ^ 2 ∂ν) := by
  rw [← ENNReal.toReal_rpow, toReal_setLAverage (by fun_prop) (ae_of_all _ fun _ ↦ by simp),
    ← Real.sqrt_eq_rpow]
  congr 2
  funext y
  rw [ENNReal.toReal_ofReal (by positivity), Real.norm_eq_abs, Real.rpow_two]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G H : Type*} [NormedAddCommGroup G] [NormedAddCommGroup H]

/-- **Comparison of quadratic means on two balls.** An estimate `‖k‖_{L²(B_r)} ≤ c ‖l‖_{L²(B_R)}`
gives `(⨍_{B_r} |k|²)^{1/2} ≤ c (R/r)^{n/2} (⨍_{B_R} |l|²)^{1/2}`. -/
theorem sqrt_setAverage_norm_sq_le_of_eLpNorm_le {k : E → G} {l : E → H} {x z : E} {r R c : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hc : 0 ≤ c) (hk : MemLp k 2 (μ.restrict (ball x r)))
    (hl : MemLp l 2 (μ.restrict (ball z R)))
    (h : eLpNorm k 2 (μ.restrict (ball x r)) ≤
      ENNReal.ofReal c * eLpNorm l 2 (μ.restrict (ball z R))) :
    √(⨍ y in ball x r, ‖k y‖ ^ 2 ∂μ) ≤
      c * √((R / r) ^ finrank ℝ E) * √(⨍ y in ball z R, ‖l y‖ ^ 2 ∂μ) := by
  have hv : ∀ (y : E) {ρ : ℝ}, 0 < ρ →
      μ.real (ball y ρ) = ρ ^ finrank ℝ E * μ.real (ball (0 : E) 1) := fun y ρ hρ ↦ by
    rw [measureReal_def, Measure.addHaar_ball_of_pos μ y hρ, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), measureReal_def]
  have h1 : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_lt_top.ne
  have h2 : (eLpNorm k 2 (μ.restrict (ball x r))).toReal ≤
      c * (eLpNorm l 2 (μ.restrict (ball z R))).toReal := by
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hl.eLpNorm_lt_top.ne) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h3
  rw [setAverage_eq, setAverage_eq, integral_norm_sq_eq_toReal_eLpNorm_sq hk,
    integral_norm_sq_eq_toReal_eLpNorm_sq hl, hv x hr, hv z hR, mul_assoc,
    ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), smul_eq_mul, smul_eq_mul]
  calc (r ^ finrank ℝ E * μ.real (ball (0 : E) 1))⁻¹ *
        (eLpNorm k 2 (μ.restrict (ball x r))).toReal ^ 2
      ≤ (r ^ finrank ℝ E * μ.real (ball (0 : E) 1))⁻¹ *
        (c * (eLpNorm l 2 (μ.restrict (ball z R))).toReal) ^ 2 := by gcongr
    _ = _ := by
      rw [div_pow]
      field_simp

omit [BorelSpace E] in
/-- A square integrable function is somewhere on a ball at most its quadratic mean. -/
theorem exists_norm_le_sqrt_setAverage {k : E → G} {x : E} {r : ℝ} (hr : 0 < r)
    (hk : MemLp k 2 (μ.restrict (ball x r))) :
    ∃ y ∈ ball x r, ‖k y‖ ≤ √(⨍ y in ball x r, ‖k y‖ ^ 2 ∂μ) := by
  obtain ⟨y, hy, h⟩ := exists_le_setAverage (measure_ball_pos μ x hr).ne' measure_ball_lt_top.ne
    (MemLp.integrable_norm_pow (p := 2) (by exact_mod_cast hk) two_ne_zero)
  exact ⟨y, hy, Real.le_sqrt_of_sq_le h⟩

end EllipticRegularity
