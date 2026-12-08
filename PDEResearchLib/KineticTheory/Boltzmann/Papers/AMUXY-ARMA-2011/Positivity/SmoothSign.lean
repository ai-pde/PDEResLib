import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.CollisionSign
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Smooth one-sided approximations of the real sign parts -/

open Filter MeasureTheory Set
open scoped ContDiff Topology SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA

/-- Smooth positive part with transition width ε. -/
def smoothPositivePart (ε r : ℝ) : ℝ :=
  ∫ t in 0..r, Real.smoothTransition (t / ε)

theorem hasDerivAt_smoothPositivePart (ε r : ℝ) :
    HasDerivAt (smoothPositivePart ε) (Real.smoothTransition (r / ε)) r := by
  have h := Real.smoothTransition.continuous.comp (continuous_id.div_const ε)
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem contDiff_smoothPositivePart (ε : ℝ) : ContDiff ℝ ∞ (smoothPositivePart ε) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun r => (hasDerivAt_smoothPositivePart ε r).differentiableAt, ?_⟩
  rw [show deriv (smoothPositivePart ε) = (fun r => Real.smoothTransition (r / ε)) from
    funext fun r => (hasDerivAt_smoothPositivePart ε r).deriv]
  exact Real.smoothTransition.contDiff.comp (contDiff_id.div_const ε)

theorem lipschitzWith_smoothPositivePart (ε : ℝ) : LipschitzWith 1 (smoothPositivePart ε) := by
  apply lipschitzWith_of_nnnorm_deriv_le
  · exact fun r => (hasDerivAt_smoothPositivePart ε r).differentiableAt
  · intro r
    rw [(hasDerivAt_smoothPositivePart ε r).deriv, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one,
      Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _

theorem smoothPositivePart_eq_zero {ε r : ℝ} (hε : 0 < ε) (hr : r ≤ 0) :
    smoothPositivePart ε r = 0 := by
  unfold smoothPositivePart
  calc
    _ = ∫ _ : ℝ in 0..r, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_ge hr] at ht
      exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht.2 hε.le)
    _ = _ := intervalIntegral.integral_zero

theorem smoothPositivePart_nonneg {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    0 ≤ smoothPositivePart ε r := by
  rcases le_total r 0 with h | h
  · rw [smoothPositivePart_eq_zero hε h]
  · exact intervalIntegral.integral_nonneg h (fun _ _ => Real.smoothTransition.nonneg _)

theorem smoothPositivePart_abs_error_le {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    |smoothPositivePart ε r - max r 0| ≤ ε := by
  by_cases hr : r ≤ 0
  · rw [smoothPositivePart_eq_zero hε hr, max_eq_right hr, sub_self, abs_zero]
    exact hε.le
  have hr₀ : 0 ≤ r := (le_of_not_ge hr)
  have hZ := smoothPositivePart_eq_zero hε (r := 0) le_rfl
  have hx := (lipschitzWith_smoothPositivePart ε).dist_le_mul r 0
  rw [Real.dist_eq, Real.dist_eq, hZ, sub_zero, sub_zero, NNReal.coe_one, one_mul,
    abs_of_nonneg (smoothPositivePart_nonneg hε _), abs_of_nonneg hr₀] at hx
  rw [max_eq_left hr₀, abs_of_nonpos (sub_nonpos.mpr hx), neg_sub]
  by_cases he : r ≤ ε
  · linarith [smoothPositivePart_nonneg hε r]
  have hI (a b : ℝ) : IntervalIntegrable (fun t : ℝ => Real.smoothTransition (t / ε)) volume a b :=
    (Real.smoothTransition.continuous.comp (continuous_id.div_const ε)).intervalIntegrable _ _
  have hh : ∫ t in ε..r, Real.smoothTransition (t / ε) = r - ε := by
    calc
      _ = ∫ _ : ℝ in ε..r, (1 : ℝ) := intervalIntegral.integral_congr fun t ht =>
        Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).2 (by
          rw [one_mul]
          exact (uIcc_of_le (le_of_not_ge he) ▸ ht).1))
      _ = _ := by simp
  have hj := intervalIntegral.integral_add_adjacent_intervals (hI 0 ε) (hI ε r)
  rw [hh] at hj
  change smoothPositivePart ε ε + (r - ε) = smoothPositivePart ε r at hj
  linarith [smoothPositivePart_nonneg hε ε]

theorem tendsto_smoothPositivePart {ε r : ℕ → ℝ} {a : ℝ}
    (hp : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 a)) :
    Tendsto (fun n => smoothPositivePart (ε n) (r n)) atTop (𝓝 (max a 0)) := by
  have hm := tendsto_iff_norm_sub_tendsto_zero.1 (hr.max (tendsto_const_nhds (x := (0 : ℝ))))
  have h := hε.add hm
  rw [zero_add] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => norm_nonneg _) fun n => ?_
  exact (norm_sub_le_norm_sub_add_norm_sub (smoothPositivePart (ε n) (r n))
    (max (r n) 0) (max a 0)).trans
      (add_le_add (smoothPositivePart_abs_error_le (hp n) (r n)) le_rfl)

end KineticTheory.Boltzmann.AMUXY.ARMA
