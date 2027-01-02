import PDEResLib.Toolkit.HarmonicAnalysis.Potential.RieszPotentialLp

/-!
# The weak-type endpoint of the Hardy–Littlewood–Sobolev inequality

Let `E` be a finite-dimensional real normed space of dimension `n ≥ 1` with an additive Haar measure
`μ`, `ω = μ(B(0,1))` and `0 < α < n`. The Riesz potential `I_α` (`PDEResLib.rieszPotential`) is
not bounded from `L¹` to `L^{n/(n-α)}`, but it is of **weak type `(1, n/(n-α))`**:
`t^{n/(n-α)} μ{I_α f > t} ≤ (n ω / α) (2 ‖f‖_{L¹})^{n/(n-α)}`
(`PDEResLib.rpow_mul_measure_lt_rieszPotential_le`).

## Implementation notes

The kernel is split at the radius `R` with `R^{α-n} ‖f‖_{L¹} = t/2`: the far part is then
`≤ t/2` everywhere, and the near part has `L¹` norm `≤ (n R^α ω / α) ‖f‖_{L¹}` (Tonelli), so
Chebyshev's inequality bounds the measure of `{near part ≥ t/2}`.
-/

open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The `L¹` norm of the near part of the Riesz potential:
`∫∫_{‖x-y‖<R} ‖x-y‖^{α-n} f(y) dμ(y) dμ(x) = (n R^α ω / α) ∫ f` for measurable `f`. -/
theorem lintegral_setLIntegral_ball_rpow_mul [Nontrivial E] {α : ℝ} (hα0 : 0 < α) {R : ℝ}
    (hR : 0 < R) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ∫⁻ y in ball x R, ‖x - y‖ₑ ^ (α - finrank ℝ E) * f y ∂μ ∂μ =
      ENNReal.ofReal (finrank ℝ E * R ^ α / α) * μ (ball (0 : E) 1) * ∫⁻ y, f y ∂μ := by
  set K : E → ℝ≥0∞ := (ball 0 R).indicator fun z ↦ ‖z‖ₑ ^ (α - finrank ℝ E)
  have hK : Measurable K := (measurable_id.eNorm.pow_const _).indicator measurableSet_ball
  have h (x : E) : ∫⁻ y in ball x R, ‖x - y‖ₑ ^ (α - finrank ℝ E) * f y ∂μ =
      ∫⁻ y, K (x - y) * f y ∂μ := by
    rw [← lintegral_indicator measurableSet_ball]
    congr! with y
    simp [K, indicator, dist_eq_norm, norm_sub_rev y]
  have h' (y : E) : ∫⁻ x, K (x - y) * f y ∂μ = (∫⁻ x, K x ∂μ) * f y := by
    rw [lintegral_mul_const _ (by fun_prop), lintegral_sub_right_eq_self K]
  simp_rw [h]
  rw [lintegral_lintegral_swap (by fun_prop)]
  simp_rw [h']
  rw [lintegral_const_mul _ hf, lintegral_indicator measurableSet_ball,
    lintegral_ball_norm_rpow μ (by linarith) hR, add_sub_cancel]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- `x ↦ ∫_{B(x,R)} F(x,y) dμ(y)` is measurable for measurable `F ≥ 0`. -/
theorem measurable_setLIntegral_ball [SecondCountableTopology E] [SFinite μ] {F : E × E → ℝ≥0∞}
    (hF : Measurable F) (R : ℝ) : Measurable fun x ↦ ∫⁻ y in ball x R, F (x, y) ∂μ := by
  have hS : MeasurableSet {q : E × E | dist q.2 q.1 < R} :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  simp_rw [← lintegral_indicator measurableSet_ball]
  exact (hF.indicator hS).lintegral_prod_right'

/-- The splitting at a fixed radius: if the far part `R^{α-n} ∫ f` is at most `t/2`, then
`μ{I_α f > t} ≤ (n R^α ω / α) (∫ f) / (t/2)`. -/
theorem measure_lt_rieszPotential_le_of_radius [Nontrivial E] {α : ℝ} (hα0 : 0 < α)
    (hα : α < finrank ℝ E) {f : E → ℝ≥0∞} (hf : Measurable f) {R : ℝ} (hR : 0 < R) {t : ℝ≥0∞}
    (ht0 : t ≠ 0) (htt : t ≠ ∞)
    (hfar : ENNReal.ofReal (R ^ (α - finrank ℝ E)) * ∫⁻ y, f y ∂μ ≤ t / 2) :
    μ {x | t < rieszPotential μ α f x} ≤
      ENNReal.ofReal (finrank ℝ E * R ^ α / α) * μ (ball (0 : E) 1) * (∫⁻ y, f y ∂μ) / (t / 2) := by
  have hF : Measurable fun q : E × E ↦ ‖q.1 - q.2‖ₑ ^ (α - finrank ℝ E) * f q.2 :=
    ((measurable_fst.sub measurable_snd).eNorm.pow_const _).mul (hf.comp measurable_snd)
  rw [← lintegral_setLIntegral_ball_rpow_mul hα0 hR hf]
  refine (measure_mono fun x hx ↦ ?_).trans (meas_ge_le_lintegral_div
    (measurable_setLIntegral_ball hF R).aemeasurable (by simp [ht0])
    (ENNReal.div_ne_top htt two_ne_zero))
  by_contra hlt
  refine (not_le.mpr (show t < rieszPotential μ α f x from hx)) ?_
  rw [rieszPotential, ← lintegral_add_compl _ (measurableSet_ball (x := x) (ε := R)),
    ← ENNReal.add_halves t]
  refine add_le_add (not_le.mp hlt).le (le_trans ?_ hfar)
  rw [← lintegral_const_mul _ hf]
  refine (setLIntegral_mono' measurableSet_ball.compl fun y hy ↦ ?_).trans
    (setLIntegral_le_lintegral _ _)
  have hy' : R ≤ ‖x - y‖ := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (hR.trans_le hy')]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_nonpos hR hy' (by linarith))) _

/-- **Weak type `(1, n/(n-α))` of the Riesz potential**: for `0 < α < n`, a.e.-measurable
`f : E → ℝ≥0∞` and every `t`,
`t^{n/(n-α)} μ{I_α f > t} ≤ (n ω / α) (2 ∫ f)^{n/(n-α)}`, `ω = μ(B(0,1))`. -/
theorem rpow_mul_measure_lt_rieszPotential_le {α : ℝ} (hα0 : 0 < α) (hα : α < finrank ℝ E)
    {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) (t : ℝ≥0∞) :
    t ^ ((finrank ℝ E : ℝ) / (finrank ℝ E - α)) * μ {x | t < rieszPotential μ α f x} ≤
      ENNReal.ofReal (finrank ℝ E / α) * μ (ball (0 : E) 1) *
        (2 * ∫⁻ y, f y ∂μ) ^ ((finrank ℝ E : ℝ) / (finrank ℝ E - α)) := by
  set n : ℝ := (finrank ℝ E : ℝ) with hn_def
  have hn : 0 < n := hα0.trans hα
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hn_def] at hn; exact_mod_cast hn)
  have hnα : 0 < n - α := by linarith
  have hr : 0 < n / (n - α) := div_pos hn hnα
  rw [rieszPotential_congr_ae hf.ae_eq_mk, lintegral_congr_ae hf.ae_eq_mk]
  set g := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  -- degenerate cases
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [ENNReal.zero_rpow_of_pos hr]
  rcases eq_or_ne t ⊤ with rfl | htt
  · simp
  rcases eq_or_ne (∫⁻ y, g y ∂μ) 0 with hN | hN
  · simp [rieszPotential_eq_zero_of_ae_eq_zero ((lintegral_eq_zero_iff hg).1 hN)]
  rcases eq_or_ne (∫⁻ y, g y ∂μ) ⊤ with hNt | hNt
  · simp [hNt, hr, div_pos hn hα0, (measure_ball_pos μ (0 : E) one_pos).ne']
  -- write `t / 2 = exp a`, `∫ f = exp b` and take the radius `R` with `R^{α-n} ∫ f = t / 2`
  obtain ⟨a, ha⟩ := exists_eq_ofReal_exp (c := t / 2) (by simp [ht0])
    (ENNReal.div_ne_top htt two_ne_zero)
  obtain ⟨b, hb⟩ := exists_eq_ofReal_exp hN hNt
  have hnα' : n - α ≠ 0 := hnα.ne'
  have h := measure_lt_rieszPotential_le_of_radius hα0 hα hg
    (Real.exp_pos ((b - a) / (n - α))) ht0 htt (by
      rw [ha, hb, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_mul, ← Real.exp_add]
      exact (congrArg _ (congrArg _ (by field_simp; ring))).le)
  refine (mul_le_mul' le_rfl h).trans_eq ?_
  have ht : t = 2 * ENNReal.ofReal (Real.exp a) := by
    rw [← ha, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
  change _ * (ENNReal.ofReal (n * _ / α) * _ * _ / _) = _
  rw [ha, hb, ht, ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
    mul_div_right_comm n, ENNReal.ofReal_mul (by positivity), ENNReal.div_eq_inv_mul,
    ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
  have hE : ENNReal.ofReal (Real.exp b) ^ (n / (n - α)) =
      ENNReal.ofReal (Real.exp a) ^ (n / (n - α)) * ENNReal.ofReal
        (Real.exp ((b - a) / (n - α)) ^ α) * ENNReal.ofReal (Real.exp b) *
          ENNReal.ofReal (Real.exp (-a)) := by
    simp only [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    field_simp
    ring
  rw [hE]
  ring

end PDEResLib
