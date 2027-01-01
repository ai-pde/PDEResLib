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
  set S : Set (E × E) := {q | dist q.2 q.1 < R}
  have hS : MeasurableSet S :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  set G : E × E → ℝ≥0∞ := S.indicator fun q ↦ ‖q.1 - q.2‖ₑ ^ (α - finrank ℝ E) * f q.2
  have hG : Measurable G :=
    (((measurable_fst.sub measurable_snd).eNorm.pow_const _).mul (hf.comp measurable_snd)).indicator
      hS
  have h1 : ∀ x, ∫⁻ y in ball x R, ‖x - y‖ₑ ^ (α - finrank ℝ E) * f y ∂μ = ∫⁻ y, G (x, y) ∂μ :=
    fun x ↦ by
      rw [← lintegral_indicator measurableSet_ball]
      rfl
  have h2 : ∀ y, ∫⁻ x, G (x, y) ∂μ =
      ENNReal.ofReal (finrank ℝ E * R ^ α / α) * μ (ball (0 : E) 1) * f y := fun y ↦ by
    have : (fun x ↦ G (x, y)) = (ball y R).indicator
        fun x ↦ ‖x - y‖ₑ ^ (α - finrank ℝ E) * f y := by
      ext x; simp [G, S, indicator, mem_ball, dist_comm]
    have h3 := setLIntegral_ball_norm_sub μ (fun z ↦ ‖z‖ₑ ^ (α - finrank ℝ E)) y R
    rw [this, lintegral_indicator measurableSet_ball, lintegral_mul_const _ (by fun_prop), h3,
      lintegral_ball_norm_rpow μ (by linarith) hR, add_sub_cancel]
  simp_rw [h1]
  rw [lintegral_lintegral_swap (f := fun x y ↦ G (x, y)) hG.aemeasurable]
  simp_rw [h2]
  rw [lintegral_const_mul _ hf]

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
  set r : ℝ := n / (n - α)
  have hr : 0 < r := div_pos hn hnα
  rw [rieszPotential_congr_ae hf.ae_eq_mk, lintegral_congr_ae hf.ae_eq_mk]
  set g := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  set N := ∫⁻ y, g y ∂μ
  set ω := μ (ball (0 : E) 1)
  have hω0 : ω ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  -- degenerate cases
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [ENNReal.zero_rpow_of_pos hr]
  rcases eq_or_ne t ⊤ with rfl | htt
  · simp
  rcases eq_or_ne N 0 with hN | hN
  · have hg0 : g =ᵐ[μ] 0 := (lintegral_eq_zero_iff hg).1 hN
    simp [rieszPotential_eq_zero_of_ae_eq_zero hg0]
  rcases eq_or_ne N ⊤ with hNt | hNt
  · rw [hNt, ENNReal.mul_top two_ne_zero, ENNReal.top_rpow_of_pos hr, ENNReal.mul_top
      (mul_ne_zero (ENNReal.ofReal_pos.2 (div_pos hn hα0)).ne' hω0)]
    exact le_top
  -- the radius `R = (2N/t)^{1/(n-α)}`
  set s := 2 * N / t
  have hs0 : s ≠ 0 := ENNReal.div_ne_zero.mpr ⟨mul_ne_zero two_ne_zero hN, htt⟩
  have hst : s ≠ ∞ := ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hNt) ht0
  have hNs : N = s * (t / 2) := by
    rw [← mul_div_assoc, ENNReal.div_mul_cancel ht0 htt, mul_comm,
      ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  have hR : 0 < s.toReal ^ (1 / (n - α)) := Real.rpow_pos_of_pos (ENNReal.toReal_pos hs0 hst) _
  have hpow (γ : ℝ) :
      ENNReal.ofReal ((s.toReal ^ (1 / (n - α))) ^ γ) = s ^ (1 / (n - α) * γ) := by
    rw [← Real.rpow_mul ENNReal.toReal_nonneg, ENNReal.toReal_rpow,
      ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_ne_zero hs0 hst)]
  have hfar : ENNReal.ofReal ((s.toReal ^ (1 / (n - α))) ^ (α - n)) * N ≤ t / 2 := by
    rw [hpow, show 1 / (n - α) * (α - n) = -1 by field_simp; ring, ENNReal.rpow_neg_one, hNs,
      ← mul_assoc, ENNReal.inv_mul_cancel hs0 hst, one_mul]
  have ht2 : t / 2 ≠ 0 := by simp [ht0]
  have ht2' : t / 2 ≠ ∞ := ENNReal.div_ne_top htt two_ne_zero
  calc t ^ r * μ {x | t < rieszPotential μ α g x}
      ≤ t ^ r * (ENNReal.ofReal (n * (s.toReal ^ (1 / (n - α))) ^ α / α) * ω * N / (t / 2)) := by
        gcongr
        exact measure_lt_rieszPotential_le_of_radius hα0 hα hg hR ht0 htt hfar
    _ = ENNReal.ofReal (n / α) * ω * (t * s) ^ r := by
        rw [hNs, ← mul_assoc _ s, ENNReal.mul_div_cancel_right ht2 ht2', mul_div_right_comm,
          ENNReal.ofReal_mul (by positivity), hpow, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
          show r = 1 / (n - α) * α + 1 by simp only [r]; field_simp; ring,
          ENNReal.rpow_add _ _ hs0 hst, ENNReal.rpow_one]
        ring
    _ = _ := by rw [ENNReal.mul_div_cancel ht0 htt]

end PDEResLib
