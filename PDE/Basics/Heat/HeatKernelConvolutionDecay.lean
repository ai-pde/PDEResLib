import PDE.Basics.Heat.HeatKernelND
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Decay of Heat-Kernel Convolutions

Elementary bounds for the heat-kernel convolution `(G_t * f)(x) = ∫ G(x − y, t) f(y) dy` on
`ℝⁿ` with `G = heatKernelND α`:

* `heatKernelND_le` — the pointwise bound `G(x, t) ≤ (4παt)^{−n/2}`;
* `integral_heatKernelND_mul_nonneg` — positivity of `G_t * f` for `f ≥ 0`;
* `integral_heatKernelND_mul_le` — the `L¹` bound `(G_t * f)(x) ≤ (4παt)^{−n/2} ‖f‖_{L¹}`;
* `tendsto_integral_heatKernelND_mul_atTop` — `G_t * f → 0` as `t → ∞` (`n ≥ 1`).

These are the "heat-kernel representation and positivity" facts used to compare solutions of
initial-boundary value problems with the Cauchy problem.
-/

open MeasureTheory Filter Topology Set

namespace Heat

variable {n : ℕ} {α t : ℝ}

/-- The heat kernel is nonnegative. -/
lemma heatKernelND_nonneg (hα : 0 < α) (ht : 0 < t) (x : E n) : 0 ≤ heatKernelND α x t :=
  (heatKernelND_pos (α := α) (t := t) hα ht).le

/-- Pointwise upper bound: `G(x, t) ≤ 1/√(4παt)^n`. -/
lemma heatKernelND_le (hα : 0 < α) (ht : 0 < t) (x : E n) :
    heatKernelND α x t ≤ 1 / Real.sqrt (4 * Real.pi * α * t) ^ n := by
  unfold heatKernelND
  have h1 : Real.exp (-‖x‖ ^ 2 / (4 * α * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    apply div_nonpos_of_nonpos_of_nonneg
    · nlinarith [sq_nonneg ‖x‖]
    · positivity
  have h2 : 0 ≤ 1 / Real.sqrt (4 * Real.pi * α * t) ^ n := by positivity
  calc 1 / Real.sqrt (4 * Real.pi * α * t) ^ n * Real.exp (-‖x‖ ^ 2 / (4 * α * t))
      ≤ 1 / Real.sqrt (4 * Real.pi * α * t) ^ n * 1 := mul_le_mul_of_nonneg_left h1 h2
    _ = 1 / Real.sqrt (4 * Real.pi * α * t) ^ n := mul_one _

/-- The heat kernel is continuous in the space variable. -/
lemma continuous_heatKernelND_x : Continuous (fun x : E n => heatKernelND α x t) := by
  unfold heatKernelND
  fun_prop

/-- The convolution integrand `G(x − y, t) f(y)` is integrable for continuous compactly supported
`f`. -/
lemma integrable_heatKernelND_mul (x : E n) {f : E n → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    Integrable (fun y => heatKernelND α (x - y) t * f y) :=
  ((continuous_heatKernelND_x.comp (continuous_const.sub continuous_id)).mul hf)
    |>.integrable_of_hasCompactSupport hfc.mul_left

/-- Positivity: `G_t * f ≥ 0` for `f ≥ 0`. -/
lemma integral_heatKernelND_mul_nonneg (hα : 0 < α) (ht : 0 < t) (x : E n) {f : E n → ℝ}
    (hf0 : ∀ y, 0 ≤ f y) : 0 ≤ ∫ y, heatKernelND α (x - y) t * f y :=
  integral_nonneg fun y => mul_nonneg (heatKernelND_nonneg hα ht _) (hf0 y)

/-- The `L¹` bound `(G_t * f)(x) ≤ (1/√(4παt))^n ∫ f` for continuous compactly supported `f ≥ 0`. -/
lemma integral_heatKernelND_mul_le (hα : 0 < α) (ht : 0 < t) (x : E n) {f : E n → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ y, 0 ≤ f y) :
    ∫ y, heatKernelND α (x - y) t * f y ≤
      1 / Real.sqrt (4 * Real.pi * α * t) ^ n * ∫ y, f y := by
  rw [← integral_const_mul]
  refine integral_mono (integrable_heatKernelND_mul x hf hfc)
    ((hf.integrable_of_hasCompactSupport hfc).const_mul _) fun y => ?_
  exact mul_le_mul_of_nonneg_right (heatKernelND_le hα ht _) (hf0 y)

/-- The prefactor `(1/√(4παt))^n` tends to `0` as `t → ∞` when `n ≥ 1`. -/
lemma tendsto_heatKernelND_prefactor (hn : 0 < n) (hα : 0 < α) :
    Tendsto (fun t : ℝ => 1 / Real.sqrt (4 * Real.pi * α * t) ^ n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => 4 * Real.pi * α * t) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have h2 : Tendsto (fun s : ℝ => 1 / Real.sqrt s) atTop (𝓝 0) := by
    refine (tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    rw [Real.rpow_neg hs.le, Real.sqrt_eq_rpow, one_div, one_div]
  have h3 := (h2.comp h1).pow n
  rw [zero_pow hn.ne'] at h3
  refine h3.congr fun t => ?_
  simp only [Function.comp, one_div_pow]

/-- **Decay of the heat-kernel convolution**: for continuous compactly supported `f ≥ 0` and
`n ≥ 1`, `(G_t * f)(x) → 0` as `t → ∞` (uniformly in `x`, by the `L¹` bound). -/
theorem tendsto_integral_heatKernelND_mul_atTop (hn : 0 < n) (hα : 0 < α) (x : E n)
    {f : E n → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ y, 0 ≤ f y) :
    Tendsto (fun t => ∫ y, heatKernelND α (x - y) t * f y) atTop (𝓝 0) := by
  refine squeeze_zero' ((eventually_gt_atTop 0).mono fun t ht =>
      integral_heatKernelND_mul_nonneg hα ht x hf0)
    ((eventually_gt_atTop 0).mono fun t ht => integral_heatKernelND_mul_le hα ht x hf hfc hf0) ?_
  simpa using (tendsto_heatKernelND_prefactor hn hα).mul_const (∫ y, f y)

end Heat
