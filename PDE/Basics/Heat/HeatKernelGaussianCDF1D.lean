import PDE.Basics.Heat.HeatSolutionProperty
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Gaussian cumulative distribution and half-line masses of the 1D heat kernel

We define the normalised Gaussian cumulative distribution function
`Φ₀(s) = π^{-1/2} ∫_{-∞}^{s} e^{-r²} dr` (`gaussCDF`) and record its basic properties:
`Φ₀' (s) = π^{-1/2} e^{-s²}`, `Φ₀` is continuous, monotone, takes values in `[0,1]`,
`Φ₀(s) + Φ₀(-s) = 1`, `Φ₀(0) = 1/2`, `Φ₀ → 1` at `+∞` and `Φ₀ → 0` at `-∞`.

The heat kernel `K_α(z,t) = (4παt)^{-1/2} e^{-z²/(4αt)}` has half-line masses expressed through
`Φ₀`:
`∫_{y > a} K_α(x - y, t) dy = Φ₀((x - a)/(2√(αt)))` and
`∫_{y < a} K_α(x - y, t) dy = Φ₀((a - x)/(2√(αt)))`
(`setIntegral_heatKernel_Ioi`, `setIntegral_heatKernel_Iio`, and the `Ici`/`Iic` variants).
In particular the heat-kernel solution with step data `𝟙_{y<0}` equals `Φ₀(-x/(2√(αt)))`, which
tends to `Φ₀(0) = 1/2` as `t → ∞`.

**First moments / ramp data.** `y ↦ K_α(x - y, t)(y - x)` has the antiderivative
`-2αt K_α(x - y, t)`, so `∫_{y > a} K_α(x - y, t)(y - x) dy = 2αt K_α(x - a, t)`
(`setIntegral_heatKernel_mul_sub_Ioi`), and the heat-kernel solution with the ramp data
`y 𝟙_{y > a}` is `∫_{y > a} K_α(x - y, t) y dy = x Φ₀((x - a)/(2√(αt))) + 2αt K_α(x - a, t)`
(`setIntegral_heatKernel_mul_id_Ioi`); for `a = 0` this is the solution with data `y⁺`.
-/

open MeasureTheory Filter Topology Set

namespace Heat

/-- The Gaussian cumulative distribution `Φ₀(s) = π^{-1/2} ∫_{-∞}^{s} e^{-r²} dr`. -/
noncomputable def gaussCDF (s : ℝ) : ℝ :=
  (1 / Real.sqrt Real.pi) * ∫ r in Iic s, Real.exp (-r ^ 2)

lemma integrable_exp_neg_sq_real : Integrable (fun r : ℝ => Real.exp (-r ^ 2)) := by
  have h := integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos
  simpa using h

lemma integrableOn_exp_neg_sq_real (s : Set ℝ) :
    IntegrableOn (fun r : ℝ => Real.exp (-r ^ 2)) s :=
  integrable_exp_neg_sq_real.integrableOn

lemma integral_exp_neg_sq_real : ∫ r : ℝ, Real.exp (-r ^ 2) = Real.sqrt Real.pi := by
  have h := integral_gaussian (1 : ℝ)
  simpa using h

/-- `Φ₀(s) = π^{-1/2} ∫_{-s}^{∞} e^{-r²} dr`. -/
lemma gaussCDF_eq_Ioi (s : ℝ) :
    gaussCDF s = (1 / Real.sqrt Real.pi) * ∫ r in Ioi (-s), Real.exp (-r ^ 2) := by
  unfold gaussCDF
  have h := integral_comp_neg_Iic s (fun r : ℝ => Real.exp (-r ^ 2))
  simp only [neg_sq] at h
  rw [h]

lemma gaussCDF_add_gaussCDF_neg (s : ℝ) : gaussCDF s + gaussCDF (-s) = 1 := by
  rw [gaussCDF_eq_Ioi (-s), neg_neg]
  unfold gaussCDF
  rw [← mul_add, intervalIntegral.integral_Iic_add_Ioi (integrableOn_exp_neg_sq_real _)
    (integrableOn_exp_neg_sq_real _), integral_exp_neg_sq_real]
  have hπ : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  field_simp

lemma gaussCDF_neg (s : ℝ) : gaussCDF (-s) = 1 - gaussCDF s := by
  have h := gaussCDF_add_gaussCDF_neg s
  linarith

lemma gaussCDF_zero : gaussCDF 0 = 1 / 2 := by
  have h := gaussCDF_add_gaussCDF_neg 0
  rw [neg_zero] at h
  linarith

lemma gaussCDF_nonneg (s : ℝ) : 0 ≤ gaussCDF s :=
  mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Iic fun r _ => (Real.exp_pos _).le)

lemma gaussCDF_le_one (s : ℝ) : gaussCDF s ≤ 1 := by
  have h := gaussCDF_add_gaussCDF_neg s
  have h' := gaussCDF_nonneg (-s)
  linarith

lemma monotone_gaussCDF : Monotone gaussCDF := by
  intro a b hab
  unfold gaussCDF
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact setIntegral_mono_set (integrableOn_exp_neg_sq_real _)
    (Eventually.of_forall fun r => (Real.exp_pos _).le)
    (Eventually.of_forall fun r hr => Iic_subset_Iic.mpr hab hr)

lemma gaussCDF_eq_add_intervalIntegral (s : ℝ) :
    gaussCDF s = gaussCDF 0 + (1 / Real.sqrt Real.pi) * ∫ r in (0 : ℝ)..s, Real.exp (-r ^ 2) := by
  unfold gaussCDF
  rw [← intervalIntegral.integral_Iic_sub_Iic (integrableOn_exp_neg_sq_real _) (integrableOn_exp_neg_sq_real _)]
  ring

/-- `Φ₀'(s) = π^{-1/2} e^{-s²}`. -/
lemma hasDerivAt_gaussCDF (s : ℝ) :
    HasDerivAt gaussCDF ((1 / Real.sqrt Real.pi) * Real.exp (-s ^ 2)) s := by
  have hfun : gaussCDF = fun s => gaussCDF 0 +
      (1 / Real.sqrt Real.pi) * ∫ r in (0 : ℝ)..s, Real.exp (-r ^ 2) :=
    funext gaussCDF_eq_add_intervalIntegral
  have hcont : Continuous (fun r : ℝ => Real.exp (-r ^ 2)) := by fun_prop
  have h1 : HasDerivAt (fun u : ℝ => ∫ r in (0 : ℝ)..u, Real.exp (-r ^ 2)) (Real.exp (-s ^ 2)) s :=
    (hcont.integral_hasStrictDerivAt 0 s).hasDerivAt
  have h2 : HasDerivAt (fun u : ℝ => gaussCDF 0 +
      (1 / Real.sqrt Real.pi) * ∫ r in (0 : ℝ)..u, Real.exp (-r ^ 2))
      ((1 / Real.sqrt Real.pi) * Real.exp (-s ^ 2)) s :=
    (h1.const_mul (1 / Real.sqrt Real.pi)).const_add (gaussCDF 0)
  rw [hfun]
  exact h2

lemma continuous_gaussCDF : Continuous gaussCDF :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_gaussCDF s).continuousAt

lemma differentiable_gaussCDF : Differentiable ℝ gaussCDF :=
  fun s => (hasDerivAt_gaussCDF s).differentiableAt

lemma deriv_gaussCDF (s : ℝ) : deriv gaussCDF s = (1 / Real.sqrt Real.pi) * Real.exp (-s ^ 2) :=
  (hasDerivAt_gaussCDF s).deriv

/-- `Φ₀(s) → 1` as `s → +∞`. -/
lemma tendsto_gaussCDF_atTop : Tendsto gaussCDF atTop (𝓝 1) := by
  have hfun : gaussCDF = fun s => gaussCDF 0 +
      (1 / Real.sqrt Real.pi) * ∫ r in (0 : ℝ)..s, Real.exp (-r ^ 2) :=
    funext gaussCDF_eq_add_intervalIntegral
  have h1 : Tendsto (fun s : ℝ => ∫ r in (0 : ℝ)..s, Real.exp (-r ^ 2)) atTop
      (𝓝 (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2))) :=
    intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_exp_neg_sq_real _) tendsto_id
  have h2 : gaussCDF 0 + (1 / Real.sqrt Real.pi) * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2) = 1 := by
    have h := gaussCDF_add_gaussCDF_neg 0
    rw [neg_zero] at h
    have h' : gaussCDF 0 = (1 / Real.sqrt Real.pi) * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2) := by
      rw [gaussCDF_eq_Ioi 0, neg_zero]
    linarith
  have h3 : Tendsto (fun s : ℝ => gaussCDF 0 +
      (1 / Real.sqrt Real.pi) * ∫ r in (0 : ℝ)..s, Real.exp (-r ^ 2)) atTop
      (𝓝 (gaussCDF 0 + (1 / Real.sqrt Real.pi) * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2))) :=
    (h1.const_mul (1 / Real.sqrt Real.pi)).const_add (gaussCDF 0)
  rw [h2] at h3
  rw [hfun]
  exact h3

/-- `Φ₀(s) → 0` as `s → -∞`. -/
lemma tendsto_gaussCDF_atBot : Tendsto gaussCDF atBot (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => 1 - gaussCDF (-s)) atBot (𝓝 (1 - 1)) :=
    (tendsto_gaussCDF_atTop.comp tendsto_neg_atBot_atTop).const_sub 1
  rw [sub_self] at h
  refine h.congr fun s => ?_
  rw [gaussCDF_neg]; ring

/-! ### Half-line masses of the heat kernel -/

section HeatKernelHalfLine

variable {α t : ℝ}

/-- The heat kernel as a scaled Gaussian: with `c = 2√(αt)`,
`K_α(z,t) = π^{-1/2} c⁻¹ exp(-(c⁻¹ z)²)`. -/
lemma heatKernel_eq_scaled_gaussian (hα : 0 < α) (ht : 0 < t) (z : ℝ) :
    heatKernel α z t = (1 / Real.sqrt Real.pi) * (2 * Real.sqrt (α * t))⁻¹ *
      Real.exp (-((2 * Real.sqrt (α * t))⁻¹ * z) ^ 2) := by
  unfold heatKernel
  have hαt : 0 < α * t := mul_pos hα ht
  have hsq : Real.sqrt (α * t) ^ 2 = α * t := Real.sq_sqrt hαt.le
  have hs_pos : 0 < Real.sqrt (α * t) := Real.sqrt_pos.mpr hαt
  have h4 : Real.sqrt (4 * Real.pi * α * t) = Real.sqrt Real.pi * (2 * Real.sqrt (α * t)) := by
    rw [show 4 * Real.pi * α * t = Real.pi * (2 * Real.sqrt (α * t)) ^ 2 by
      rw [mul_pow, hsq]; ring]
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (by positivity)]
  rw [h4]
  congr 1
  · field_simp
  · congr 1
    rw [mul_pow, inv_pow, mul_pow, hsq]
    field_simp
    ring

/-- `∫_{y > a} K_α(x - y, t) dy = Φ₀((x - a)/(2√(αt)))`. -/
theorem setIntegral_heatKernel_Ioi (hα : 0 < α) (ht : 0 < t) (x a : ℝ) :
    ∫ y in Ioi a, heatKernel α (x - y) t = gaussCDF ((x - a) / (2 * Real.sqrt (α * t))) := by
  have hαt : 0 < α * t := mul_pos hα ht
  set c : ℝ := 2 * Real.sqrt (α * t) with hc
  have hc_pos : 0 < c := by positivity
  -- Step 1: substitute z = x - y, giving ∫_{z < x - a} K(z)
  have step1 : ∫ y in Ioi a, heatKernel α (x - y) t = ∫ z in Iio (x - a), heatKernel α z t := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio]
    have h := MeasureTheory.integral_sub_left_eq_self
      (fun z => Set.indicator (Iio (x - a)) (fun z => heatKernel α z t) z) volume x
    rw [← h]
    congr 1; ext y
    by_cases hy : a < y
    · rw [Set.indicator_of_mem (show y ∈ Ioi a from hy),
        Set.indicator_of_mem (show x - y ∈ Iio (x - a) from by
          simp only [mem_Iio]; linarith)]
    · rw [Set.indicator_of_notMem (show y ∉ Ioi a from hy),
        Set.indicator_of_notMem (show x - y ∉ Iio (x - a) from by
          simp only [mem_Iio, not_lt] at hy ⊢; linarith)]
  -- Step 2: reflect z ↦ -z (the kernel is even) to get ∫_{z > -(x - a)} K(z)
  have step2 : ∫ z in Iio (x - a), heatKernel α z t =
      ∫ z in Ioi (-(x - a)), heatKernel α z t := by
    rw [← integral_Iic_eq_integral_Iio]
    have h := integral_comp_neg_Iic (x - a) (fun z => heatKernel α z t)
    rw [← h]
    congr 1; ext z
    exact (heatKernel_even z).symm
  -- Step 3: rescale z = c r
  have step3 : ∫ z in Ioi (-(x - a)), heatKernel α z t =
      (1 / Real.sqrt Real.pi) * ∫ r in Ioi (-((x - a) / c)), Real.exp (-r ^ 2) := by
    have hK : ∀ z, heatKernel α z t =
        (1 / Real.sqrt Real.pi) * c⁻¹ * Real.exp (-(c⁻¹ * z) ^ 2) :=
      fun z => heatKernel_eq_scaled_gaussian hα ht z
    simp_rw [hK]
    rw [integral_const_mul]
    have h := integral_comp_mul_left_Ioi (fun r : ℝ => Real.exp (-r ^ 2)) (-(x - a))
      (inv_pos.mpr hc_pos)
    rw [h, smul_eq_mul, inv_inv]
    rw [show c⁻¹ * -(x - a) = -((x - a) / c) by field_simp]
    field_simp
  rw [step1, step2, step3, gaussCDF_eq_Ioi]

/-- `∫_{y ≥ a} K_α(x - y, t) dy = Φ₀((x - a)/(2√(αt)))`. -/
theorem setIntegral_heatKernel_Ici (hα : 0 < α) (ht : 0 < t) (x a : ℝ) :
    ∫ y in Ici a, heatKernel α (x - y) t = gaussCDF ((x - a) / (2 * Real.sqrt (α * t))) := by
  rw [integral_Ici_eq_integral_Ioi]; exact setIntegral_heatKernel_Ioi hα ht x a

/-- `∫_{y < a} K_α(x - y, t) dy = Φ₀((a - x)/(2√(αt)))`. -/
theorem setIntegral_heatKernel_Iio (hα : 0 < α) (ht : 0 < t) (x a : ℝ) :
    ∫ y in Iio a, heatKernel α (x - y) t = gaussCDF ((a - x) / (2 * Real.sqrt (α * t))) := by
  have hint : Integrable (fun y => heatKernel α (x - y) t) := integrable_heatKernel_slice hα ht x
  have hsplit := intervalIntegral.integral_Iio_add_Ici (μ := volume) (b := a) hint.integrableOn hint.integrableOn
  rw [heatKernel_mass_one_x_sub_y_even x hα ht, setIntegral_heatKernel_Ici hα ht x a] at hsplit
  rw [show (a - x) / (2 * Real.sqrt (α * t)) = -((x - a) / (2 * Real.sqrt (α * t))) by ring,
    gaussCDF_neg]
  linarith

/-- `∫_{y ≤ a} K_α(x - y, t) dy = Φ₀((a - x)/(2√(αt)))`. -/
theorem setIntegral_heatKernel_Iic (hα : 0 < α) (ht : 0 < t) (x a : ℝ) :
    ∫ y in Iic a, heatKernel α (x - y) t = gaussCDF ((a - x) / (2 * Real.sqrt (α * t))) := by
  rw [integral_Iic_eq_integral_Iio]; exact setIntegral_heatKernel_Iio hα ht x a

/-- The heat-kernel solution with step data `𝟙_{y < 0}` is `Φ₀(-x/(2√(αt)))`. -/
theorem heatConvolutionHK_indicator_Iio (hα : 0 < α) (ht : 0 < t) (x : ℝ) :
    heatConvolutionHK α (Set.indicator (Iio 0) fun _ => (1 : ℝ)) x t =
      gaussCDF (-x / (2 * Real.sqrt (α * t))) := by
  unfold heatConvolutionHK
  have h : (fun y => heatKernel α (x - y) t * Set.indicator (Iio 0) (fun _ => (1 : ℝ)) y) =
      Set.indicator (Iio 0) (fun y => heatKernel α (x - y) t) := by
    ext y
    by_cases hy : y ∈ Iio (0 : ℝ)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_one]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
  rw [h, integral_indicator measurableSet_Iio, setIntegral_heatKernel_Iio hα ht x 0, zero_sub]

/-- For fixed `x`, the heat-kernel solution with step data `𝟙_{y<0}` tends to `1/2` as
`t → ∞`. -/
theorem tendsto_heatConvolutionHK_indicator_Iio_atTop (hα : 0 < α) (x : ℝ) :
    Tendsto (fun t => heatConvolutionHK α (Set.indicator (Iio 0) fun _ => (1 : ℝ)) x t)
      atTop (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun t : ℝ => -x / (2 * Real.sqrt (α * t))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => 2 * Real.sqrt (α * t)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop hα)).const_mul_atTop two_pos
    exact tendsto_const_nhds.div_atTop h2
  have h3 : Tendsto (fun t : ℝ => gaussCDF (-x / (2 * Real.sqrt (α * t)))) atTop
      (𝓝 (gaussCDF 0)) :=
    (continuous_gaussCDF.tendsto 0).comp h1
  rw [gaussCDF_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (heatConvolutionHK_indicator_Iio hα ht x).symm

end HeatKernelHalfLine

/-! ### Smoothness and Lipschitz bound of `Φ₀` -/

open scoped ContDiff in
lemma contDiff_infty_gaussCDF : ContDiff ℝ ∞ gaussCDF := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨differentiable_gaussCDF, ?_⟩
  have h : deriv gaussCDF = fun s => (1 / Real.sqrt Real.pi) * Real.exp (-s ^ 2) :=
    funext deriv_gaussCDF
  rw [h]; fun_prop

lemma contDiff_gaussCDF (n : ℕ) : ContDiff ℝ n gaussCDF :=
  contDiff_infty_gaussCDF.of_le (WithTop.coe_le_coe.mpr le_top)

/-- `Φ₀` is `π^{-1/2}`-Lipschitz. -/
lemma abs_gaussCDF_sub_le (a b : ℝ) :
    |gaussCDF a - gaussCDF b| ≤ (1 / Real.sqrt Real.pi) * |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := gaussCDF)
    (f' := fun s => (1 / Real.sqrt Real.pi) * Real.exp (-s ^ 2)) (s := univ)
    (C := 1 / Real.sqrt Real.pi)
    (fun x _ => (hasDerivAt_gaussCDF x).hasDerivWithinAt)
    (fun x _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt Real.pi),
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])))
    convex_univ (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using h

/-! ### First moments of the heat kernel on half-lines (ramp data) -/

section HeatKernelFirstMoment

variable {α t : ℝ}

/-- `y ↦ K_α(x - y, t)` is integrable. -/
lemma integrable_heatKernel_sub_left (hα : 0 < α) (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => heatKernel α (x - y) t) := by
  have h := (integrable_heatKernel hα ht).comp_sub_right x
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  have := heatKernel_even (α := α) (t := t) (x - y)
  rw [neg_sub] at this
  exact this

/-- `y ↦ K_α(x - y, t)(y - x)` is integrable (Gaussian times a linear factor). -/
lemma integrable_heatKernel_sub_left_mul_sub (hα : 0 < α) (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => heatKernel α (x - y) t * (y - x)) := by
  have hb : 0 < 1 / (4 * α * t) := by positivity
  have h := ((integrable_mul_exp_neg_mul_sq hb).comp_sub_right x).const_mul
    (1 / Real.sqrt (4 * Real.pi * α * t))
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [heatKernel]
  have : -(1 / (4 * α * t)) * (y - x) ^ 2 = -(x - y) ^ 2 / (4 * α * t) := by ring
  rw [this]; ring

/-- `d/dy [-2αt K_α(x - y, t)] = K_α(x - y, t)(y - x)`. -/
lemma hasDerivAt_neg_heatKernel_sub_left (hα : 0 < α) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun y => -(2 * α * t) * heatKernel α (x - y) t)
      (heatKernel α (x - y) t * (y - x)) y := by
  simp only [heatKernel]
  have hαt : 0 < α * t := mul_pos hα ht
  have h1 : HasDerivAt (fun y => -(x - y) ^ 2 / (4 * α * t)) ((x - y) / (2 * α * t)) y := by
    have := (((hasDerivAt_id y).const_sub x).pow 2).neg.div_const (4 * α * t)
    refine this.congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp; ring
  have h2 := (Real.hasDerivAt_exp _).comp y h1
  have h3 := (h2.const_mul (1 / Real.sqrt (4 * Real.pi * α * t))).const_mul (-(2 * α * t))
  refine h3.congr_deriv ?_
  field_simp; ring

/-- `∫_{y > a} K_α(x - y, t)(y - x) dy = 2αt K_α(x - a, t)`. -/
theorem setIntegral_heatKernel_mul_sub_Ioi (hα : 0 < α) (ht : 0 < t) (x a : ℝ) :
    ∫ y in Ioi a, heatKernel α (x - y) t * (y - x) = 2 * α * t * heatKernel α (x - a) t := by
  have hcont : ContinuousWithinAt (fun y => -(2 * α * t) * heatKernel α (x - y) t) (Ici a) a :=
    (hasDerivAt_neg_heatKernel_sub_left hα ht x a).continuousAt.continuousWithinAt
  have hlim : Tendsto (fun y => -(2 * α * t) * heatKernel α (x - y) t) atTop (𝓝 0) := by
    have h0 : Tendsto (fun y : ℝ => (y - x) ^ 2) atTop atTop := by
      have := (tendsto_pow_atTop (two_ne_zero)).comp
        (tendsto_atTop_add_const_right atTop (-x) (tendsto_id (α := ℝ)))
      refine this.congr fun y => ?_
      simp [sub_eq_add_neg]
    have h1 : Tendsto (fun y : ℝ => (y - x) ^ 2 / (4 * α * t)) atTop atTop :=
      h0.atTop_div_const (by positivity)
    have h2 : Tendsto (fun y : ℝ => Real.exp (-((y - x) ^ 2 / (4 * α * t)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
    have h3 := h2.const_mul (-(2 * α * t) * (1 / Real.sqrt (4 * Real.pi * α * t)))
    rw [mul_zero] at h3
    refine h3.congr fun y => ?_
    simp only [heatKernel]
    rw [show -(x - y) ^ 2 / (4 * α * t) = -((y - x) ^ 2 / (4 * α * t)) by ring]; ring
  have := integral_Ioi_of_hasDerivAt_of_tendsto hcont
    (fun y _ => hasDerivAt_neg_heatKernel_sub_left hα ht x y)
    (integrable_heatKernel_sub_left_mul_sub hα ht x).integrableOn hlim
  rw [this]; ring

/-- **Heat-kernel solution with ramp data** `y 𝟙_{y > a}`:
`∫_{y > a} K_α(x - y, t) y dy = x Φ₀((x - a)/(2√(αt))) + 2αt K_α(x - a, t)`. -/
theorem setIntegral_heatKernel_mul_id_Ioi (hα : 0 < α) (ht : 0 < t) (x a : ℝ) :
    ∫ y in Ioi a, heatKernel α (x - y) t * y =
      x * gaussCDF ((x - a) / (2 * Real.sqrt (α * t))) + 2 * α * t * heatKernel α (x - a) t := by
  have h1 : (fun y => heatKernel α (x - y) t * y) =
      fun y => heatKernel α (x - y) t * x + heatKernel α (x - y) t * (y - x) := by
    funext y; ring
  rw [h1, integral_add ((integrable_heatKernel_sub_left hα ht x).integrableOn.mul_const x)
    (integrable_heatKernel_sub_left_mul_sub hα ht x).integrableOn,
    integral_mul_const, setIntegral_heatKernel_Ioi hα ht x a,
    setIntegral_heatKernel_mul_sub_Ioi hα ht x a, mul_comm]

end HeatKernelFirstMoment

end Heat
