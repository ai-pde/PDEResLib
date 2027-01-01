import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PDEResLib.Toolkit.MeasureTheory.Integrals.DyadicShellWeightedBound
import PDEResLib.Toolkit.MeasureTheory.Kernels.VolterraKernelL2Bound

/-!
# A Hardy inequality along rays in a convex set

Let `Ω` be an open convex set containing the ball `B(0, r)`, with gauge `ρ`, so that
`Ω = {ρ < 1}`. The function `1 - ρ` is comparable from below with the distance to the boundary:
`B(x, r (1 - ρ x)) ⊆ Ω`. We prove two inequalities with this weight, for nonnegative measurable
functions and a Haar measure. They are used in the proof of Korn's second inequality.

## Main results

* `PDEResLib.lintegral_sq_lintegral_ray_le`: **Hardy's inequality along rays**,
  `∫_Ω (∫_{1/2}^1 F(s x) ds)² dx ≤ C ∫_Ω (1 - ρ)² F²`, with `C` depending only on the dimension.
* `PDEResLib.lintegral_ball_average_le`: the averages over the balls `B(x, r (1 - ρ x) / 2)` are
  bounded on `L¹(Ω)`.
-/

open MeasureTheory Set Filter Topology Module Metric
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### Two integrals over the ray -/

/-- `∫_{1/2}^1 (1 - s ρ)^{-3/2} ds ≤ 6 (1 - ρ)^{-1/2}` for `0 ≤ ρ < 1`. -/
theorem lintegral_ray_weight_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal ((1 - s * ρ) ^ (-(3 / 2) : ℝ)) ≤
      ENNReal.ofReal (6 * (1 - ρ) ^ (-(1 / 2) : ℝ)) := by
  have ha : 0 < 1 - ρ := by linarith
  have hd (s : ℝ) (hs : s ∈ uIcc (1 / 2 : ℝ) 1) :
      HasDerivAt (fun s ↦ 6 * (2 - ρ - s) ^ (-(1 / 2) : ℝ))
        (3 * (2 - ρ - s) ^ (-(3 / 2) : ℝ)) s := by
    rw [uIcc_of_le (by norm_num)] at hs
    have hp : 0 < 2 - ρ - s := by linarith [hs.2]
    have h := (((hasDerivAt_id s).const_sub (2 - ρ)).rpow_const (p := (-(1 / 2) : ℝ))
      (Or.inl hp.ne')).const_mul 6
    refine h.congr_deriv ?_
    rw [show (-(1 / 2) : ℝ) - 1 = -(3 / 2) by norm_num]
    simp only [id]
    ring
  have hc : ContinuousOn (fun s ↦ 3 * (2 - ρ - s) ^ (-(3 / 2) : ℝ)) (uIcc (1 / 2 : ℝ) 1) := by
    rw [uIcc_of_le (by norm_num)]
    exact continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun s hs ↦
      Or.inl (by linarith [hs.2] : 0 < 2 - ρ - s).ne')
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  have hle : ∀ s ∈ Ioo (1 / 2 : ℝ) 1,
      (1 - s * ρ) ^ (-(3 / 2) : ℝ) ≤ 3 * (2 - ρ - s) ^ (-(3 / 2) : ℝ) := fun s hs ↦ by
    have hp : 0 < 2 - ρ - s := by linarith [hs.2]
    have hb : (2 - ρ - s) / 2 ≤ 1 - s * ρ := by
      nlinarith [mul_nonneg h0 (sub_nonneg.2 hs.2.le),
        mul_nonneg (by linarith [hs.1] : 0 ≤ s) ha.le]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hb (by norm_num)).trans ?_
    rw [Real.div_rpow hp.le (by norm_num), div_eq_mul_inv, mul_comm,
      ← Real.rpow_neg (by norm_num), neg_neg]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hp.le _)
    refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc
    _ ≤ ∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (3 * (2 - ρ - s) ^ (-(3 / 2) : ℝ)) :=
      setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ENNReal.ofReal_le_ofReal (hle s hs)
    _ = ENNReal.ofReal (∫ s in Ioo (1 / 2 : ℝ) 1, 3 * (2 - ρ - s) ^ (-(3 / 2) : ℝ)) := by
      refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
      · rw [uIcc_of_le (by norm_num)] at hc
        exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      · refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun s hs ↦ ?_)
        have hp : 0 ≤ 2 - ρ - s := by linarith [hs.2]
        exact mul_nonneg (by norm_num) (Real.rpow_nonneg hp _)
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num), hint,
        show 2 - ρ - 1 = 1 - ρ by ring]
      have : 0 ≤ (2 - ρ - 1 / 2) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
      linarith

/-- `∫_ρ^1 (1 - ρ / s)^{-1/2} ds ≤ 2 (1 - ρ)^{1/2}` for `0 ≤ ρ ≤ 1`. -/
theorem lintegral_ray_inv_weight_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ∫⁻ s in Ioo ρ 1, ENNReal.ofReal ((1 - ρ / s) ^ (-(1 / 2) : ℝ)) ≤
      ENNReal.ofReal (2 * (1 - ρ) ^ (1 / 2 : ℝ)) := by
  have hle : ∀ s ∈ Ioo ρ 1, (1 - ρ / s) ^ (-(1 / 2) : ℝ) ≤ (s - ρ) ^ (-(1 / 2) : ℝ) :=
    fun s hs ↦ by
    have hs0 : 0 < s := h0.trans_lt hs.1
    refine Real.rpow_le_rpow_of_nonpos (by linarith [hs.1]) ?_ (by norm_num)
    rw [show 1 - ρ / s = (s - ρ) / s by field_simp]
    exact le_div_self (by linarith [hs.1]) hs0 hs.2.le
  have hi : IntervalIntegrable (fun s ↦ (s - ρ) ^ (-(1 / 2) : ℝ)) volume ρ 1 := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 - ρ)
      (r := (-(1 / 2) : ℝ)) (by norm_num)).comp_sub_right ρ
    simpa using h
  calc
    _ ≤ ∫⁻ s in Ioo ρ 1, ENNReal.ofReal ((s - ρ) ^ (-(1 / 2) : ℝ)) :=
      setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ENNReal.ofReal_le_ofReal (hle s hs)
    _ = ENNReal.ofReal (∫ s in Ioo ρ 1, (s - ρ) ^ (-(1 / 2) : ℝ)) := by
      refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
      · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h1).1 hi).mono_set
          Ioo_subset_Ioc_self
      · exact (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun s hs ↦
          Real.rpow_nonneg (by linarith [hs.1]) _)
    _ = _ := by
      congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1,
        intervalIntegral.integral_comp_sub_right (fun s ↦ s ^ (-(1 / 2) : ℝ)) ρ, sub_self,
        integral_rpow (Or.inl (by norm_num))]
      norm_num
      ring

/-- **Weighted Cauchy–Schwarz inequality on a ray**: for `0 ≤ ρ < 1`,
`(∫_{1/2}^1 G)² ≤ 6 (1 - ρ)^{-1/2} ∫_{1/2}^1 (1 - s ρ)^{3/2} G(s)² ds`. -/
theorem sq_lintegral_ray_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {G : ℝ → ℝ≥0∞}
    (hG : Measurable G) : (∫⁻ s in Ioo (1 / 2 : ℝ) 1, G s) ^ 2 ≤
      ENNReal.ofReal (6 * (1 - ρ) ^ (-(1 / 2) : ℝ)) *
        ∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal ((1 - s * ρ) ^ (3 / 2 : ℝ)) * G s ^ 2 := by
  have hone : ∀ s ∈ Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal ((1 - s * ρ) ^ (-(3 / 2) : ℝ)) *
      ENNReal.ofReal ((1 - s * ρ) ^ (3 / 2 : ℝ)) = 1 := fun s hs ↦ by
    have hp : 0 < 1 - s * ρ := by nlinarith [hs.1, hs.2]
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero,
      ENNReal.ofReal_one]
  have hCS := VolterraKernel.lintegral_mul_sq_le (volume.restrict (Ioo (1 / 2 : ℝ) 1))
    (k := fun s ↦ ENNReal.ofReal ((1 - s * ρ) ^ (-(3 / 2) : ℝ)))
    (H := fun s ↦ ENNReal.ofReal ((1 - s * ρ) ^ (3 / 2 : ℝ)) * G s) (by fun_prop) (by fun_prop)
  refine (le_of_eq ?_).trans
    (hCS.trans (mul_le_mul' (lintegral_ray_weight_le h0 h1) (le_of_eq ?_)))
  · congr 1
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    simp [← mul_assoc, hone s hs]
  · refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    simp [mul_pow, sq (ENNReal.ofReal _), ← mul_assoc, hone s hs]

/-! ### The gauge of a convex open set -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E} {r : ℝ}

/-- An open convex set containing `0` is the set where its gauge is less than `1`. -/
theorem mem_iff_gauge_lt_one (hc : Convex ℝ Ω) (ho : IsOpen Ω) (h0 : (0 : E) ∈ Ω) {x : E} :
    x ∈ Ω ↔ gauge Ω x < 1 := by
  conv_lhs => rw [← setOfPred_gauge_lt_one_eq_self_of_isOpen hc h0 ho]
  rfl

/-- `r |ρ x - ρ y| ≤ ‖x - y‖` for the gauge `ρ` of a convex set containing `B(0, r)`. -/
theorem mul_abs_gauge_sub_le (hc : Convex ℝ Ω) (hr : 0 < r) (hB : ball 0 r ⊆ Ω) (x y : E) :
    r * |gauge Ω x - gauge Ω y| ≤ ‖x - y‖ := by
  have h := (hc.lipschitzWith_gauge (r := ⟨r, hr.le⟩) hr hB).dist_le_mul x y
  rw [Real.dist_eq, dist_eq_norm] at h
  have h' : |gauge Ω x - gauge Ω y| ≤ r⁻¹ * ‖x - y‖ := h
  calc
    _ ≤ r * (r⁻¹ * ‖x - y‖) := mul_le_mul_of_nonneg_left h' hr.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

/-- The ball `B(x, r (1 - ρ x))` is contained in `Ω`. -/
theorem ball_subset_of_gauge (hc : Convex ℝ Ω) (ho : IsOpen Ω) (hr : 0 < r) (hB : ball 0 r ⊆ Ω)
    (x : E) : ball x (r * (1 - gauge Ω x)) ⊆ Ω := fun y hy ↦ by
  rw [mem_iff_gauge_lt_one hc ho (hB (mem_ball_self hr))]
  have h := (mul_abs_gauge_sub_le hc hr hB y x).trans_lt (mem_ball_iff_norm.1 hy)
  have := lt_of_mul_lt_mul_left h hr.le
  linarith [le_abs_self (gauge Ω y - gauge Ω x)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-! ### Averages over balls -/

/-- **Averages over the balls `B(x, r (1 - ρ x) / 2)` are bounded on `L¹(Ω)`.** -/
theorem lintegral_ball_average_le (hc : Convex ℝ Ω) (ho : IsOpen Ω) (hr : 0 < r)
    (hB : ball 0 r ⊆ Ω) {H : E → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x in Ω, ENNReal.ofReal ((r * (1 - gauge Ω x)) ^ finrank ℝ E)⁻¹ *
        ∫⁻ y in ball x (r * (1 - gauge Ω x) / 2), H y ∂μ ∂μ ≤
      ENNReal.ofReal ((3 / 2) ^ finrank ℝ E) * μ (ball 0 1) * ∫⁻ y in Ω, H y ∂μ := by
  set n := finrank ℝ E
  let R : E → ℝ := fun x ↦ r * (1 - gauge Ω x)
  have h0 : (0 : E) ∈ Ω := hB (mem_ball_self hr)
  have hg : Continuous (gauge Ω) := continuous_gauge hc (ho.mem_nhds h0)
  have hR : Continuous R := continuous_const.mul (continuous_const.sub hg)
  have hRpos {x : E} (hx : x ∈ Ω) : 0 < R x :=
    mul_pos hr (sub_pos.2 ((mem_iff_gauge_lt_one hc ho h0).1 hx))
  have hlip (x y : E) : |R x - R y| ≤ ‖x - y‖ := by
    have h := mul_abs_gauge_sub_le hc hr hB x y
    have e : R x - R y = -(r * (gauge Ω x - gauge Ω y)) := by simp only [R]; ring
    rwa [e, abs_neg, abs_mul, abs_of_pos hr]
  let k : E → E → ℝ≥0∞ := fun x y ↦ {p : E × E | dist p.2 p.1 < R p.1 / 2}.indicator
    (fun p ↦ ENNReal.ofReal (R p.1 ^ n)⁻¹ * H p.2) (x, y)
  have hk : Measurable (Function.uncurry k) :=
    (((hR.measurable.comp measurable_fst).pow_const n).inv.ennreal_ofReal.mul
      (hH.comp measurable_snd)).indicator
      (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have hkey {x y : E} (hx : x ∈ Ω) : k x y ≤ (Ω.indicator (fun y ↦ (ball y (R y)).indicator
      (fun _ ↦ ENNReal.ofReal ((3 / 2) ^ n * (R y ^ n)⁻¹) * H y) x)) y := by
    by_cases h : dist y x < R x / 2
    · have hxy := hlip x y
      rw [← dist_eq_norm, dist_comm] at hxy
      have h1 := abs_le.1 hxy
      have hy : y ∈ Ω := ball_subset_of_gauge hc ho hr hB x (mem_ball.2 (h.trans
        (half_lt_self (hRpos hx))))
      have hxb : x ∈ ball y (R y) := by
        rw [mem_ball, dist_comm]
        linarith [h1.2]
      have e : k x y = ENNReal.ofReal (R x ^ n)⁻¹ * H y := indicator_of_mem (by exact h) _
      rw [e, indicator_of_mem hy, indicator_of_mem hxb]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      rw [← inv_pow, ← inv_pow, ← mul_pow]
      refine pow_le_pow_left₀ (inv_nonneg.2 (hRpos hx).le) ?_ n
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (hRpos hx) (hRpos hy)]
      linarith [h1.1]
    · have e : k x y = 0 := indicator_of_notMem (by exact h) _
      rw [e]
      exact zero_le
  have e1 (x : E) : ENNReal.ofReal (R x ^ n)⁻¹ * ∫⁻ y in ball x (R x / 2), H y ∂μ =
      ∫⁻ y, k x y ∂μ := by
    rw [← lintegral_const_mul _ hH, ← lintegral_indicator measurableSet_ball]
    rfl
  calc
    _ = ∫⁻ x in Ω, ∫⁻ y, k x y ∂μ ∂μ := lintegral_congr fun x ↦ e1 x
    _ = ∫⁻ y, ∫⁻ x in Ω, k x y ∂μ ∂μ := lintegral_lintegral_swap hk.aemeasurable
    _ ≤ ∫⁻ y, Ω.indicator (fun y ↦ ENNReal.ofReal ((3 / 2) ^ n) * μ (ball 0 1) * H y) y ∂μ := by
      refine lintegral_mono fun y ↦ ?_
      refine (setLIntegral_mono' ho.measurableSet fun x hx ↦ hkey hx).trans ?_
      by_cases hy : y ∈ Ω
      · simp only [indicator_of_mem hy]
        refine (setLIntegral_le_lintegral _ _).trans ?_
        rw [lintegral_indicator measurableSet_ball, setLIntegral_const,
          Measure.addHaar_ball_of_pos μ y (hRpos hy), ENNReal.ofReal_mul (by positivity)]
        have : ENNReal.ofReal (R y ^ n)⁻¹ * ENNReal.ofReal (R y ^ n) = 1 := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg (hRpos hy).le _)),
            inv_mul_cancel₀ (pow_pos (hRpos hy) _).ne', ENNReal.ofReal_one]
        refine le_of_eq ?_
        calc
          _ = ENNReal.ofReal ((3 / 2) ^ n) * μ (ball 0 1) * H y *
              (ENNReal.ofReal (R y ^ n)⁻¹ * ENNReal.ofReal (R y ^ n)) := by ring
          _ = _ := by rw [this, mul_one]
      · simp [indicator_of_notMem hy]
    _ = _ := by rw [lintegral_indicator ho.measurableSet, lintegral_const_mul _ hH]

/-! ### Hardy's inequality along rays -/

/-- The change of variables `y = s x`, `s > 0`, for nonnegative functions. -/
theorem lintegral_comp_smul_eq {s : ℝ} (hs : 0 < s) (φ : E → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x, φ (s • x) ∂μ = ENNReal.ofReal (s ^ finrank ℝ E)⁻¹ * ∫⁻ y, φ y ∂μ := by
  rw [← lintegral_map hφ (measurable_const_smul s), Measure.map_addHaar_smul μ hs.ne',
    lintegral_smul_measure, smul_eq_mul, abs_of_nonneg (by positivity)]

/-- **Hardy's inequality along rays**: for `Ω` open and convex with gauge `ρ`, `0 ∈ Ω`, and
`F ≥ 0` measurable, `∫_Ω (∫_{1/2}^1 F(s x) ds)² dx ≤ 12 · 2ⁿ ∫_Ω (1 - ρ)² F²`. -/
theorem lintegral_sq_lintegral_ray_le (hc : Convex ℝ Ω) (ho : IsOpen Ω) (h0 : (0 : E) ∈ Ω)
    {F : E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in Ω, (∫⁻ s in Ioo (1 / 2 : ℝ) 1, F (s • x)) ^ 2 ∂μ ≤
      ENNReal.ofReal (12 * 2 ^ finrank ℝ E) *
        ∫⁻ y in Ω, ENNReal.ofReal (1 - gauge Ω y) ^ 2 * F y ^ 2 ∂μ := by
  set n := finrank ℝ E
  set ρ : E → ℝ := gauge Ω
  have hρ : Measurable ρ := (continuous_gauge hc (ho.mem_nhds h0)).measurable
  have hmem {x : E} : x ∈ Ω ↔ ρ x < 1 := mem_iff_gauge_lt_one hc ho h0
  have hρs {s : ℝ} (hs : 0 ≤ s) (x : E) : ρ (s • x) = s * ρ x := gauge_smul_of_nonneg hs x
  set Φ : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((1 - ρ y) ^ (3 / 2 : ℝ)) * F y ^ 2
  have hΦ : Measurable Φ := by fun_prop
  -- the kernel after the change of variables `y = s x`
  let w : ℝ → E → ℝ≥0∞ := fun s y ↦ {p : ℝ × E | ρ p.2 < p.1}.indicator
    (fun p ↦ ENNReal.ofReal ((1 - ρ p.2 / p.1) ^ (-(1 / 2) : ℝ))) (s, y)
  have hw : Measurable (Function.uncurry w) := Measurable.indicator (by fun_prop)
    (measurableSet_lt (by fun_prop) (by fun_prop))
  have hK : Measurable (Function.uncurry fun s y ↦ w s y * Φ y) :=
    hw.mul (hΦ.comp measurable_snd)
  have hsub {s : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) :
      ∫⁻ x in Ω, ENNReal.ofReal (6 * (1 - ρ x) ^ (-(1 / 2) : ℝ)) * Φ (s • x) ∂μ ≤
        ENNReal.ofReal (6 * 2 ^ n) * ∫⁻ y, w s y * Φ y ∂μ := by
    have hs0 : 0 < s := by linarith [hs.1]
    have hKm : Measurable fun y ↦ w s y * Φ y := hK.of_uncurry_left
    have e : ∫⁻ x in Ω, ENNReal.ofReal (6 * (1 - ρ x) ^ (-(1 / 2) : ℝ)) * Φ (s • x) ∂μ =
        ENNReal.ofReal 6 * ∫⁻ x, w s (s • x) * Φ (s • x) ∂μ := by
      rw [← lintegral_indicator ho.measurableSet,
        ← lintegral_const_mul _ (show Measurable fun x ↦ w s (s • x) * Φ (s • x) from
          hKm.comp (measurable_const_smul s))]
      refine lintegral_congr fun x ↦ ?_
      have hx : ρ (s • x) < s ↔ x ∈ Ω := by rw [hρs hs0.le, hmem, mul_lt_iff_lt_one_right hs0]
      by_cases hxΩ : x ∈ Ω
      · have hw' : w s (s • x) = ENNReal.ofReal ((1 - ρ x) ^ (-(1 / 2) : ℝ)) := by
          simp only [w]
          rw [indicator_of_mem (show (s, s • x) ∈ {p : ℝ × E | ρ p.2 < p.1} from hx.2 hxΩ),
            hρs hs0.le, mul_div_cancel_left₀ _ hs0.ne']
        rw [indicator_of_mem hxΩ, hw', ENNReal.ofReal_mul (by norm_num), mul_assoc]
      · have hw' : w s (s • x) = 0 := indicator_of_notMem (by exact fun h ↦ hxΩ (hx.1 h)) _
        rw [indicator_of_notMem hxΩ, hw', zero_mul, mul_zero]
    rw [e, lintegral_comp_smul_eq hs0 _ hKm, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    gcongr
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.2 hs0.le) (inv_le_of_inv_le₀ two_pos (by linarith [hs.1])) n
  have hw1 (y : E) : (∫⁻ s in Ioo (1 / 2 : ℝ) 1, w s y) * Φ y ≤
      Ω.indicator (fun y ↦ ENNReal.ofReal 2 * (ENNReal.ofReal (1 - ρ y) ^ 2 * F y ^ 2)) y := by
    have h1 : ∫⁻ s in Ioo (1 / 2 : ℝ) 1, w s y ≤
        ∫⁻ s in Ioo (ρ y) 1, ENNReal.ofReal ((1 - ρ y / s) ^ (-(1 / 2) : ℝ)) := by
      change ∫⁻ s in Ioo (1 / 2 : ℝ) 1, (Ioi (ρ y)).indicator
        (fun s ↦ ENNReal.ofReal ((1 - ρ y / s) ^ (-(1 / 2) : ℝ))) s ≤ _
      rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
      exact lintegral_mono_set fun s hs ↦ ⟨hs.1, hs.2.2⟩
    by_cases hy : y ∈ Ω
    · have hp : 0 < 1 - ρ y := sub_pos.2 (hmem.1 hy)
      rw [indicator_of_mem hy]
      refine (mul_le_mul_left (h1.trans (lintegral_ray_inv_weight_le (gauge_nonneg y)
        (hmem.1 hy).le)) _).trans_eq ?_
      simp only [Φ]
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_pow hp.le, ← ENNReal.ofReal_mul zero_le_two, mul_assoc 2,
        ← Real.rpow_add hp]
      norm_num
    · rw [Ioo_eq_empty (hmem.not.1 hy), Measure.restrict_empty, lintegral_zero_measure,
        nonpos_iff_eq_zero] at h1
      rw [h1, zero_mul]
      exact zero_le
  have hm : Measurable (Function.uncurry fun (x : E) (s : ℝ) ↦
      ENNReal.ofReal (6 * (1 - ρ x) ^ (-(1 / 2) : ℝ)) * Φ (s • x)) := by fun_prop
  calc
    _ ≤ ∫⁻ x in Ω, (∫⁻ s in Ioo (1 / 2 : ℝ) 1,
        ENNReal.ofReal (6 * (1 - ρ x) ^ (-(1 / 2) : ℝ)) * Φ (s • x)) ∂μ := by
      refine setLIntegral_mono' ho.measurableSet fun x hx ↦ ?_
      rw [lintegral_const_mul _ (by fun_prop)]
      refine (sq_lintegral_ray_le (gauge_nonneg x) (hmem.1 hx) (by fun_prop)).trans_eq ?_
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      simp only [Φ, hρs (by linarith [hs.1] : 0 ≤ s)]
      rfl
    _ = ∫⁻ s in Ioo (1 / 2 : ℝ) 1, ∫⁻ x in Ω,
        ENNReal.ofReal (6 * (1 - ρ x) ^ (-(1 / 2) : ℝ)) * Φ (s • x) ∂μ :=
      lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (6 * 2 ^ n) * ∫⁻ y, w s y * Φ y ∂μ :=
      setLIntegral_mono' measurableSet_Ioo fun s hs ↦ hsub hs
    _ = ENNReal.ofReal (6 * 2 ^ n) * ∫⁻ y, (∫⁻ s in Ioo (1 / 2 : ℝ) 1, w s y) * Φ y ∂μ := by
      have hKi : Measurable fun s ↦ ∫⁻ y, w s y * Φ y ∂μ := hK.lintegral_prod_right'
      rw [lintegral_const_mul _ hKi, lintegral_lintegral_swap hK.aemeasurable]
      congr 1
      exact lintegral_congr fun y ↦ lintegral_mul_const _ hw.of_uncurry_right
    _ ≤ ENNReal.ofReal (6 * 2 ^ n) * ∫⁻ y, Ω.indicator
          (fun y ↦ ENNReal.ofReal 2 * (ENNReal.ofReal (1 - ρ y) ^ 2 * F y ^ 2)) y ∂μ := by
      gcongr with y
      exact hw1 y
    _ = _ := by
      rw [lintegral_indicator ho.measurableSet, lintegral_const_mul _ (by fun_prop), ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), show (6 : ℝ) * 2 ^ n * 2 = 12 * 2 ^ n by ring]

end PDEResLib
