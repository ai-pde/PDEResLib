import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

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

/-- `∫_ρ^1 (1 - ρ / s)^{-1/2} ds ≤ 2 (1 - ρ)^{1/2}` for `0 ≤ ρ < 1`. -/
theorem lintegral_ray_inv_weight_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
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
      · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h1.le).1 hi).mono_set
          Ioo_subset_Ioc_self
      · exact (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun s hs ↦
          Real.rpow_nonneg (by linarith [hs.1]) _)
    _ = _ := by
      congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1.le,
        intervalIntegral.integral_comp_sub_right (fun s ↦ s ^ (-(1 / 2) : ℝ)) ρ, sub_self,
        integral_rpow (Or.inl (by norm_num))]
      norm_num
      ring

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
  let ρ : E → ℝ := gauge Ω
  have hρ : Continuous ρ := continuous_gauge hc (ho.mem_nhds h0)
  have hρ0 (x : E) : 0 ≤ ρ x := gauge_nonneg x
  have hmem {x : E} : x ∈ Ω ↔ ρ x < 1 := mem_iff_gauge_lt_one hc ho h0
  have hρs {s : ℝ} (hs : 0 ≤ s) (x : E) : ρ (s • x) = s * ρ x := gauge_smul_of_nonneg hs x
  let W : ℝ → E → ℝ≥0∞ := fun p x ↦ ENNReal.ofReal ((1 - ρ x) ^ p)
  have hW (p : ℝ) : Measurable (W p) :=
    ((measurable_const.sub hρ.measurable).pow_const p).ennreal_ofReal
  have hWmul {x : E} (hx : x ∈ Ω) (p q : ℝ) : W p x * W q x = W (p + q) x := by
    have hp : 0 < 1 - ρ x := sub_pos.2 (hmem.1 hx)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _), ← Real.rpow_add hp]
  have hW0 {x : E} (hx : x ∈ Ω) : W 0 x = 1 := by
    simp only [W, Real.rpow_zero, ENNReal.ofReal_one]
  -- the Cauchy–Schwarz inequality on each ray
  have hray {x : E} (hx : x ∈ Ω) : (∫⁻ s in Ioo (1 / 2 : ℝ) 1, F (s • x)) ^ 2 ≤
      ∫⁻ s in Ioo (1 / 2 : ℝ) 1,
        ENNReal.ofReal 6 * W (-(1 / 2)) x * (W (3 / 2) (s • x) * F (s • x) ^ 2) := by
    have hsx {s : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) : s • x ∈ Ω := by
      rw [hmem, hρs (by linarith [hs.1])]
      nlinarith [hρ0 x, hmem.1 hx, hs.1, hs.2]
    have hm : Measurable fun s : ℝ ↦ s • x := measurable_id.smul_const x
    have hf : Measurable fun s : ℝ ↦ W (-(3 / 4)) (s • x) := (hW _).comp hm
    have hg : Measurable fun s : ℝ ↦ W (3 / 4) (s • x) * F (s • x) :=
      ((hW _).comp hm).mul (hF.comp hm)
    have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo (1 / 2 : ℝ) 1))
      Real.HolderConjugate.two_two hf.aemeasurable hg.aemeasurable
    have e1 : ∫⁻ s in Ioo (1 / 2 : ℝ) 1, F (s • x) = ∫⁻ s in Ioo (1 / 2 : ℝ) 1,
        ((fun s : ℝ ↦ W (-(3 / 4)) (s • x)) * fun s : ℝ ↦ W (3 / 4) (s • x) * F (s • x)) s := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      simp only [Pi.mul_apply]
      rw [← mul_assoc, hWmul (hsx hs), neg_add_cancel, hW0 (hsx hs), one_mul]
    have hsq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have e2 : ∫⁻ s in Ioo (1 / 2 : ℝ) 1, W (-(3 / 4)) (s • x) ^ (2 : ℝ) ≤
        ENNReal.ofReal 6 * W (-(1 / 2)) x := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      refine le_trans (le_of_eq ?_) (lintegral_ray_weight_le (hρ0 x) (hmem.1 hx))
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [ENNReal.rpow_two, sq, hWmul (hsx hs), ← hρs (by linarith [hs.1])]
      norm_num [W]
    rw [e1]
    refine (pow_le_pow_left₀ zero_le hCS 2).trans ?_
    have hm1 : Measurable fun s : ℝ ↦ W (3 / 2) (s • x) * F (s • x) ^ 2 :=
      ((hW _).comp hm).mul ((hF.comp hm).pow_const 2)
    rw [mul_pow, hsq, hsq, lintegral_const_mul _ hm1]
    refine mul_le_mul' e2 (le_of_eq ?_)
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [ENNReal.rpow_two, mul_pow, sq (W _ _), hWmul (hsx hs)]
    norm_num
  -- the integral in the variable `y = s x`
  let K : ℝ → E → ℝ≥0∞ := fun s y ↦
    (Ω.indicator (W (-(1 / 2))) (s⁻¹ • y)) * (W (3 / 2) y * F y ^ 2)
  have hK : Measurable (Function.uncurry K) := by
    have h1 : Measurable fun p : ℝ × E ↦ p.1⁻¹ • p.2 := measurable_fst.inv.smul measurable_snd
    exact (((hW _).indicator ho.measurableSet).comp h1).mul
      ((((hW _).mul (hF.pow_const 2))).comp measurable_snd)
  have hKs {s : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) :
      ∫⁻ x in Ω, W (-(1 / 2)) x * (W (3 / 2) (s • x) * F (s • x) ^ 2) ∂μ ≤
        ENNReal.ofReal (2 ^ n) * ∫⁻ y, K s y ∂μ := by
    have hs0 : 0 < s := by linarith [hs.1]
    have hKm : Measurable (K s) := hK.comp measurable_prodMk_left
    have h := lintegral_comp_smul_eq (μ := μ) hs0 (K s) hKm
    have e : ∫⁻ x in Ω, W (-(1 / 2)) x * (W (3 / 2) (s • x) * F (s • x) ^ 2) ∂μ =
        ∫⁻ x, K s (s • x) ∂μ := by
      rw [← lintegral_indicator ho.measurableSet]
      refine lintegral_congr fun x ↦ ?_
      simp only [K, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
      by_cases hx : x ∈ Ω
      · simp only [indicator_of_mem hx]
      · simp only [indicator_of_notMem hx, zero_mul]
    rw [e, h]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [← inv_pow]
    refine pow_le_pow_left₀ (inv_nonneg.2 hs0.le) ?_ n
    rw [inv_le_comm₀ hs0 (by norm_num)]
    linarith [hs.1]
  have hKy (y : E) : ∫⁻ s in Ioo (1 / 2 : ℝ) 1, K s y ≤
      Ω.indicator (fun y ↦ ENNReal.ofReal 2 * (ENNReal.ofReal (1 - ρ y) ^ 2 * F y ^ 2)) y := by
    have h1 {s : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) : ρ (s⁻¹ • y) = ρ y / s := by
      rw [hρs (inv_nonneg.2 (by linarith [hs.1])), inv_mul_eq_div]
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy]
      have h2 : ∀ s ∈ Ioo (1 / 2 : ℝ) 1, K s y ≤ (Ioo (ρ y) 1).indicator
          (fun s ↦ ENNReal.ofReal ((1 - ρ y / s) ^ (-(1 / 2) : ℝ))) s *
            (W (3 / 2) y * F y ^ 2) := fun s hs ↦ by
        refine mul_le_mul_left ?_ _
        by_cases h : s⁻¹ • y ∈ Ω
        · have h3 : ρ y < s := by
            rwa [hmem, h1 hs, div_lt_one (by linarith [hs.1])] at h
          rw [indicator_of_mem h, indicator_of_mem (show s ∈ Ioo (ρ y) 1 from ⟨h3, hs.2⟩)]
          simp only [W, h1 hs, le_refl]
        · rw [indicator_of_notMem h]
          exact zero_le
      refine (setLIntegral_mono' measurableSet_Ioo h2).trans
        ((setLIntegral_le_lintegral _ _).trans ?_)
      have hm : Measurable fun s ↦ ENNReal.ofReal ((1 - ρ y / s) ^ (-(1 / 2) : ℝ)) := by fun_prop
      rw [lintegral_mul_const _ (hm.indicator measurableSet_Ioo),
        lintegral_indicator measurableSet_Ioo]
      refine (mul_le_mul_left (lintegral_ray_inv_weight_le (hρ0 y) (hmem.1 hy)) _).trans
        (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by norm_num)]
      have h3 := hWmul hy (1 / 2) (3 / 2)
      have h4 : W (1 / 2 + 3 / 2) y = ENNReal.ofReal (1 - ρ y) ^ 2 := by
        rw [← ENNReal.ofReal_pow (sub_nonneg.2 (hmem.1 hy).le)]
        norm_num [W]
      rw [← h4, ← h3]
      simp only [W]
      ring
    · rw [indicator_of_notMem hy, nonpos_iff_eq_zero]
      refine setLIntegral_eq_zero measurableSet_Ioo fun s hs ↦ ?_
      have h : s⁻¹ • y ∉ Ω := by
        rw [hmem, h1 hs, not_lt, le_div_iff₀ (by linarith [hs.1])]
        linarith [not_lt.1 (hmem.not.1 hy), hs.2]
      change K s y = 0
      simp only [K, indicator_of_notMem h, zero_mul]
  have hm2 : Measurable (Function.uncurry fun (x : E) (s : ℝ) ↦
      ENNReal.ofReal 6 * W (-(1 / 2)) x * (W (3 / 2) (s • x) * F (s • x) ^ 2)) := by
    have h1 : Measurable fun p : E × ℝ ↦ p.2 • p.1 := measurable_snd.smul measurable_fst
    exact (((hW _).comp measurable_fst).const_mul _).mul
      (((hW _).mul (hF.pow_const 2)).comp h1)
  calc
    _ ≤ ∫⁻ x in Ω, (∫⁻ s in Ioo (1 / 2 : ℝ) 1,
        ENNReal.ofReal 6 * W (-(1 / 2)) x * (W (3 / 2) (s • x) * F (s • x) ^ 2)) ∂μ :=
      setLIntegral_mono' ho.measurableSet fun x hx ↦ hray hx
    _ = ∫⁻ s in Ioo (1 / 2 : ℝ) 1, ∫⁻ x in Ω,
        ENNReal.ofReal 6 * W (-(1 / 2)) x * (W (3 / 2) (s • x) * F (s • x) ^ 2) ∂μ :=
      lintegral_lintegral_swap hm2.aemeasurable
    _ ≤ ∫⁻ s in Ioo (1 / 2 : ℝ) 1,
        ENNReal.ofReal 6 * (ENNReal.ofReal (2 ^ n) * ∫⁻ y, K s y ∂μ) := by
      refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
      simp only [mul_assoc]
      have hm3 : Measurable fun x ↦ W (-(1 / 2)) x * (W (3 / 2) (s • x) * F (s • x) ^ 2) :=
        (hW _).mul (((hW _).mul (hF.pow_const 2)).comp (measurable_const_smul s))
      rw [lintegral_const_mul _ hm3]
      exact mul_le_mul_right (hKs hs) _
    _ = ENNReal.ofReal 6 * (ENNReal.ofReal (2 ^ n) *
        ∫⁻ y, (∫⁻ s in Ioo (1 / 2 : ℝ) 1, K s y) ∂μ) := by
      have hm4 : Measurable fun s ↦ ∫⁻ y, K s y ∂μ := hK.lintegral_prod_right'
      rw [lintegral_const_mul _ (hm4.const_mul _), lintegral_const_mul _ hm4,
        lintegral_lintegral_swap hK.aemeasurable]
    _ ≤ ENNReal.ofReal 6 * (ENNReal.ofReal (2 ^ n) *
        ∫⁻ y, Ω.indicator
          (fun y ↦ ENNReal.ofReal 2 * (ENNReal.ofReal (1 - ρ y) ^ 2 * F y ^ 2)) y ∂μ) := by
      exact mul_le_mul_right (mul_le_mul_right (lintegral_mono hKy) _) _
    _ = _ := by
      have hm5 : Measurable fun y ↦ ENNReal.ofReal (1 - ρ y) ^ 2 * F y ^ 2 := by
        have := hρ.measurable
        fun_prop
      rw [lintegral_indicator ho.measurableSet, lintegral_const_mul _ hm5, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      rw [show (6 : ℝ) * 2 ^ n * 2 = 12 * 2 ^ n by ring]

end PDEResLib
