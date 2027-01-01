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
* `PDEResLib.lintegral_mul_lintegral_comp_smul_eq`: integration along rays as an integral over the
  dilations `y = s x`.
* `PDEResLib.lintegral_ball_average_le`: the averages over the balls `B(x, r (1 - ρ x) / 2)` are
  bounded on `L¹(Ω)`; `PDEResLib.lintegral_ball_average_le_of_lipschitz` is the same for balls
  `B(x, R x / 2)` with a `1`-Lipschitz radius `R`.
-/

open MeasureTheory Set Filter Topology Module Metric
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### Two integrals over the ray -/

/-- `∫_{(a, b)} f`, as a Lebesgue integral in `[0, ∞]`, is the interval integral of `f ≥ 0`. -/
private theorem lintegral_Ioo_ofReal_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hi : IntervalIntegrable f volume a b) (h0 : ∀ s ∈ Ioo a b, 0 ≤ f s) :
    ∫⁻ s in Ioo a b, ENNReal.ofReal (f s) = ENNReal.ofReal (∫ s in a..b, f s) := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
      hi).mono_set Ioo_subset_Ioc_self) ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall h0))]

/-- `∫_{1/2}^1 (1 - s ρ)^{-3/2} ds ≤ 6 (1 - ρ)^{-1/2}` for `0 ≤ ρ < 1`. -/
theorem lintegral_ray_weight_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal ((1 - s * ρ) ^ (-(3 / 2) : ℝ)) ≤
      ENNReal.ofReal (6 * (1 - ρ) ^ (-(1 / 2) : ℝ)) := by
  have ha : 0 < 1 - ρ := by linarith
  have h0m : (0 : ℝ) ∉ uIcc (2 - ρ - 1) (2 - ρ - 1 / 2) := by
    rw [uIcc_of_le (by linarith)]
    exact fun h ↦ by linarith [h.1]
  have hi : IntervalIntegrable (fun s ↦ (2 - ρ - s) ^ (-(3 / 2) : ℝ)) volume (1 / 2) 1 := by
    simpa using ((intervalIntegral.intervalIntegrable_rpow (μ := volume) (r := (-(3 / 2) : ℝ))
      (.inr h0m)).comp_sub_left (2 - ρ)).symm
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
  refine (setLIntegral_mono' measurableSet_Ioo fun s hs ↦
    ENNReal.ofReal_le_ofReal (hle s hs)).trans ?_
  rw [lintegral_Ioo_ofReal_eq (by norm_num) (hi.const_mul 3) fun s hs ↦
    mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hs.2]) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
    (fun s ↦ s ^ (-(3 / 2) : ℝ)) (2 - ρ), integral_rpow (.inr ⟨by norm_num, h0m⟩),
    show 2 - ρ - 1 = 1 - ρ by ring, show (-(3 / 2) : ℝ) + 1 = -(1 / 2) by norm_num]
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
  refine (setLIntegral_mono' measurableSet_Ioo fun s hs ↦
    ENNReal.ofReal_le_ofReal (hle s hs)).trans_eq ?_
  rw [lintegral_Ioo_ofReal_eq h1 hi fun s hs ↦ Real.rpow_nonneg (by linarith [hs.1]) _,
    intervalIntegral.integral_comp_sub_right (fun s ↦ s ^ (-(1 / 2) : ℝ)) ρ, sub_self,
    integral_rpow (Or.inl (by norm_num))]
  congr 1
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

/-- **Averages over balls of variable radius are bounded on `L¹`**: let `R` be `1`-Lipschitz and
positive on `Ω`, with `B(x, R x / 2) ⊆ Ω` for `x ∈ Ω`. Then
`∫_Ω (R x)⁻ⁿ ∫_{B(x, R x / 2)} H(y) dy dx ≤ (3/2)ⁿ |B(0, 1)| ∫_Ω H`. -/
theorem lintegral_ball_average_le_of_lipschitz (hΩ : MeasurableSet Ω) {R : E → ℝ}
    (hlip : LipschitzWith 1 R) (hR : ∀ x ∈ Ω, 0 < R x) (hball : ∀ x ∈ Ω, ball x (R x / 2) ⊆ Ω)
    {H : E → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x in Ω, ENNReal.ofReal (R x ^ finrank ℝ E)⁻¹ * ∫⁻ y in ball x (R x / 2), H y ∂μ ∂μ ≤
      ENNReal.ofReal ((3 / 2) ^ finrank ℝ E) * μ (ball 0 1) * ∫⁻ y in Ω, H y ∂μ := by
  set n := finrank ℝ E
  have hRm : Measurable R := hlip.continuous.measurable
  let k : E → E → ℝ≥0∞ := fun x y ↦ {p : E × E | dist p.2 p.1 < R p.1 / 2}.indicator
    (fun p ↦ ENNReal.ofReal (R p.1 ^ n)⁻¹ * H p.2) (x, y)
  have hk : Measurable (Function.uncurry k) :=
    (by fun_prop : Measurable fun p : E × E ↦ ENNReal.ofReal (R p.1 ^ n)⁻¹ * H p.2).indicator
      (measurableSet_lt (by fun_prop) (by fun_prop))
  have hkey {x y : E} (hx : x ∈ Ω) : k x y ≤ Ω.indicator (fun y ↦ (ball y (R y)).indicator
      (fun _ ↦ ENNReal.ofReal ((3 / 2) ^ n * (R y ^ n)⁻¹) * H y) x) y := by
    refine indicator_apply_le' (fun h ↦ ?_) fun _ ↦ zero_le
    have h : dist y x < R x / 2 := h
    have h1 := abs_le.1 ((hlip.dist_le_mul x y).trans_eq (one_mul _))
    have hx0 := hR x hx
    have hy : y ∈ Ω := hball x hx h
    rw [dist_comm x y] at h1
    rw [indicator_of_mem hy, indicator_of_mem (by rw [mem_ball, dist_comm]; linarith [h1.2])]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [← inv_pow, ← inv_pow, ← mul_pow]
    refine pow_le_pow_left₀ (inv_nonneg.2 hx0.le) ?_ n
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hx0 (hR y hy)]
    linarith [h1.1]
  calc
    _ = ∫⁻ x in Ω, ∫⁻ y, k x y ∂μ ∂μ := lintegral_congr fun x ↦ by
      rw [← lintegral_const_mul _ hH, ← lintegral_indicator measurableSet_ball]
      rfl
    _ = ∫⁻ y, ∫⁻ x in Ω, k x y ∂μ ∂μ := lintegral_lintegral_swap hk.aemeasurable
    _ ≤ ∫⁻ y, Ω.indicator (fun y ↦ ENNReal.ofReal ((3 / 2) ^ n) * μ (ball 0 1) * H y) y ∂μ := by
      refine lintegral_mono fun y ↦ (setLIntegral_mono' hΩ fun x hx ↦ hkey hx).trans ?_
      by_cases hy : y ∈ Ω
      · simp only [indicator_of_mem hy]
        refine (setLIntegral_le_lintegral _ _).trans_eq ?_
        have h0 := pow_pos (hR y hy) n
        rw [lintegral_indicator measurableSet_ball, setLIntegral_const,
          Measure.addHaar_ball_of_pos μ y (hR y hy), mul_right_comm, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_right₀ h0.ne']
      · simp [indicator_of_notMem hy]
    _ = _ := by rw [lintegral_indicator hΩ, lintegral_const_mul _ hH]

/-- **Averages over the balls `B(x, r (1 - ρ x) / 2)` are bounded on `L¹(Ω)`.** -/
theorem lintegral_ball_average_le (hc : Convex ℝ Ω) (ho : IsOpen Ω) (hr : 0 < r)
    (hB : ball 0 r ⊆ Ω) {H : E → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x in Ω, ENNReal.ofReal ((r * (1 - gauge Ω x)) ^ finrank ℝ E)⁻¹ *
        ∫⁻ y in ball x (r * (1 - gauge Ω x) / 2), H y ∂μ ∂μ ≤
      ENNReal.ofReal ((3 / 2) ^ finrank ℝ E) * μ (ball 0 1) * ∫⁻ y in Ω, H y ∂μ := by
  refine lintegral_ball_average_le_of_lipschitz ho.measurableSet (.of_dist_le_mul fun x y ↦ ?_)
    (fun x hx ↦ mul_pos hr (sub_pos.2 ((mem_iff_gauge_lt_one hc ho
      (hB (mem_ball_self hr))).1 hx))) (fun x hx ↦ (ball_subset_ball ?_).trans
        (ball_subset_of_gauge hc ho hr hB x)) hH
  · rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← mul_sub, sub_sub_sub_cancel_left,
      abs_mul, abs_of_pos hr, abs_sub_comm]
    exact mul_abs_gauge_sub_le hc hr hB x y
  · exact half_le_self (mul_nonneg hr.le (sub_nonneg.2 ((mem_iff_gauge_lt_one hc ho
      (hB (mem_ball_self hr))).1 hx).le))

/-! ### Hardy's inequality along rays -/

/-- The change of variables `y = s x`, `s > 0`, for nonnegative functions. -/
theorem lintegral_comp_smul_eq {s : ℝ} (hs : 0 < s) (φ : E → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x, φ (s • x) ∂μ = ENNReal.ofReal (s ^ finrank ℝ E)⁻¹ * ∫⁻ y, φ y ∂μ := by
  rw [← lintegral_map hφ (measurable_const_smul s), Measure.map_addHaar_smul μ hs.ne',
    lintegral_smul_measure, smul_eq_mul, abs_of_nonneg (by positivity)]

/-- **Integration along rays, by polar dilations**: for `S ⊆ (0, ∞)` and nonnegative `g`, `Φ`,
`∫ g(x) ∫_S Φ(s x) ds dx = ∫ (∫_S s⁻ⁿ g(s⁻¹ y) ds) Φ(y) dy`. -/
theorem lintegral_mul_lintegral_comp_smul_eq {S : Set ℝ} (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0)
    {g Φ : E → ℝ≥0∞} (hg : Measurable g) (hΦ : Measurable Φ) :
    ∫⁻ x, g x * (∫⁻ s in S, Φ (s • x)) ∂μ =
      ∫⁻ y, (∫⁻ s in S, ENNReal.ofReal (s ^ finrank ℝ E)⁻¹ * g (s⁻¹ • y)) * Φ y ∂μ := calc
  _ = ∫⁻ x, (∫⁻ s in S, g x * Φ (s • x)) ∂μ :=
    lintegral_congr fun x ↦ (lintegral_const_mul _ (by fun_prop)).symm
  _ = ∫⁻ s in S, ∫⁻ x, g x * Φ (s • x) ∂μ := lintegral_lintegral_swap (by fun_prop)
  _ = ∫⁻ s in S, ∫⁻ y, ENNReal.ofReal (s ^ finrank ℝ E)⁻¹ * g (s⁻¹ • y) * Φ y ∂μ :=
    setLIntegral_congr_fun hS fun s hs ↦ by
      have h := lintegral_comp_smul_eq (μ := μ) (hS0 hs) (fun y ↦ g (s⁻¹ • y) * Φ y) (by fun_prop)
      simp only [smul_smul, inv_mul_cancel₀ (show 0 < s from hS0 hs).ne', one_smul] at h
      simp only [mul_assoc]
      rw [h, lintegral_const_mul _ (by fun_prop)]
  _ = _ := by
    rw [lintegral_lintegral_swap (by fun_prop)]
    exact lintegral_congr fun y ↦ lintegral_mul_const _ (by fun_prop)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `∫_{1/2}^1 s⁻ⁿ g(y / s) ds ≤ 12 · 2ⁿ (1 - ρ(y))^{1/2}` for `g = 6 (1 - ρ)^{-1/2}` on `Ω` and
`g = 0` outside of `Ω`, where `ρ` is the gauge of `Ω`. -/
private theorem lintegral_dilated_weight_le (hc : Convex ℝ Ω) (ho : IsOpen Ω) (h0 : (0 : E) ∈ Ω)
    (n : ℕ) (y : E) :
    ∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (s ^ n)⁻¹ * Ω.indicator
        (fun x ↦ ENNReal.ofReal (6 * (1 - gauge Ω x) ^ (-(1 / 2) : ℝ))) (s⁻¹ • y) ≤
      Ω.indicator (fun y ↦ ENNReal.ofReal (12 * 2 ^ n * (1 - gauge Ω y) ^ (1 / 2 : ℝ))) y := by
  have h1 : ∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (s ^ n)⁻¹ * Ω.indicator
      (fun x ↦ ENNReal.ofReal (6 * (1 - gauge Ω x) ^ (-(1 / 2) : ℝ))) (s⁻¹ • y) ≤
        ENNReal.ofReal (6 * 2 ^ n) * ∫⁻ s in Ioo (gauge Ω y) 1,
          ENNReal.ofReal ((1 - gauge Ω y / s) ^ (-(1 / 2) : ℝ)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun s ↦ indicator_apply_le' (fun hs ↦ ?_) fun _ ↦ zero_le
    have hs0 : 0 < s := by linarith [hs.1]
    have hg : gauge Ω (s⁻¹ • y) = gauge Ω y / s := by
      rw [gauge_smul_of_nonneg (inv_nonneg.2 hs0.le), smul_eq_mul, inv_mul_eq_div]
    by_cases hy : s⁻¹ • y ∈ Ω
    · have hy' := (mem_iff_gauge_lt_one hc ho h0).1 hy
      rw [hg, div_lt_one hs0] at hy'
      rw [indicator_of_mem hy, hg, indicator_of_mem (show s ∈ Ioo (gauge Ω y) 1 from
          ⟨hy', hs.2⟩), mul_comm (6 : ℝ) (2 ^ n),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6), ENNReal.ofReal_mul (by positivity),
        mul_assoc]
      gcongr
      rw [← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.2 hs0.le)
        (inv_le_of_inv_le₀ two_pos (by linarith [hs.1])) n
    · rw [indicator_of_notMem hy, mul_zero]
      exact zero_le
  by_cases hy : y ∈ Ω
  · have hy' := (mem_iff_gauge_lt_one hc ho h0).1 hy
    rw [indicator_of_mem hy]
    refine h1.trans ((mul_le_mul_right (lintegral_ray_inv_weight_le (gauge_nonneg y) hy'.le)
      _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  · rw [Ioo_eq_empty ((mem_iff_gauge_lt_one hc ho h0).not.1 hy), Measure.restrict_empty,
      lintegral_zero_measure, mul_zero] at h1
    exact h1.trans zero_le

/-- **Hardy's inequality along rays**: for `Ω` open and convex with gauge `ρ`, `0 ∈ Ω`, and
`F ≥ 0` measurable, `∫_Ω (∫_{1/2}^1 F(s x) ds)² dx ≤ 12 · 2ⁿ ∫_Ω (1 - ρ)² F²`. -/
theorem lintegral_sq_lintegral_ray_le (hc : Convex ℝ Ω) (ho : IsOpen Ω) (h0 : (0 : E) ∈ Ω)
    {F : E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in Ω, (∫⁻ s in Ioo (1 / 2 : ℝ) 1, F (s • x)) ^ 2 ∂μ ≤
      ENNReal.ofReal (12 * 2 ^ finrank ℝ E) *
        ∫⁻ y in Ω, ENNReal.ofReal (1 - gauge Ω y) ^ 2 * F y ^ 2 ∂μ := by
  set ρ : E → ℝ := gauge Ω
  have hρ : Measurable ρ := (continuous_gauge hc (ho.mem_nhds h0)).measurable
  have hmem {x : E} : x ∈ Ω ↔ ρ x < 1 := mem_iff_gauge_lt_one hc ho h0
  set Φ : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((1 - ρ y) ^ (3 / 2 : ℝ)) * F y ^ 2
  have hΦ : Measurable Φ := by fun_prop
  set g : E → ℝ≥0∞ := Ω.indicator fun x ↦ ENNReal.ofReal (6 * (1 - ρ x) ^ (-(1 / 2) : ℝ))
  have hg : Measurable g := Measurable.indicator (by fun_prop) ho.measurableSet
  calc
    _ ≤ ∫⁻ x, g x * (∫⁻ s in Ioo (1 / 2 : ℝ) 1, Φ (s • x)) ∂μ := by
      rw [← lintegral_indicator ho.measurableSet]
      refine lintegral_mono fun x ↦ indicator_apply_le' (fun hx ↦ ?_) fun _ ↦ zero_le
      refine (sq_lintegral_ray_le (gauge_nonneg x) (hmem.1 hx) (by fun_prop)).trans_eq ?_
      rw [show g x = _ from indicator_of_mem hx _]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      simp only [Φ, ρ, gauge_smul_of_nonneg (by linarith [hs.1] : 0 ≤ s), smul_eq_mul]
    _ = ∫⁻ y, (∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (s ^ finrank ℝ E)⁻¹ * g (s⁻¹ • y)) *
          Φ y ∂μ := lintegral_mul_lintegral_comp_smul_eq measurableSet_Ioo
      (fun s hs ↦ (by norm_num : (0 : ℝ) < 1 / 2).trans hs.1) hg hΦ
    _ ≤ ∫⁻ y, Ω.indicator (fun y ↦ ENNReal.ofReal (12 * 2 ^ finrank ℝ E) *
          (ENNReal.ofReal (1 - ρ y) ^ 2 * F y ^ 2)) y ∂μ := by
      refine lintegral_mono fun y ↦
        (mul_le_mul_left (lintegral_dilated_weight_le hc ho h0 _ y) _).trans ?_
      by_cases hy : y ∈ Ω
      · have hp : 0 < 1 - ρ y := sub_pos.2 (hmem.1 hy)
        simp only [indicator_of_mem hy, Φ]
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_pow hp.le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc _
            ((1 - ρ y) ^ (1 / 2 : ℝ)), ← Real.rpow_add hp]
        norm_num
      · simp [indicator_of_notMem hy]
    _ = _ := by rw [lintegral_indicator ho.measurableSet, lintegral_const_mul _ (by fun_prop)]

end PDEResLib
