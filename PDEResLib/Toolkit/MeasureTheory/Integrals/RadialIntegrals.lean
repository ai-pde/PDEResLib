import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial kernel integrals on a finite-dimensional normed space

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ` (any norm on `E`; no inner product and no coordinates). This file computes the radial
integrals behind the fractional (Gagliardo–Slobodeckij) seminorms. Everything is a plain
integral fact: nothing here depends on the fractional Sobolev definitions.

## Main results

* `PDEResLib.lintegral_fun_norm_addHaar`: polar coordinates for radial functions,
  `∫ f(‖x‖) dμ = n μ(B(0,1)) ∫_{(0,∞)} rⁿ⁻¹ f(r) dr` (lower-integral version of Mathlib's
  `integral_fun_norm_addHaar`).
* `PDEResLib.lintegral_ball_norm_rpow`, `PDEResLib.lintegral_compl_ball_norm_rpow`: exact values
  of `∫_{‖x‖<R} ‖x‖ᵇ` (`b > -n`) and `∫_{‖x‖≥R} ‖x‖ᵇ` (`b < -n`), with finiteness versions and the
  near/far integrals `A_σ`, `B_σ` of a Lipschitz profile
  (`PDEResLib.lintegral_ball_norm_rpow_near`, `PDEResLib.lintegral_compl_ball_norm_rpow_far`,
  combined in `PDEResLib.lintegral_near_far_profile`).
* `PDEResLib.lintegral_min_rpow_div_eq`: dilation of the truncated kernel,
  `∫ min(a‖h‖, b)^q / ‖h‖^{n+sq} = a^{sq} b^{q-sq} ∫ min(‖h‖, 1)^q / ‖h‖^{n+sq}`;
  `PDEResLib.lintegral_min_norm_rpow_div`, `PDEResLib.lintegral_min_rpow_div`: its exact value
  `n a^{sq} b^{q-sq} / (q s (1-s)) · μ(B(0,1))` for `0 < s < 1`.
* `PDEResLib.fracLipKernel p s L B`: the kernel `‖h‖^{-(s+n/p)} min(L‖h‖, B)` dominating the
  difference quotients of Lipschitz functions; its `Lᵖ` norm
  `L^s B^{1-s} (n / (p s (1-s)) · μ(B(0,1)))^{1/p}` (`PDEResLib.eLpNorm_fracLipKernel`) and
  scaling (`PDEResLib.eLpNorm_fracLipKernel_eq_mul`).
* `PDEResLib.eLpNorm_prod_le_of_le_mul`: `‖F‖_{Lᵖ(μ'×ν)} ≤ ‖g‖_{Lᵖ(ν)} ‖k‖_{Lᵖ}` when
  `‖F(x,y)‖ ≤ ‖g(y)‖ ‖k(x-y)‖`.
* `PDEResLib.lintegral_prod_norm_sub_rpow_lt_top`: `∫_U ∫_V ‖x - y‖^{-a} < ∞` for bounded `U, V`
  and `a < n` (also with the real-valued weight,
  `PDEResLib.lintegral_prod_ofReal_norm_sub_rpow_lt_top`).

## Implementation notes

Kernels are `ℝ≥0∞`-valued with `‖h‖ₑ ^ b` (`ENNReal.rpow`), which is `∞` at `h = 0` for `b < 0`;
the origin is `μ`-null as soon as `E` is nontrivial. Exact values need `[Nontrivial E]`; the
finiteness statements hold for every `E`. The constant `μ(B(0,1))` is the Haar measure of the
unit ball of the given norm.
-/

open MeasureTheory Set Metric Module
open scoped ENNReal

noncomputable section

namespace PDEResLib

/-! ### One-dimensional power integrals -/

/-- `∫₀ᴿ rᵇ dr = Rᵇ⁺¹ / (b + 1)` for `b > -1`, as a lower Lebesgue integral. -/
theorem lintegral_Ioo_rpow {b R : ℝ} (hb : -1 < b) (hR : 0 < R) :
    ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r ^ b) = ENNReal.ofReal (R ^ (b + 1) / (b + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegral.integrableOn_Ioo_rpow_iff hR).2 hb)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ Real.rpow_nonneg hr.1.le _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
    integral_rpow (Or.inl hb), Real.zero_rpow (by linarith), sub_zero]

/-- `∫_R^∞ rᵇ dr = -Rᵇ⁺¹ / (b + 1)` for `b < -1` and `R > 0`, as a lower Lebesgue integral. -/
theorem lintegral_Ioi_rpow {b R : ℝ} (hb : b < -1) (hR : 0 < R) :
    ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ b) = ENNReal.ofReal (-(R ^ (b + 1) / (b + 1))) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hb hR)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ Real.rpow_nonneg (hR.trans hr).le _),
    integral_Ioi_rpow_of_lt hb hR, neg_div]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Polar coordinates** for radial functions (lower-integral version of Mathlib's
`integral_fun_norm_addHaar`): for an additive Haar measure `μ` on a nontrivial `E` of dimension
`n` and a measurable `f : ℝ → ℝ≥0∞`,
`∫ f(‖x‖) dμ = n μ(B(0,1)) ∫_{(0,∞)} rⁿ⁻¹ f(r) dr`. -/
theorem lintegral_fun_norm_addHaar [Nontrivial E] {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f ‖x‖ ∂μ = finrank ℝ E * μ (ball 0 1) *
      ∫⁻ r in Ioi 0, ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * f r := by
  calc ∫⁻ x, f ‖x‖ ∂μ = ∫⁻ x : ({(0 : E)}ᶜ : Set E), f ‖x.val‖ ∂(μ.comap (↑)) := by
        rw [lintegral_subtype_comap (μ := μ) (measurableSet_singleton _).compl
          (fun y : E ↦ f ‖y‖),
          restrict_compl_singleton]
    _ = ∫⁻ x, f x.2 ∂(μ.toSphere.prod (Measure.volumeIoiPow (finrank ℝ E - 1))) := by
        simpa using μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
          (Homeomorph.measurableEmbedding _) (fun x ↦ f x.2.val)
    _ = μ.toSphere univ * ∫⁻ r, f r ∂(Measure.volumeIoiPow (finrank ℝ E - 1)) := by
        have h := lintegral_prod (μ := μ.toSphere)
          (ν := Measure.volumeIoiPow (finrank ℝ E - 1)) (fun x ↦ f x.2.val)
          (hf.comp (measurable_subtypeVal.comp measurable_snd)).aemeasurable
        simp only at h
        rw [h, lintegral_const, mul_comm]
    _ = _ := by
        have h := lintegral_withDensity_eq_lintegral_mul (Measure.comap Subtype.val volume)
          (f := fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.val ^ (finrank ℝ E - 1))) (by fun_prop)
          (g := fun r ↦ f r.val) (hf.comp measurable_subtypeVal)
        rw [Measure.toSphere_apply_univ, Measure.volumeIoiPow, h,
          ← lintegral_subtype_comap measurableSet_Ioi]
        rfl

/-- Polar coordinates for a power of the norm over a radial set `{x | ‖x‖ ∈ S}`:
`∫_{‖x‖ ∈ S} ‖x‖ᵇ dμ = n μ(B(0,1)) ∫_{(0,∞) ∩ S} rⁿ⁻¹⁺ᵇ dr`. -/
theorem setLIntegral_norm_preimage_rpow [Nontrivial E] {S : Set ℝ} (hS : MeasurableSet S)
    (b : ℝ) : ∫⁻ x in norm ⁻¹' S, ‖x‖ₑ ^ b ∂μ = finrank ℝ E * μ (ball 0 1) *
      ∫⁻ r in Ioi 0 ∩ S, ENNReal.ofReal (r ^ (finrank ℝ E - 1 + b)) := by
  have hn : 1 ≤ finrank ℝ E := finrank_pos
  have hg : Measurable (S.indicator fun r : ℝ ↦ ENNReal.ofReal r ^ b) :=
    (ENNReal.measurable_ofReal.pow_const b).indicator hS
  have h1 : (norm ⁻¹' S).indicator (fun x : E ↦ ‖x‖ₑ ^ b) =
      fun x ↦ S.indicator (fun r ↦ ENNReal.ofReal r ^ b) ‖x‖ := by
    ext x; by_cases hx : ‖x‖ ∈ S <;> simp [indicator, hx]
  rw [← lintegral_indicator (measurable_norm hS), h1, lintegral_fun_norm_addHaar μ hg]
  simp_rw [← indicator_mul_right S (fun r : ℝ ↦ ENNReal.ofReal (r ^ (finrank ℝ E - 1)))
    (fun r : ℝ ↦ ENNReal.ofReal r ^ b)]
  rw [setLIntegral_indicator hS, inter_comm]
  congr 1
  refine setLIntegral_congr_fun (measurableSet_Ioi.inter hS) fun r hr ↦ ?_
  have hr0 : 0 < r := hr.1
  rw [ENNReal.ofReal_rpow_of_pos hr0, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_add hr0, Nat.cast_sub hn, Nat.cast_one]

/-- `∫_{B(0,R)} ‖x‖ᵇ dμ = n Rⁿ⁺ᵇ / (n + b) · μ(B(0,1))` for `b > -n`, `R > 0`, `n = dim E`. -/
theorem lintegral_ball_norm_rpow [Nontrivial E] {b R : ℝ} (hb : -(finrank ℝ E : ℝ) < b)
    (hR : 0 < R) : ∫⁻ x in ball 0 R, ‖x‖ₑ ^ b ∂μ =
      ENNReal.ofReal (finrank ℝ E * R ^ (finrank ℝ E + b) / (finrank ℝ E + b)) * μ (ball 0 1) := by
  have hset : ball (0 : E) R = norm ⁻¹' Iio R := by ext; simp
  rw [hset, setLIntegral_norm_preimage_rpow μ measurableSet_Iio, Ioi_inter_Iio,
    lintegral_Ioo_rpow (by linarith) hR, show (finrank ℝ E : ℝ) - 1 + b + 1 = finrank ℝ E + b by
    ring, mul_div_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  ring

/-- The radial power integral on an annulus. At the critical exponent the
power integral becomes a logarithm. -/
theorem lintegral_annulus_norm_rpow [Nontrivial E] {b a R : ℝ} (ha : 0 < a) (haR : a ≤ R) :
    ∫⁻ x in norm ⁻¹' Ioc a R, ‖x‖ₑ ^ b ∂μ =
      finrank ℝ E * μ (ball 0 1) *
        ENNReal.ofReal (if finrank ℝ E + b = 0 then Real.log (R / a)
          else (R ^ (finrank ℝ E + b) - a ^ (finrank ℝ E + b)) / (finrank ℝ E + b)) := by
  have hset : Ioi (0 : ℝ) ∩ Ioc a R = Ioc a R :=
    inter_eq_right.mpr (fun _ hx ↦ ha.trans hx.1)
  have hpos : 0 ∉ uIcc a R := by
    rw [uIcc_of_le haR]
    exact fun h ↦ ha.not_ge h.1
  rw [setLIntegral_norm_preimage_rpow μ measurableSet_Ioc, hset]
  let p : ℝ := finrank ℝ E - 1 + b
  change _ * (∫⁻ r in Ioc a R, ENNReal.ofReal (r ^ p)) = _
  have hi : IntervalIntegrable (fun r : ℝ ↦ r ^ p) volume a R := by
    refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_id.rpow_const (fun x hx ↦ Or.inl (fun h ↦ hpos (h ▸ hx)))
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ Real.rpow_nonneg (ha.trans hr.1).le _),
    ← intervalIntegral.integral_of_le haR]
  have hp : p + 1 = finrank ℝ E + b := by dsimp [p]; ring
  split_ifs with hb
  · have hp' : p = -1 := by linarith
    simp only [hp', Real.rpow_neg_one, integral_inv hpos]
  · rw [integral_rpow (Or.inr ⟨by intro h; apply hb; linarith, hpos⟩), hp]

/-- The scalar annulus factor with lower radius (N^{-1}) is bounded by
the outer-radius term for positive exponent, grows logarithmically at zero,
and is bounded by the inner-radius term for negative exponent. -/
theorem annulus_rpow_factor_le {N R q : ℝ} (hN : 0 < N) (hR : 0 < R) :
    (if q = 0 then Real.log (R / N⁻¹) else (R ^ q - (N⁻¹) ^ q) / q) ≤
      if 0 < q then R ^ q / q
      else if q = 0 then Real.log R + Real.log N
      else N ^ (-q) / (-q) := by
  rcases lt_trichotomy q 0 with hq | hq | hq
  · simp only [hq.ne, ite_false, hq.not_gt]
    rw [← neg_div_neg_eq, neg_sub, Real.inv_rpow hN.le, ← Real.rpow_neg hN.le]
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg hR.le _)) (by linarith)
  · subst q
    simp only [ite_true, lt_self_iff_false, ite_false]
    rw [div_inv_eq_mul, Real.log_mul hR.ne' hN.ne']
  · simp only [hq, hq.ne', ite_false, ite_true]
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (inv_nonneg.mpr hN.le) _))
      hq.le

/-- The scaled maximum of two endpoint powers has a decay rate given by
the minimum of the total homogeneity and one. -/
theorem rpow_neg_mul_max_rpow_le {N R a q : ℝ} (hN : 1 ≤ N) (ha : 1 ≤ a) :
    N ^ (-a) * max (N ^ (-q)) (R ^ q) ≤
      max 1 (R ^ q) * N ^ (-min (a + q) 1) := by
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  rw [mul_max_of_nonneg _ _ (Real.rpow_nonneg hN₀.le _), ← Real.rpow_add hN₀, ← neg_add]
  have hc : 1 ≤ max (1 : ℝ) (R ^ q) := le_max_left _ _
  refine max_le ?_ ?_
  · exact (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg (min_le_left _ _))).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hN₀.le _) hc)
  · rw [mul_comm]
    refine mul_le_mul (le_max_right _ _) ?_ (Real.rpow_nonneg hN₀.le _) (zero_le_one.trans hc)
    exact Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg ((min_le_right _ _).trans ha))

/-- The square root of the annular mass factor after multiplying by a
dyadic window moment. The critical regime retains the square root of the logarithm. -/
theorem rpow_mul_sqrt_annulus_rpow_factor_le {a q R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N →
      N ^ (-a) * Real.sqrt
        (if q = 0 then Real.log (R / N⁻¹) else (R ^ q - (N⁻¹) ^ q) / q) ≤
          C * (if q < 0 then N ^ (-a - q / 2)
            else if q = 0 then N ^ (-a) * Real.sqrt (1 + Real.log N) else N ^ (-a)) := by
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · refine ⟨Real.sqrt ((-q)⁻¹), Real.sqrt_nonneg _, fun N hN ↦ ?_⟩
    have hN₀ : 0 < N := zero_lt_one.trans_le hN
    have h := annulus_rpow_factor_le (q := q) hN₀ hR₀
    simp only [hq.not_gt, hq.ne, ite_false] at h
    simp only [hq.ne, ite_false, hq, ite_true]
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.rpow_nonneg hN₀.le _)).trans_eq ?_
    rw [div_eq_mul_inv, Real.sqrt_mul (Real.rpow_nonneg hN₀.le _),
      Real.sqrt_eq_rpow (N ^ (-q)), ← Real.rpow_mul hN₀.le]
    calc
      _ = Real.sqrt ((-q)⁻¹) * (N ^ (-a) * N ^ (-q * (1 / 2))) := by ring
      _ = _ := by rw [← Real.rpow_add hN₀]; congr 2; ring
  · refine ⟨Real.sqrt (1 + Real.log R), Real.sqrt_nonneg _, fun N hN ↦ ?_⟩
    have hl := Real.log_nonneg hN
    have hlR := Real.log_nonneg hR
    have h := annulus_rpow_factor_le (q := 0) (zero_lt_one.trans_le hN) hR₀
    simp only [lt_self_iff_false, ite_false, ite_true] at h ⊢
    have h' : Real.log (R / N⁻¹) ≤ (1 + Real.log R) * (1 + Real.log N) := by
      exact h.trans (by nlinarith [mul_nonneg hl hlR])
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h') (by positivity)).trans_eq ?_
    rw [Real.sqrt_mul (by positivity)]
    ring
  · refine ⟨Real.sqrt (R ^ q / q), Real.sqrt_nonneg _, fun N hN ↦ ?_⟩
    have h := annulus_rpow_factor_le (q := q) (zero_lt_one.trans_le hN) hR₀
    simp only [hq, hq.ne', hq.not_gt, ite_true, ite_false] at h ⊢
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (by positivity)

/-- When the moment has order at least one, the three annular decay rates
can be expressed in terms of the sum of the moment order and half the annular exponent. -/
theorem rpow_mul_sqrt_annulus_rpow_factor_le_of_one_le {a q R : ℝ}
    (ha : 1 ≤ a) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N →
      N ^ (-a) * Real.sqrt
        (if q = 0 then Real.log (R / N⁻¹) else (R ^ q - (N⁻¹) ^ q) / q) ≤
          C * (if a + q / 2 < 1 then N ^ (-a - q / 2)
            else if a + q / 2 = 1 then N⁻¹ * Real.sqrt (1 + Real.log N) else N⁻¹) := by
  obtain ⟨C, hC, h⟩ := rpow_mul_sqrt_annulus_rpow_factor_le (a := a) (q := q) hR
  let D := if 1 < a then Real.sqrt (1 + (2 * (a - 1))⁻¹) else 1
  have hD : 1 ≤ D := by
    unfold D
    split_ifs with ha'
    · have hpos : 0 < 2 * (a - 1) := by linarith
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith [inv_nonneg.mpr hpos.le])
    · rfl
  refine ⟨C * D, mul_nonneg hC (zero_le_one.trans hD), fun N hN ↦ (h N hN).trans ?_⟩
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have ht : ∀ {e : ℝ}, e ≤ -1 → N ^ e ≤ N⁻¹ := by
    intro e he
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN he
  have hlog : 1 ≤ Real.sqrt (1 + Real.log N) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith [Real.log_nonneg hN])
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · simp only [hq, ite_true]
    rcases lt_trichotomy (a + q / 2) 1 with hb | hb | hb
    · simp only [hb, ite_true]
      exact le_mul_of_one_le_left (by positivity) hD
    · simp only [hb, lt_self_iff_false, ite_false, ite_true]
      refine (ht (by linarith)).trans ?_
      exact (le_mul_of_one_le_right (by positivity) hlog).trans
        (le_mul_of_one_le_left (by positivity) hD)
    · simp only [hb.not_gt, hb.ne', ite_false]
      exact (ht (by linarith)).trans (le_mul_of_one_le_left (by positivity) hD)
  · simp only [lt_self_iff_false, ite_false, ite_true, zero_div, add_zero, ha.not_gt]
    obtain rfl | ha' := ha.eq_or_lt
    · simp [Real.rpow_neg_one, D]
    · simp only [ha'.ne', ite_false, D, ha', ite_true]
      let ε : ℝ := 2 * (a - 1)
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hpow : 1 ≤ N ^ ε := Real.one_le_rpow hN hε.le
      have h := Real.log_le_rpow_div hN₀.le hε
      have hl : 1 + Real.log N ≤ N ^ ε * (1 + ε⁻¹) := by
        rw [div_eq_mul_inv] at h
        linarith
      refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl) (by positivity)).trans_eq ?_
      rw [Real.sqrt_mul (Real.rpow_nonneg hN₀.le _), Real.sqrt_eq_rpow (N ^ ε),
        ← Real.rpow_mul hN₀.le]
      calc
        _ = Real.sqrt (1 + ε⁻¹) * (N ^ (-a) * N ^ (ε * (1 / 2))) := by ring
        _ = _ := by
          rw [← Real.rpow_add hN₀, show -a + ε * (1 / 2) = -1 by dsimp [ε]; ring,
            Real.rpow_neg_one]
  · have hb : 1 < a + q / 2 := by linarith
    simp only [hq.not_gt, hq.ne', ite_false, hb.not_gt, hb.ne']
    exact (ht (by linarith)).trans (le_mul_of_one_le_left (by positivity) hD)

/-- A function supported in a closed ball splits into its open-ball and upper-annulus
integrals. The separating sphere is Haar-null. -/
theorem lintegral_eq_ball_add_annulus_of_support_subset_closedBall [Nontrivial E]
    {F : E → ℝ≥0∞} (hF : Measurable F) {r R : ℝ}
    (hs : Function.support F ⊆ closedBall 0 R) :
    ∫⁻ x, F x ∂μ =
      (∫⁻ x in ball 0 r, F x ∂μ) + ∫⁻ x in norm ⁻¹' Ioc r R, F x ∂μ := by
  have hb : MeasurableSet (ball (0 : E) r) := measurableSet_ball
  have ha : MeasurableSet (norm ⁻¹' Ioc r R : Set E) := measurable_norm measurableSet_Ioc
  rw [← lintegral_indicator hb, ← lintegral_indicator ha, ← lintegral_add_left (hF.indicator hb)]
  apply lintegral_congr_ae
  have hnull : ∀ᵐ x ∂μ, x ∉ sphere (0 : E) r :=
    ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using Measure.addHaar_sphere μ (0 : E) r)
  filter_upwards [hnull] with x hx
  have hne : ‖x‖ ≠ r := by simpa using hx
  by_cases hl : ‖x‖ < r
  · have hn : x ∉ norm ⁻¹' Ioc r R := fun h ↦ (not_lt_of_ge hl.le) h.1
    simp [indicator_of_mem (by simpa using hl : x ∈ ball (0 : E) r), indicator_of_notMem hn]
  · have hr : r < ‖x‖ := lt_of_le_of_ne (le_of_not_gt hl) hne.symm
    have hn : x ∉ ball (0 : E) r := by simpa using hl
    by_cases hR : ‖x‖ ≤ R
    · have hm : x ∈ norm ⁻¹' Ioc r R := ⟨hr, hR⟩
      simp [indicator_of_notMem hn, indicator_of_mem hm]
    · have hm : x ∉ norm ⁻¹' Ioc r R := fun h ↦ hR h.2
      have hz : F x = 0 := Function.notMem_support.mp
        (fun h ↦ hR (by simpa using hs h))
      simp [indicator_of_notMem hn, indicator_of_notMem hm, hz]

/-- `∫_{‖x‖ ≥ R} ‖x‖ᵇ dμ = n Rⁿ⁺ᵇ / (-(n + b)) · μ(B(0,1))` for `b < -n`, `R > 0`,
`n = dim E`. -/
theorem lintegral_compl_ball_norm_rpow [Nontrivial E] {b R : ℝ} (hb : b < -(finrank ℝ E : ℝ))
    (hR : 0 < R) : ∫⁻ x in (ball 0 R)ᶜ, ‖x‖ₑ ^ b ∂μ =
      ENNReal.ofReal (finrank ℝ E * R ^ (finrank ℝ E + b) / -(finrank ℝ E + b)) *
        μ (ball 0 1) := by
  have hset : (ball (0 : E) R)ᶜ = norm ⁻¹' Ici R := by ext; simp
  rw [hset, setLIntegral_norm_preimage_rpow μ measurableSet_Ici,
    inter_eq_right.2 (Ici_subset_Ioi.2 hR), setLIntegral_congr Ioi_ae_eq_Ici.symm,
    lintegral_Ioi_rpow (by linarith) hR, show (finrank ℝ E : ℝ) - 1 + b + 1 = finrank ℝ E + b by
    ring, ← div_neg, mul_div_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  ring

/-- `∫_{B(0,R)} ‖x‖ᵇ dμ < ∞` for `b > -dim E` (any `R`; `E` may be trivial). -/
theorem lintegral_ball_norm_rpow_lt_top {b R : ℝ} (hb : -(finrank ℝ E : ℝ) < b) :
    ∫⁻ x in ball 0 R, ‖x‖ₑ ^ b ∂μ < ⊤ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hb0 : 0 < b := by simpa [finrank_zero_of_subsingleton] using hb
    simp [Subsingleton.elim _ (0 : E), ENNReal.zero_rpow_of_pos hb0]
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  rw [lintegral_ball_norm_rpow μ hb hR]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

/-- `∫_{‖x‖ ≥ R} ‖x‖ᵇ dμ < ∞` for `b < -dim E` and `R > 0` (`E` may be trivial). -/
theorem lintegral_compl_ball_norm_rpow_lt_top {b R : ℝ} (hb : b < -(finrank ℝ E : ℝ))
    (hR : 0 < R) : ∫⁻ x in (ball 0 R)ᶜ, ‖x‖ₑ ^ b ∂μ < ⊤ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h : (ball (0 : E) R)ᶜ = ∅ := by ext x; simp [Subsingleton.elim x 0, hR]
    simp [h]
  rw [lintegral_compl_ball_norm_rpow μ hb hR]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

/-- **Near part** of the radial profile of a Lipschitz function (`A_σ`):
`∫_{B(0,R)} ‖h‖^{(1-σ)q - n} dμ = n R^{(1-σ)q} / ((1-σ)q) · μ(B(0,1))` for `σ < 1`, `q > 0`. -/
theorem lintegral_ball_norm_rpow_near [Nontrivial E] {σ q R : ℝ} (hσ : σ < 1) (hq : 0 < q)
    (hR : 0 < R) : ∫⁻ x in ball 0 R, ‖x‖ₑ ^ ((1 - σ) * q - finrank ℝ E) ∂μ =
      ENNReal.ofReal (finrank ℝ E * R ^ ((1 - σ) * q) / ((1 - σ) * q)) * μ (ball 0 1) := by
  rw [lintegral_ball_norm_rpow μ (by nlinarith) hR,
    show (finrank ℝ E : ℝ) + ((1 - σ) * q - finrank ℝ E) = (1 - σ) * q by ring]

/-- **Far part** of the radial profile of a bounded function (`B_σ`):
`∫_{‖h‖ ≥ R} ‖h‖^{-(n + σq)} dμ = n R^{-σq} / (σq) · μ(B(0,1))` for `σ > 0`, `q > 0`. -/
theorem lintegral_compl_ball_norm_rpow_far [Nontrivial E] {σ q R : ℝ} (hσ : 0 < σ) (hq : 0 < q)
    (hR : 0 < R) : ∫⁻ x in (ball 0 R)ᶜ, ‖x‖ₑ ^ (-(finrank ℝ E + σ * q)) ∂μ =
      ENNReal.ofReal (finrank ℝ E * R ^ (-(σ * q)) / (σ * q)) * μ (ball 0 1) := by
  rw [lintegral_compl_ball_norm_rpow μ (by nlinarith) hR,
    show (finrank ℝ E : ℝ) + -(finrank ℝ E + σ * q) = -(σ * q) by ring, neg_neg]

/-- **The near/far radial profile** of a Lipschitz function: for `0 < σ < 1`, `q > 0`, `R > 0` and
constants `c₁, c₂ < ∞`, the profile equal to `c₁ ‖h‖^{(1-σ)q - n}` on `‖h‖ < R` and to
`c₂ ‖h‖^{-(n+σq)}` on `‖h‖ ≥ R` has integral
`(c₁ n R^{(1-σ)q} / ((1-σ)q) + c₂ n R^{-σq} / (σq)) · μ(B(0,1))`. -/
theorem lintegral_near_far_profile [Nontrivial E] {σ q R : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (hq : 0 < q) (hR : 0 < R) {c₁ c₂ : ℝ≥0∞} (hc₁ : c₁ ≠ ⊤) (hc₂ : c₂ ≠ ⊤) :
    ∫⁻ h, (if ‖h‖ < R then c₁ * ‖h‖ₑ ^ ((1 - σ) * q - finrank ℝ E)
      else c₂ * ‖h‖ₑ ^ (-(finrank ℝ E + σ * q))) ∂μ =
      (c₁ * ENNReal.ofReal (finrank ℝ E * R ^ ((1 - σ) * q) / ((1 - σ) * q)) +
        c₂ * ENNReal.ofReal (finrank ℝ E * R ^ (-(σ * q)) / (σ * q))) * μ (ball 0 1) := by
  rw [← lintegral_add_compl _ measurableSet_ball,
    setLIntegral_congr_fun measurableSet_ball fun h hh ↦ ite_eq_left (mem_ball_zero_iff.1 hh),
    setLIntegral_congr_fun measurableSet_ball.compl fun h hh ↦
      ite_eq_right (by simpa using hh), lintegral_const_mul' _ _ hc₁, lintegral_const_mul' _ _ hc₂,
    lintegral_ball_norm_rpow_near μ hσ₁ hq hR, lintegral_compl_ball_norm_rpow_far μ hσ₀ hq hR]
  ring

/-- **Dilation of the truncated kernel**: for `a, b > 0`, `q ≥ 0` and `sq ≥ 0`,
`∫ min(a‖h‖, b)^q / ‖h‖^{n+sq} dμ = a^{sq} b^{q-sq} ∫ min(‖h‖, 1)^q / ‖h‖^{n+sq} dμ`
(substitute `h = (b/a) k`). Both sides may be infinite (e.g. for `s ≥ 1`). -/
theorem lintegral_min_rpow_div_eq {s q a b : ℝ} (hq : 0 ≤ q) (hsq : 0 ≤ s * q) (ha : 0 < a)
    (hb : 0 < b) :
    ∫⁻ h, ENNReal.ofReal (min (a * ‖h‖) b) ^ q / ‖h‖ₑ ^ (finrank ℝ E + s * q) ∂μ =
      ENNReal.ofReal (a ^ (s * q) * b ^ (q - s * q)) *
        ∫⁻ h, ENNReal.ofReal (min ‖h‖ 1) ^ q / ‖h‖ₑ ^ (finrank ℝ E + s * q) ∂μ := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set c : ℝ := b / a with hc_def
  have hc : 0 < c := div_pos hb ha
  have he : 0 ≤ n + s * q := by positivity
  set T : E → ℝ≥0∞ := fun h ↦ ENNReal.ofReal (min ‖h‖ 1) ^ q / ‖h‖ₑ ^ (n + s * q)
  -- the integrand at `c • k` is a constant multiple of the truncated kernel at `k`
  have hpt : ∀ k : E, ENNReal.ofReal (min (a * ‖c • k‖) b) ^ q / ‖c • k‖ₑ ^ (n + s * q) =
      ENNReal.ofReal (b ^ q / c ^ (n + s * q)) * T k := by
    intro k
    have hmin : min (a * ‖c • k‖) b = b * min ‖k‖ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hc.le, mul_min_of_nonneg _ _ hb.le, mul_one, hc_def,
        ← mul_assoc, mul_div_cancel₀ _ ha.ne']
    rw [hmin, eNorm_smul, Real.eNorm_of_nonneg hc.le, ENNReal.ofReal_mul hb.le,
      ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.mul_rpow_of_nonneg _ _ he,
      ENNReal.mul_div_mul_comm
        (Or.inl (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hc) ENNReal.ofReal_ne_top).ne')
        (Or.inl (ENNReal.rpow_ne_top_of_nonneg he ENNReal.ofReal_ne_top)),
      ENNReal.ofReal_rpow_of_pos hb, ENNReal.ofReal_rpow_of_pos hc,
      ← ENNReal.ofReal_div_of_pos (by positivity)]
  set F : E → ℝ≥0∞ := fun h ↦ ENNReal.ofReal (min (a * ‖h‖) b) ^ q / ‖h‖ₑ ^ (n + s * q)
  have hdil := lintegral_map_equiv (μ := μ) F (Homeomorph.smulOfNeZero c hc.ne').toMeasurableEquiv
  rw [show ⇑(Homeomorph.smulOfNeZero c hc.ne').toMeasurableEquiv = (c • · : E → E) from rfl,
    Measure.map_addHaar_smul μ hc.ne', lintegral_smul_measure] at hdil
  simp only [F, hpt] at hdil
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, abs_of_pos (by positivity)] at hdil
  have hI : ∫⁻ h, F h ∂μ = ENNReal.ofReal (c ^ finrank ℝ E) *
      (ENNReal.ofReal (b ^ q / c ^ (n + s * q)) * ∫⁻ k, T k ∂μ) := by
    rw [← hdil, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  rw [hI, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [hc_def, Real.rpow_add (div_pos hb ha), ← Real.rpow_natCast,
    Real.div_rpow hb.le ha.le, Real.div_rpow hb.le ha.le, Real.rpow_sub hb]
  field_simp

/-- **The truncated kernel**: `∫ min(‖h‖, 1)^q / ‖h‖^{n+sq} dμ = n / (q s (1-s)) · μ(B(0,1))`
for `0 < s < 1` and `q > 0` (`|h| < 1` contributes `n/(q(1-s))`, `|h| ≥ 1` contributes
`n/(sq)`). -/
theorem lintegral_min_norm_rpow_div [Nontrivial E] {s q : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hq : 0 < q) :
    ∫⁻ h, ENNReal.ofReal (min ‖h‖ 1) ^ q / ‖h‖ₑ ^ (finrank ℝ E + s * q) ∂μ =
      ENNReal.ofReal (finrank ℝ E / (q * s * (1 - s))) * μ (ball 0 1) := by
  have hsq : 0 < s * q := mul_pos hs₀ hq
  have hqs : 0 < q - s * q := by nlinarith
  have hne : ∀ᵐ h ∂μ, h ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  rw [← lintegral_add_compl _ (measurableSet_ball (x := (0 : E)) (ε := 1))]
  have hnear :
      ∫⁻ h in ball 0 1, ENNReal.ofReal (min ‖h‖ 1) ^ q / ‖h‖ₑ ^ (finrank ℝ E + s * q) ∂μ =
      ∫⁻ h in ball 0 1, ‖h‖ₑ ^ (q - (finrank ℝ E + s * q)) ∂μ := by
    refine setLIntegral_congr_fun_ae measurableSet_ball (hne.mono fun h h0 hh ↦ ?_)
    rw [mem_ball_zero_iff] at hh
    rw [min_eq_left hh.le, ofReal_norm, ENNReal.rpow_sub _ _ (eNorm_ne_zero.2 h0) eNorm_ne_top]
  have hfar :
      ∫⁻ h in (ball 0 1)ᶜ, ENNReal.ofReal (min ‖h‖ 1) ^ q / ‖h‖ₑ ^ (finrank ℝ E + s * q) ∂μ =
      ∫⁻ h in (ball 0 1)ᶜ, ‖h‖ₑ ^ (-(finrank ℝ E + s * q)) ∂μ := by
    refine setLIntegral_congr_fun measurableSet_ball.compl fun h hh ↦ ?_
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hh
    rw [min_eq_right hh, ENNReal.ofReal_one, ENNReal.one_rpow, ENNReal.rpow_neg, one_div]
  rw [hnear, hfar, lintegral_ball_norm_rpow μ (by linarith) one_pos,
    lintegral_compl_ball_norm_rpow μ (by linarith) one_pos,
    show (finrank ℝ E : ℝ) + (q - (finrank ℝ E + s * q)) = q - s * q by ring,
    show (finrank ℝ E : ℝ) + -(finrank ℝ E + s * q) = -(s * q) by ring, neg_neg, Real.one_rpow,
    Real.one_rpow, mul_one, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  have h1s : 1 - s ≠ 0 := (sub_pos.2 hs₁).ne'
  field_simp
  ring

/-- `∫ min(a‖h‖, b)^q / ‖h‖^{n+sq} dμ = n a^{sq} b^{q-sq} / (q s (1-s)) · μ(B(0,1))` for
`0 < s < 1`, `q > 0` and `a, b ≥ 0`. -/
theorem lintegral_min_rpow_div [Nontrivial E] {s q a b : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hq : 0 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫⁻ h, ENNReal.ofReal (min (a * ‖h‖) b) ^ q / ‖h‖ₑ ^ (finrank ℝ E + s * q) ∂μ =
      ENNReal.ofReal (finrank ℝ E * a ^ (s * q) * b ^ (q - s * q) / (q * s * (1 - s))) *
        μ (ball 0 1) := by
  have hsq : 0 < s * q := mul_pos hs₀ hq
  have hqs : 0 < q - s * q := by nlinarith
  rcases ha.eq_or_lt with rfl | ha
  · simp [ENNReal.zero_rpow_of_pos hq, Real.zero_rpow hsq.ne', min_eq_left hb]
  rcases hb.eq_or_lt with rfl | hb
  · simp [ENNReal.zero_rpow_of_pos hq, Real.zero_rpow hqs.ne',
      min_eq_right (mul_nonneg ha.le (norm_nonneg _))]
  rw [lintegral_min_rpow_div_eq μ hq.le hsq.le ha hb, lintegral_min_norm_rpow_div μ hs₀ hs₁ hq,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-- `∫ min(a‖h‖, b)^q / ‖h‖^{n+sq} dμ < ∞` for `0 < s < 1`, `q > 0` and `a, b ≥ 0`. -/
theorem lintegral_min_rpow_div_lt_top {s q a b : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hq : 0 < q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫⁻ h, ENNReal.ofReal (min (a * ‖h‖) b) ^ q / ‖h‖ₑ ^ (finrank ℝ E + s * q) ∂μ < ⊤ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h0 : ∀ h : E, ENNReal.ofReal (min (a * ‖h‖) b) ^ q /
        ‖h‖ₑ ^ (finrank ℝ E + s * q) = 0 := fun h ↦ by
      simp [Subsingleton.elim h 0, min_eq_left hb, ENNReal.zero_rpow_of_pos hq]
    simp only [h0, lintegral_zero, ENNReal.zero_lt_top]
  rw [lintegral_min_rpow_div μ hs₀ hs₁ hq ha hb]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

/-! ### The Lipschitz kernel -/

/-- The radial kernel `κ(h) = ‖h‖^{-(s + n/p)} min(L‖h‖, B)` (`n = dim E`, `1/∞ = 0`). It
dominates the order-`s`, exponent-`p` difference quotient `‖x - y‖^{-(s+n/p)} ‖φ x - φ y‖` of a
function `φ` that is `L`-Lipschitz with oscillation at most `B`, at `h = x - y`
(`PDEResLib.rpow_mul_le_fracLipKernel`). It vanishes at `h = 0` when `B ≥ 0`. -/
def fracLipKernel (p : ℝ≥0∞) (s L B : ℝ) (h : E) : ℝ :=
  ‖h‖ ^ (-(s + finrank ℝ E * p⁻¹.toReal)) * min (L * ‖h‖) B

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- If `t ≤ L‖h‖` and `t ≤ B` (e.g. `t = ‖φ x - φ y‖` with `h = x - y`), then
`‖h‖^{-(s+n/p)} t ≤ κ_{L,B}(h)`. -/
theorem rpow_mul_le_fracLipKernel {p : ℝ≥0∞} {s L B t : ℝ} {h : E} (hL : t ≤ L * ‖h‖)
    (hB : t ≤ B) : ‖h‖ ^ (-(s + finrank ℝ E * p⁻¹.toReal)) * t ≤ fracLipKernel p s L B h :=
  mul_le_mul_of_nonneg_left (le_min hL hB) (Real.rpow_nonneg (norm_nonneg _) _)

omit [FiniteDimensional ℝ E] in
/-- The kernel `κ_{L,B}` is measurable. -/
theorem measurable_fracLipKernel (p : ℝ≥0∞) (s L B : ℝ) :
    Measurable (fracLipKernel (E := E) p s L B) :=
  (measurable_norm.pow_const _).mul ((measurable_const.mul measurable_norm).min measurable_const)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- `‖κ_{L,B}(h)‖ₑ^p = min(L‖h‖, B)^p / ‖h‖ₑ^{n + sp}` for `0 < p < ∞` and `L, B ≥ 0` (both
sides vanish at `h = 0`). -/
theorem enorm_fracLipKernel_rpow {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ⊤) {s L B : ℝ} (hL : 0 ≤ L)
    (hB : 0 ≤ B) (h : E) :
    ‖fracLipKernel p s L B h‖ₑ ^ p.toReal =
      ENNReal.ofReal (min (L * ‖h‖) B) ^ p.toReal / ‖h‖ₑ ^ (finrank ℝ E + s * p.toReal) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  have hm : 0 ≤ min (L * ‖h‖) B := le_min (mul_nonneg hL (norm_nonneg _)) hB
  rcases eq_or_ne h 0 with rfl | h0
  · simp [fracLipKernel, min_eq_left hB, ENNReal.zero_rpow_of_pos hq]
  have hr : 0 < ‖h‖ := norm_pos_iff.2 h0
  rw [fracLipKernel, Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg hr.le _) hm),
    ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← ENNReal.ofReal_rpow_of_pos hr, ofReal_norm,
    ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, mul_comm, div_eq_mul_inv,
    ← ENNReal.rpow_neg, ENNReal.toReal_inv]
  congr 2
  field_simp
  ring

/-- `‖κ_{L,B}‖_{Lᵖ}^p = L^{sp} B^{p-sp} ∫ min(‖h‖, 1)^p / ‖h‖^{n+sp} dμ` for `0 < p < ∞`,
`s ≥ 0` and `L, B > 0`. -/
theorem eLpNorm_fracLipKernel_rpow {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ⊤) {s L B : ℝ} (hs : 0 ≤ s)
    (hL : 0 < L) (hB : 0 < B) :
    eLpNorm (fracLipKernel p s L B) p μ ^ p.toReal =
      ENNReal.ofReal (L ^ (s * p.toReal) * B ^ (p.toReal - s * p.toReal)) *
        ∫⁻ h, ENNReal.ofReal (min ‖h‖ 1) ^ p.toReal / ‖h‖ₑ ^ (finrank ℝ E + s * p.toReal) ∂μ := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp
    (measurable_fracLipKernel p s L B).aestronglyMeasurable, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]
  simp_rw [enorm_fracLipKernel_rpow hp₀ hp hL.le hB.le]
  exact lintegral_min_rpow_div_eq μ hq.le (mul_nonneg hs hq.le) hL hB

/-- **Scaling of the kernel**: `‖κ_{L,B}‖_{Lᵖ} = L^s B^{1-s} ‖κ_{1,1}‖_{Lᵖ}` for `0 < p < ∞`,
`s ≥ 0` and `L, B > 0`. -/
theorem eLpNorm_fracLipKernel_eq_mul {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ⊤) {s L B : ℝ} (hs : 0 ≤ s)
    (hL : 0 < L) (hB : 0 < B) :
    eLpNorm (fracLipKernel p s L B) p μ =
      ENNReal.ofReal (L ^ s * B ^ (1 - s)) * eLpNorm (fracLipKernel p s 1 1) p μ := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  refine ENNReal.rpow_left_injective hq.ne' ?_
  have h1 := eLpNorm_fracLipKernel_rpow μ hp₀ hp hs one_pos one_pos
  simp only [Real.one_rpow, mul_one, ENNReal.ofReal_one, one_mul] at h1
  dsimp only
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, eLpNorm_fracLipKernel_rpow μ hp₀ hp hs hL hB, h1,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hL.le, ← Real.rpow_mul hB.le,
    sub_mul, one_mul]

/-- **`Lᵖ` norm of the kernel**: for `0 < p < ∞`, `0 < s < 1` and `L, B ≥ 0`,
`‖κ_{L,B}‖_{Lᵖ} = L^s B^{1-s} (n / (p s (1-s)) · μ(B(0,1)))^{1/p}`. -/
theorem eLpNorm_fracLipKernel [Nontrivial E] {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ⊤) {s L B : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hL : 0 ≤ L) (hB : 0 ≤ B) :
    eLpNorm (fracLipKernel p s L B) p μ = ENNReal.ofReal (L ^ s * B ^ (1 - s)) *
      (ENNReal.ofReal (finrank ℝ E / (p.toReal * s * (1 - s))) * μ (ball 0 1)) ^ p.toReal⁻¹ := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  have h1s : 0 < 1 - s := sub_pos.2 hs₁
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp
    (measurable_fracLipKernel p s L B).aestronglyMeasurable]
  simp_rw [enorm_fracLipKernel_rpow hp₀ hp hL hB]
  rw [lintegral_min_rpow_div μ hs₀ hs₁ hq hL hB,
    show (finrank ℝ E : ℝ) * L ^ (s * p.toReal) * B ^ (p.toReal - s * p.toReal) /
      (p.toReal * s * (1 - s)) = (L ^ s * B ^ (1 - s)) ^ p.toReal *
        (finrank ℝ E / (p.toReal * s * (1 - s))) by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hL,
        ← Real.rpow_mul hB, sub_mul, one_mul]
      ring,
    ENNReal.ofReal_mul (by positivity), mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le, ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one, one_div]

/-- `‖κ_{L,B}‖_{Lᵖ} < ∞` for `0 < p < ∞`, `0 < s < 1` and `L, B ≥ 0`. -/
theorem eLpNorm_fracLipKernel_lt_top {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ⊤) {s L B : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hL : 0 ≤ L) (hB : 0 ≤ B) :
    eLpNorm (fracLipKernel p s L B) p μ < ⊤ := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp
    (measurable_fracLipKernel p s L B).aestronglyMeasurable]
  simp_rw [enorm_fracLipKernel_rpow hp₀ hp hL hB]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (lintegral_min_rpow_div_lt_top μ hs₀ hs₁ hq hL hB).ne

/-! ### Products with a convolution-type kernel -/

/-- **Product kernel bound**: if `‖F(x, y)‖ ≤ ‖g(y)‖ ‖k(x - y)‖` for `μ' × ν`-a.e. `(x, y)`,
where `μ' ≤ ν₀` and `ν₀` is right-invariant, then
`‖F‖_{Lᵖ(μ' × ν)} ≤ ‖g‖_{Lᵖ(ν)} ‖k‖_{Lᵖ(ν₀)}` for `0 < p < ∞` (Tonelli and translation
invariance). -/
theorem eLpNorm_prod_le_of_le_mul {G K H : Type*} [NormedAddCommGroup G] [NormedAddCommGroup K]
    [NormedAddCommGroup H] {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ⊤) {ν₀ μ' ν : Measure E}
    [ν₀.IsAddRightInvariant] [SFinite μ'] [SFinite ν] (hμ : μ' ≤ ν₀) {g : E → G} {k : E → K}
    {F : E × E → H} (hFm : AEStronglyMeasurable F (μ'.prod ν)) (hg : AEStronglyMeasurable g ν)
      (hk : StronglyMeasurable k)
    (hF : ∀ᵐ z ∂(μ'.prod ν), ‖F z‖ ≤ ‖g z.2‖ * ‖k (z.1 - z.2)‖) :
    eLpNorm F p (μ'.prod ν) ≤ eLpNorm g p ν * eLpNorm k p ν₀ := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  have hk' : Measurable fun z : E × E ↦ ‖k (z.1 - z.2)‖ₑ :=
    hk.eNorm.comp (measurable_fst.sub measurable_snd)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hFm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hg,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hk.aestronglyMeasurable,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  refine (lintegral_mono_ae (g := fun z ↦ ‖g z.2‖ₑ ^ p.toReal * ‖k (z.1 - z.2)‖ₑ ^ p.toReal)
    (hF.mono fun z hz ↦ ?_)).trans ?_
  · have hnorm := ENNReal.ofReal_le_ofReal hz
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm] at hnorm
    simpa only [eNorm_norm, ENNReal.mul_rpow_of_nonneg _ _ hq.le] using
      ENNReal.rpow_le_rpow hnorm hq.le
  rw [lintegral_prod_symm (fun z : E × E ↦ ‖g z.2‖ₑ ^ p.toReal * ‖k (z.1 - z.2)‖ₑ ^ p.toReal)
      (((hg.eNorm.pow_const _).comp_snd).mul (hk'.pow_const _).aemeasurable),
    ← lintegral_mul_const'' _ (hg.eNorm.pow_const _)]
  refine lintegral_mono fun y ↦ ?_
  have hky : Measurable fun x ↦ ‖k (x - y)‖ₑ ^ p.toReal :=
    (hk.eNorm.comp (measurable_id.sub_const y)).pow_const _
  dsimp only
  rw [lintegral_const_mul _ hky, ← lintegral_sub_right_eq_self (fun h ↦ ‖k h‖ₑ ^ p.toReal) y]
  gcongr

/-! ### The singular weight on bounded sets -/

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Translation of an integral over a ball: `∫_{B(x,R)} f(y - x) dμ(y) = ∫_{B(0,R)} f dμ`. -/
theorem setLIntegral_ball_norm_sub [μ.IsAddLeftInvariant] (f : E → ℝ≥0∞) (x : E) (R : ℝ) :
    ∫⁻ y in ball x R, f (y - x) ∂μ = ∫⁻ h in ball 0 R, f h ∂μ := by
  have hpre : (· - x) ⁻¹' ball (0 : E) R = ball x R := by ext y; simp [dist_eq_norm]
  rw [← hpre]
  exact (measurePreserving_sub_right μ x).setLIntegral_comp_preimage_emb
    (measurableEmbedding_subRight x) f _

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The real power of the norm is dominated by the `ℝ≥0∞`-power: `ofReal (‖x‖ ^ c) ≤ ‖x‖ₑ ^ c`
(equality off `x = 0`). -/
theorem ofReal_norm_rpow_le_enorm_rpow (x : E) (c : ℝ) :
    ENNReal.ofReal (‖x‖ ^ c) ≤ ‖x‖ₑ ^ c := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases lt_trichotomy c 0 with hc | rfl | hc
    · simp [ENNReal.zero_rpow_of_neg hc]
    · simp
    · simp [Real.zero_rpow hc.ne']
  · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hx)]

/-- **The singular weight is integrable on bounded sets**: for bounded `U, V ⊆ E` and `a < dim E`,
`∫_U ∫_V ‖x - y‖^{-a} dμ(y) dμ(x) < ∞` (no measurability of `U`, `V` is needed). The integrand is
the `ℝ≥0∞`-power, which is `∞` on the diagonal when `a > 0`, so this also bounds
`ENNReal.ofReal (‖x - y‖ ^ (-a))`. -/
theorem lintegral_prod_norm_sub_rpow_lt_top {U V : Set E} (hU : Bornology.IsBounded U)
    (hV : Bornology.IsBounded V) {a : ℝ} (ha : a < finrank ℝ E) :
    ∫⁻ z, ‖z.1 - z.2‖ₑ ^ (-a) ∂((μ.restrict U).prod (μ.restrict V)) < ⊤ := by
  obtain ⟨R, hR, hUR⟩ := (hU.union hV).subset_ball_lt 0 0
  have hC : ∫⁻ h in ball (0 : E) (2 * R), ‖h‖ₑ ^ (-a) ∂μ < ⊤ :=
    lintegral_ball_norm_rpow_lt_top μ (by linarith)
  set C : ℝ≥0∞ := ∫⁻ h in ball (0 : E) (2 * R), ‖h‖ₑ ^ (-a) ∂μ
  have hinner : ∀ x ∈ ball (0 : E) R, ∫⁻ y, ‖x - y‖ₑ ^ (-a) ∂(μ.restrict V) ≤ C := by
    intro x hx
    have hsub : V ⊆ ball x (2 * R) := fun y hy ↦ by
      have h1 := mem_ball_zero_iff.1 (hUR (Or.inr hy))
      have h2 := mem_ball_zero_iff.1 hx
      rw [mem_ball, dist_eq_norm]
      calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
        _ < 2 * R := by linarith
    calc ∫⁻ y, ‖x - y‖ₑ ^ (-a) ∂(μ.restrict V) ≤ ∫⁻ y in ball x (2 * R), ‖y - x‖ₑ ^ (-a) ∂μ := by
          simp_rw [eNorm_sub_rev x]
          exact lintegral_mono_set hsub
      _ = C := setLIntegral_ball_norm_sub μ (fun h ↦ ‖h‖ₑ ^ (-a)) x _
  have hmeas : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ₑ ^ (-a) :=
    (measurable_fst.sub measurable_snd).eNorm.pow_const _
  calc ∫⁻ z, ‖z.1 - z.2‖ₑ ^ (-a) ∂((μ.restrict U).prod (μ.restrict V))
      = ∫⁻ x in U, ∫⁻ y, ‖x - y‖ₑ ^ (-a) ∂(μ.restrict V) ∂μ := lintegral_prod _ hmeas.aemeasurable
    _ ≤ ∫⁻ x in ball 0 R, ∫⁻ y, ‖x - y‖ₑ ^ (-a) ∂(μ.restrict V) ∂μ :=
        lintegral_mono_set fun x hx ↦ hUR (Or.inl hx)
    _ ≤ ∫⁻ _ in ball (0 : E) R, C ∂μ := setLIntegral_mono measurable_const hinner
    _ = C * μ (ball 0 R) := setLIntegral_const _ C
    _ < ⊤ := ENNReal.mul_lt_top hC measure_ball_lt_top

/-- Real-valued form of `PDEResLib.lintegral_prod_norm_sub_rpow_lt_top`:
`∫_U ∫_V ‖x - y‖^{-a} < ∞` for bounded `U, V` and `a < dim E`, the weight taken in `ℝ`
(so `0` on the diagonal when `a ≠ 0`). -/
theorem lintegral_prod_ofReal_norm_sub_rpow_lt_top {U V : Set E} (hU : Bornology.IsBounded U)
    (hV : Bornology.IsBounded V) {a : ℝ} (ha : a < finrank ℝ E) :
    ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ (-a)) ∂((μ.restrict U).prod (μ.restrict V)) < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_)
    (lintegral_prod_norm_sub_rpow_lt_top μ hU hV ha)
  exact ofReal_norm_rpow_le_enorm_rpow (z.1 - z.2) (-a)

end PDEResLib
