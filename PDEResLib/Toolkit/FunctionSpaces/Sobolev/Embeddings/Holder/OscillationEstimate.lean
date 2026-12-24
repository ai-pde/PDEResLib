import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Linear
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Oscillation estimates for `C¹` functions on star-shaped sets

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`, `F` a real Banach space, and `ψ : E → F` a `C¹` function on an open set `U`. This file
proves the pointwise estimates behind Morrey's inequality, for any set `S ⊆ U` which is
star-shaped with respect to a point `x ∈ S` and contained in `closedBall x R`:

* (Morrey form) for `n < p ≤ ∞`, `1 ≤ p`,
  `∫_S ‖ψ y - ψ x‖ dμ(y) ≤ R μ(S)^{1 - 1/p} (1 - n/p)⁻¹ ‖Dψ‖_{Lᵖ(S)}`;
* (Riesz-potential form) for `n ≥ 1`,
  `∫_S ‖ψ y - ψ x‖ dμ(y) ≤ (Rⁿ / n) ∫_S ‖Dψ z‖ / ‖z - x‖^{n-1} dμ(z)`.

From the Morrey form follow, for a convex set `S`, the two-point estimate
`‖ψ x - ψ y‖ ≤ 2 R μ(S)^{-1/p} (1 - n/p)⁻¹ ‖Dψ‖_{Lᵖ(S)}` and the sup bound
`‖ψ x‖ ≤ μ(S)^{-1/p} (‖ψ‖_{Lᵖ(S)} + R (1 - n/p)⁻¹ ‖Dψ‖_{Lᵖ(S)})`, and on balls of `E` the Hölder
estimate `‖ψ x - ψ y‖ ≤ 3 μ(B₁)^{-1/p} (1 - n/p)⁻¹ ‖x - y‖^{1 - n/p} ‖Dψ‖_{Lᵖ(B)}`, where `B` is
the ball of radius `‖x - y‖` around the midpoint of `x` and `y`.

## Main results

* `PDEResLib.enorm_sub_le_lintegral_fderiv_segment`: the fundamental theorem of calculus along a
  segment, `‖ψ y - ψ x‖ ≤ ∫₀¹ ‖Dψ (x + t (y - x))‖ ‖y - x‖ dt`.
* `PDEResLib.setLIntegral_enorm_sub_le_of_starShaped`: the Morrey form.
* `PDEResLib.setLIntegral_enorm_sub_le_riesz_of_starShaped`: the Riesz-potential form, which
  contains Evans' local estimate `∫_{B(x,r)} |v(y) - v(x)| dy ≤ (rⁿ/n) ∫_{B(x,r)} |Dv|/|x-z|^{n-1}`.
* `PDEResLib.enorm_sub_le_of_convex`, `PDEResLib.enorm_le_of_convex`: the two-point estimate and
  the sup bound on convex sets.
* `PDEResLib.enorm_sub_le_of_ball`, `PDEResLib.enorm_le_of_ball`: the forms on balls of `E`.

## Implementation notes

The proof does not use polar coordinates. Writing `ψ y - ψ x` as an integral along the segment,
Tonelli and the change of variables `z = x + t (y - x)` (`PDEResLib.lintegral_comp_homothety`)
give `∫_S ‖ψ y - ψ x‖ ≤ ∫₀¹ t^{-n} ∫_{S_t} ‖Dψ z‖ ‖z - x‖ / t dz dt`, where
`S_t = x + t (S - x) ⊆ S` has measure `tⁿ μ(S)`. For the Morrey form bound `‖z - x‖ ≤ t R` and
apply Hölder's inequality on `S_t`; the remaining integral is `∫₀¹ t^{-n/p} dt = (1 - n/p)⁻¹`.
For the Riesz form integrate first in `t`: `z ∈ S_t` forces `t ≥ ‖z - x‖ / R`. All estimates are
stated with lower Lebesgue integrals and `eLpNorm`, so they need no integrability hypotheses. The
exponent `p = ∞` is included: then `p.toReal = 0` and `n / p.toReal = 1 / p.toReal = 0`.
-/

open MeasureTheory Set Filter Topology Metric Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-! ### The fundamental theorem of calculus along a segment -/

/-- **Fundamental theorem of calculus along a segment**: if `ψ` is `C¹` on an open set `U`
containing the segment `[x, y]`, then `‖ψ y - ψ x‖ ≤ ∫₀¹ ‖Dψ (x + t (y - x))‖ ‖y - x‖ dt`. -/
theorem enorm_sub_le_lintegral_fderiv_segment {ψ : E → F} {U : Set E} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ 1 ψ U) {x y : E} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ U) :
    ‖ψ y - ψ x‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ ψ (x + t • (y - x))‖ₑ * ‖y - x‖ₑ := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => ψ (x + t • (y - x)))
      (fderiv ℝ ψ (x + t • (y - x)) (y - x)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h1 : DifferentiableAt ℝ ψ (x + t • (y - x)) :=
      (hψ.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hseg t ht))
    have h2 : HasDerivAt (fun u : ℝ => x + u • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    exact h1.hasFDerivAt.comp_hasDerivAt t h2
  have hc : ContinuousOn (fun t : ℝ => fderiv ℝ ψ (x + t • (y - x)) (y - x)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hψ.continuousOn_fderiv_of_isOpen hU le_rfl).comp
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      fun t ht => hseg t ht).clm_apply continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at hftc
  rw [← hftc, intervalIntegral.integral_of_le zero_le_one]
  exact (enorm_integral_le_lintegral_enorm _).trans
    (lintegral_mono fun t => ContinuousLinearMap.le_opENorm _ _)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-! ### Tonelli and the change of variables -/

/-- Integrating the fundamental theorem of calculus over a measurable set `S ⊆ U` star-shaped with
respect to `x`: `∫_S ‖ψ y - ψ x‖ dμ(y) ≤ ∫₀¹ ∫_S ‖Dψ (x + t (y - x))‖ ‖y - x‖ dμ(y) dt`. -/
theorem setLIntegral_enorm_sub_le_lintegral_segment {ψ : E → F} {U : Set E} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ 1 ψ U) {S : Set E} (hS : MeasurableSet S) (hSU : S ⊆ U) {x : E}
    (hstar : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ S) [SFinite μ] :
    ∫⁻ y in S, ‖ψ y - ψ x‖ₑ ∂μ ≤
      ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in S, ‖fderiv ℝ ψ (x + t • (y - x))‖ₑ * ‖y - x‖ₑ ∂μ := by
  have hmeas : Measurable (Function.uncurry fun (y : E) (t : ℝ) =>
      ‖fderiv ℝ ψ (x + t • (y - x))‖ₑ * ‖y - x‖ₑ) :=
    ((measurable_fderiv ℝ ψ).comp (by fun_prop)).enorm.mul (by fun_prop)
  calc ∫⁻ y in S, ‖ψ y - ψ x‖ₑ ∂μ
      ≤ ∫⁻ y in S, (∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ ψ (x + t • (y - x))‖ₑ * ‖y - x‖ₑ) ∂μ :=
        setLIntegral_mono' hS fun y hy =>
          enorm_sub_le_lintegral_fderiv_segment hU hψ fun t ht => hSU (hstar y hy t ht)
    _ = _ := lintegral_lintegral_swap hmeas.aemeasurable

/-- The homothety `y ↦ x + t (y - x)` maps `S` onto `S_t = {z | x + t⁻¹ (z - x) ∈ S}`, and
`∫_S G (x + t (y - x)) dμ(y) = t^{-n} ∫_{S_t} G dμ`. -/
theorem setLIntegral_comp_homothety [μ.IsAddHaarMeasure] {S : Set E} (hS : MeasurableSet S)
    (x : E) {t : ℝ} (ht : 0 < t) (G : E → ℝ≥0∞) :
    ∫⁻ y in S, G (x + t • (y - x)) ∂μ = ENNReal.ofReal (t ^ finrank ℝ E)⁻¹ *
      ∫⁻ z in (fun z => x + t⁻¹ • (z - x)) ⁻¹' S, G z ∂μ := by
  have hA : MeasurableSet ((fun z : E => x + t⁻¹ • (z - x)) ⁻¹' S) :=
    hS.preimage (by fun_prop)
  rw [← lintegral_indicator hS, ← lintegral_indicator hA]
  have key : ∀ y, S.indicator (fun y => G (x + t • (y - x))) y =
      ((fun z : E => x + t⁻¹ • (z - x)) ⁻¹' S).indicator G (x + t • (y - x)) := by
    intro y
    have : x + t⁻¹ • (x + t • (y - x) - x) = y := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel]
    have hmem : (x + t • (y - x) ∈ (fun z : E => x + t⁻¹ • (z - x)) ⁻¹' S) ↔ y ∈ S := by
      rw [mem_preimage, this]
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, indicator_of_mem (hmem.2 hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt hmem.1 hy)]
  simp_rw [key]
  rw [lintegral_comp_homothety x ht.ne', abs_of_pos (pow_pos ht _)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The image `S_t = x + t (S - x)` of a set `S` star-shaped with respect to `x` lies in `S`. -/
theorem preimage_homothety_subset {S : Set E} {x : E}
    (hstar : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ S) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) : (fun z => x + t⁻¹ • (z - x)) ⁻¹' S ⊆ S := by
  intro z hz
  have := hstar _ hz t ⟨ht0.le, ht1⟩
  rwa [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul, add_sub_cancel] at this

/-- The measure of `S_t = x + t (S - x)` is `tⁿ μ(S)`. -/
theorem measure_preimage_homothety_inv [μ.IsAddHaarMeasure] {S : Set E} (hS : MeasurableSet S)
    (x : E) {t : ℝ} (ht : 0 < t) :
    μ ((fun z => x + t⁻¹ • (z - x)) ⁻¹' S) = ENNReal.ofReal (t ^ finrank ℝ E) * μ S := by
  rw [measure_preimage_homothety x (inv_ne_zero ht.ne') hS, inv_pow,
    abs_of_pos (inv_pos.2 (pow_pos ht _)), inv_inv]

/-! ### The Morrey form -/

/-- `∫₀¹ t^{-a} dt = (1 - a)⁻¹` for `0 ≤ a < 1`, as a lower integral. -/
theorem lintegral_Ioc_rpow_neg {a : ℝ} (ha : a < 1) :
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-a)) = ENNReal.ofReal (1 - a)⁻¹ := by
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (-a)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hint)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht =>
        Real.rpow_nonneg ht.1.le _)),
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith))]
  congr 1
  rw [Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, neg_add_eq_sub, one_div]

/-- Exponent bookkeeping: for `1 ≤ p` and `n < p`, the exponents `1/p` and `n/p` (computed with
`p.toReal`, which is `0` for `p = ∞`) satisfy `0 ≤ 1/p ≤ 1` and `0 ≤ n/p < 1`. -/
theorem exponent_bounds_of_lt {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hnp : (n : ℝ≥0∞) < p) :
    1 / p.toReal ≤ 1 ∧ (n : ℝ) / p.toReal < 1 := by
  rcases eq_or_ne p ⊤ with rfl | hpt
  · simp
  have hP1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hpt hp1
  have hnP : (n : ℝ) < p.toReal := by
    rw [← ENNReal.toReal_natCast n]; exact ENNReal.toReal_strict_mono hpt hnp
  refine ⟨(div_le_one (by linarith)).2 hP1, (div_lt_one (by linarith)).2 hnP⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Hölder's inequality `∫_A ‖g‖ ≤ ‖g‖_{Lᵖ(A)} μ(A)^{1 - 1/p}`, in lower-integral form. -/
theorem setLIntegral_enorm_le_eLpNorm_mul {G : Type*} [NormedAddCommGroup G] {g : E → G}
    {A : Set E} (hg : AEStronglyMeasurable g (μ.restrict A)) {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    ∫⁻ z in A, ‖g z‖ₑ ∂μ ≤ eLpNorm g p (μ.restrict A) * μ A ^ (1 - 1 / p.toReal) := by
  have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 hg
  rwa [eLpNorm_one_eq_lintegral_eNorm hg, ENNReal.toReal_one, div_one, Measure.restrict_apply_univ]
    at this

variable [μ.IsAddHaarMeasure]

/-- The key estimate for a fixed ratio `t ∈ (0, 1]`:
`t^{-n} ∫_{S_t} ‖Dψ‖ ≤ t^{-n/p} μ(S)^{1 - 1/p} ‖Dψ‖_{Lᵖ(S)}`. -/
theorem homothety_lintegral_fderiv_le {ψ : E → F} {S : Set E} (hS : MeasurableSet S) {x : E}
    (hstar : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ S) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hq : 1 / p.toReal ≤ 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ENNReal.ofReal (t ^ finrank ℝ E)⁻¹ *
        ∫⁻ z in (fun z => x + t⁻¹ • (z - x)) ⁻¹' S, ‖fderiv ℝ ψ z‖ₑ ∂μ ≤
      ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) / p.toReal))) *
        (μ S ^ (1 - 1 / p.toReal) * eLpNormWithoutMeasurability (fderiv ℝ ψ) p (μ.restrict S)) := by
  set A := (fun z => x + t⁻¹ • (z - x)) ⁻¹' S
  set n := finrank ℝ E
  have hq0 : 0 ≤ 1 - 1 / p.toReal := by linarith
  have hAS : A ⊆ S := preimage_homothety_subset hstar ht0 ht1
  have h1 : ∫⁻ z in A, ‖fderiv ℝ ψ z‖ₑ ∂μ ≤
      eLpNormWithoutMeasurability (fderiv ℝ ψ) p (μ.restrict S) *
        (ENNReal.ofReal (t ^ n) ^ (1 - 1 / p.toReal) * μ S ^ (1 - 1 / p.toReal)) := by
    simp_rw [← enorm_norm (fderiv ℝ ψ _)]
    refine (setLIntegral_enorm_le_eLpNorm_mul
      (measurable_fderiv ℝ ψ).norm.aestronglyMeasurable hp1).trans ?_
    have heq : eLpNorm (fun z => ‖fderiv ℝ ψ z‖) p (μ.restrict A) =
        eLpNormWithoutMeasurability (fderiv ℝ ψ) p (μ.restrict A) := by
      rw [← eLpNormWithoutMeasurability_eq (measurable_fderiv ℝ ψ).norm.aestronglyMeasurable]
      exact eLpNormWithoutMeasurability_congr_eNorm_ae (ae_of_all _ fun z => eNorm_norm _)
    rw [measure_preimage_homothety_inv hS x ht0, ENNReal.mul_rpow_of_nonneg _ _ hq0, heq]
    exact mul_le_mul_left (eLpNormWithoutMeasurability_mono_measure
      (f := fderiv ℝ ψ) (p := p) (Measure.restrict_mono_set _ hAS)) _
  calc ENNReal.ofReal (t ^ n)⁻¹ * ∫⁻ z in A, ‖fderiv ℝ ψ z‖ₑ ∂μ
      ≤ ENNReal.ofReal (t ^ n)⁻¹ * (eLpNormWithoutMeasurability (fderiv ℝ ψ) p (μ.restrict S) *
          (ENNReal.ofReal (t ^ n) ^ (1 - 1 / p.toReal) * μ S ^ (1 - 1 / p.toReal))) := by gcongr
    _ = ENNReal.ofReal ((t ^ n)⁻¹ * (t ^ n) ^ (1 - 1 / p.toReal)) *
          (μ S ^ (1 - 1 / p.toReal) * eLpNormWithoutMeasurability (fderiv ℝ ψ) p (μ.restrict S)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0,
          ENNReal.ofReal_mul (by positivity)]
        ring
    _ = _ := by
        congr 2
        rw [← Real.rpow_natCast, ← Real.rpow_neg ht0.le, ← Real.rpow_mul ht0.le,
          ← Real.rpow_add ht0]
        congr 1
        ring

/-- **Oscillation estimate, Morrey form**: let `ψ` be `C¹` on an open set `U`, `S ⊆ U` measurable
and star-shaped with respect to `x`, `‖y - x‖ ≤ R` on `S`, `1 ≤ p` and `n < p` (`p = ∞`
allowed). Then `∫_S ‖ψ y - ψ x‖ dμ(y) ≤ R μ(S)^{1 - 1/p} (1 - n/p)⁻¹ ‖Dψ‖_{Lᵖ(S)}`. -/
theorem setLIntegral_enorm_sub_le_of_starShaped {ψ : E → F} {U : Set E} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ 1 ψ U) {S : Set E} (hS : MeasurableSet S) (hSU : S ⊆ U) {x : E}
    (hstar : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ S) {R : ℝ}
    (hR : ∀ y ∈ S, ‖y - x‖ ≤ R) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hnp : (finrank ℝ E : ℝ≥0∞) < p) :
    ∫⁻ y in S, ‖ψ y - ψ x‖ₑ ∂μ ≤ ENNReal.ofReal R * μ S ^ (1 - 1 / p.toReal) *
      ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ * eLpNorm (fderiv ℝ ψ) p (μ.restrict S) := by
  obtain ⟨hq, ha⟩ := exponent_bounds_of_lt hp1 hnp
  set n := finrank ℝ E
  set L := eLpNorm (fderiv ℝ ψ) p (μ.restrict S)
  refine (setLIntegral_enorm_sub_le_lintegral_segment hU hψ hS hSU hstar).trans ?_
  calc ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in S, ‖fderiv ℝ ψ (x + t • (y - x))‖ₑ * ‖y - x‖ₑ ∂μ
      ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal R *
          (ENNReal.ofReal (t ^ (-((n : ℝ) / p.toReal))) * (μ S ^ (1 - 1 / p.toReal) * L)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        calc ∫⁻ y in S, ‖fderiv ℝ ψ (x + t • (y - x))‖ₑ * ‖y - x‖ₑ ∂μ
            ≤ ∫⁻ y in S, ‖fderiv ℝ ψ (x + t • (y - x))‖ₑ * ENNReal.ofReal R ∂μ := by
              refine setLIntegral_mono' hS fun y hy => ?_
              gcongr
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (hR y hy)
          _ = ENNReal.ofReal R * (ENNReal.ofReal (t ^ n)⁻¹ *
                ∫⁻ z in (fun z => x + t⁻¹ • (z - x)) ⁻¹' S, ‖fderiv ℝ ψ z‖ₑ ∂μ) := by
              rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm,
                setLIntegral_comp_homothety (μ := μ) hS x ht.1 fun z => ‖fderiv ℝ ψ z‖ₑ]
          _ ≤ _ := by
              have hD := ((hψ.continuousOn_fderiv_of_isOpen hU le_rfl).mono hSU).aestronglyMeasurable
                (μ := μ) hS
              rw [show L = eLpNorm (fderiv ℝ ψ) p (μ.restrict S) from rfl,
                ← eLpNormWithoutMeasurability_eq hD]
              exact mul_le_mul_right
                (homothety_lintegral_fderiv_le (μ := μ) (ψ := ψ) hS hstar hp1 hq ht.1 ht.2) _
    _ = ENNReal.ofReal R * μ S ^ (1 - 1 / p.toReal) * ENNReal.ofReal (1 - n / p.toReal)⁻¹ *
          L := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_mul_const _ (Measurable.ennreal_ofReal (by fun_prop)),
          lintegral_Ioc_rpow_neg ha]
        ring

/-! ### Consequences on convex sets and balls -/

/-- Cancellation of `μ(S)^{1 - 1/p}` in `μ(S) X ≤ μ(S)^{1 - 1/p} Y`. -/
theorem rpow_mul_le_of_mul_le {m X Y : ℝ≥0∞} (hm0 : m ≠ 0) (hmt : m ≠ ⊤) {P : ℝ}
    (h : m * X ≤ m ^ (1 - 1 / P) * Y) : m ^ (1 / P) * X ≤ Y := by
  have hm' : m ^ (1 - 1 / P) * (m ^ (1 / P) * X) ≤ m ^ (1 - 1 / P) * Y := by
    rwa [← mul_assoc, ← ENNReal.rpow_add _ _ hm0 hmt, sub_add_cancel, ENNReal.rpow_one]
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.rpow_pos (pos_iff_ne_zero.2 hm0) hmt).ne'
    (ENNReal.rpow_ne_top_of_nonneg' (pos_iff_ne_zero.2 hm0) hmt)).1 hm'

/-- **Two-point oscillation estimate**: let `ψ` be `C¹` on an open set `U`, `S ⊆ U` measurable and
convex with `0 < μ(S) < ∞`, `x, y ∈ S`, and `‖z - x‖, ‖z - y‖ ≤ R` on `S`. For `1 ≤ p`, `n < p`,
`μ(S)^{1/p} ‖ψ x - ψ y‖ ≤ 2 R (1 - n/p)⁻¹ ‖Dψ‖_{Lᵖ(S)}`. -/
theorem enorm_sub_le_of_convex {ψ : E → F} {U : Set E} (hU : IsOpen U) (hψ : ContDiffOn ℝ 1 ψ U)
    {S : Set E} (hS : MeasurableSet S) (hconv : Convex ℝ S) (hSU : S ⊆ U) (hS0 : μ S ≠ 0)
    (hSt : μ S ≠ ⊤) {x y : E} (hx : x ∈ S) (hy : y ∈ S) {R : ℝ} (hRx : ∀ z ∈ S, ‖z - x‖ ≤ R)
    (hRy : ∀ z ∈ S, ‖z - y‖ ≤ R) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hnp : (finrank ℝ E : ℝ≥0∞) < p) :
    μ S ^ (1 / p.toReal) * ‖ψ x - ψ y‖ₑ ≤ 2 * ENNReal.ofReal R *
      ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ * eLpNorm (fderiv ℝ ψ) p (μ.restrict S) := by
  have hcont : AEStronglyMeasurable ψ (μ.restrict S) :=
    (hψ.continuousOn.mono hSU).aestronglyMeasurable hS
  refine rpow_mul_le_of_mul_le hS0 hSt ?_
  calc μ S * ‖ψ x - ψ y‖ₑ = ∫⁻ _ in S, ‖ψ x - ψ y‖ₑ ∂μ := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ z in S, (‖ψ z - ψ x‖ₑ + ‖ψ z - ψ y‖ₑ) ∂μ := lintegral_mono fun z => by
        calc ‖ψ x - ψ y‖ₑ = ‖(ψ z - ψ y) - (ψ z - ψ x)‖ₑ := by congr 1; abel
          _ ≤ ‖ψ z - ψ y‖ₑ + ‖ψ z - ψ x‖ₑ := enorm_sub_le
          _ = _ := add_comm _ _
    _ = ∫⁻ z in S, ‖ψ z - ψ x‖ₑ ∂μ + ∫⁻ z in S, ‖ψ z - ψ y‖ₑ ∂μ :=
        lintegral_add_left' (hcont.sub aestronglyMeasurable_const).enorm _
    _ ≤ _ := add_le_add
        (setLIntegral_enorm_sub_le_of_starShaped hU hψ hS hSU
          (fun z hz t ht => hconv.add_smul_sub_mem hx hz ht) hRx hp1 hnp)
        (setLIntegral_enorm_sub_le_of_starShaped hU hψ hS hSU
          (fun z hz t ht => hconv.add_smul_sub_mem hy hz ht) hRy hp1 hnp)
    _ = _ := by ring

/-- **Sup bound**: let `ψ` be `C¹` on an open set `U`, `S ⊆ U` measurable and star-shaped with
respect to `x`, `0 < μ(S) < ∞`, and `‖z - x‖ ≤ R` on `S`. For `1 ≤ p`, `n < p`,
`μ(S)^{1/p} ‖ψ x‖ ≤ ‖ψ‖_{Lᵖ(S)} + R (1 - n/p)⁻¹ ‖Dψ‖_{Lᵖ(S)}`. -/
theorem enorm_le_of_starShaped {ψ : E → F} {U : Set E} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ 1 ψ U) {S : Set E} (hS : MeasurableSet S) (hSU : S ⊆ U) (hS0 : μ S ≠ 0)
    (hSt : μ S ≠ ⊤) {x : E} (hstar : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ S)
    {R : ℝ} (hR : ∀ z ∈ S, ‖z - x‖ ≤ R) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hnp : (finrank ℝ E : ℝ≥0∞) < p) :
    μ S ^ (1 / p.toReal) * ‖ψ x‖ₑ ≤ eLpNorm ψ p (μ.restrict S) + ENNReal.ofReal R *
      ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ * eLpNorm (fderiv ℝ ψ) p (μ.restrict S) := by
  have hcont : AEStronglyMeasurable ψ (μ.restrict S) :=
    (hψ.continuousOn.mono hSU).aestronglyMeasurable hS
  refine rpow_mul_le_of_mul_le hS0 hSt ?_
  calc μ S * ‖ψ x‖ₑ = ∫⁻ _ in S, ‖ψ x‖ₑ ∂μ := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ z in S, (‖ψ z - ψ x‖ₑ + ‖ψ z‖ₑ) ∂μ := lintegral_mono fun z => by
        calc ‖ψ x‖ₑ = ‖ψ z - (ψ z - ψ x)‖ₑ := by congr 1; abel
          _ ≤ ‖ψ z‖ₑ + ‖ψ z - ψ x‖ₑ := enorm_sub_le
          _ = _ := add_comm _ _
    _ = ∫⁻ z in S, ‖ψ z - ψ x‖ₑ ∂μ + ∫⁻ z in S, ‖ψ z‖ₑ ∂μ :=
        lintegral_add_left' (hcont.sub aestronglyMeasurable_const).enorm _
    _ ≤ _ := add_le_add
        (setLIntegral_enorm_sub_le_of_starShaped hU hψ hS hSU hstar hR hp1 hnp)
        (setLIntegral_enorm_le_eLpNorm_mul hcont hp1)
    _ = _ := by ring

/-- **Sup bound on balls**: for `ψ ∈ C¹(U; F)`, `B(x, r) ⊆ U`, `1 ≤ p` and `n < p`,
`μ(B(x, r))^{1/p} ‖ψ x‖ ≤ ‖ψ‖_{Lᵖ(B(x, r))} + r (1 - n/p)⁻¹ ‖Dψ‖_{Lᵖ(B(x, r))}`. -/
theorem enorm_le_of_ball {ψ : E → F} {U : Set E} (hU : IsOpen U) (hψ : ContDiffOn ℝ 1 ψ U)
    {x : E} {r : ℝ} (hr : 0 < r) (hB : ball x r ⊆ U) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hnp : (finrank ℝ E : ℝ≥0∞) < p) :
    μ (ball x r) ^ (1 / p.toReal) * ‖ψ x‖ₑ ≤ eLpNorm ψ p (μ.restrict (ball x r)) +
      ENNReal.ofReal r * ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ *
        eLpNorm (fderiv ℝ ψ) p (μ.restrict (ball x r)) :=
  enorm_le_of_starShaped hU hψ measurableSet_ball hB (measure_ball_pos μ x hr).ne'
    measure_ball_lt_top.ne (fun _ hy _ ht => (convex_ball x r).add_smul_sub_mem (mem_ball_self hr)
      hy ht) (fun _ hz => (mem_ball_iff_norm.1 hz).le) hp1 hnp

/-- **Hölder estimate on balls**: for `ψ ∈ C¹(U; F)`, `x, y ∈ E` with `B = B(m, ‖x - y‖) ⊆ U`,
`m` the midpoint of `x` and `y`, `1 ≤ p` and `n < p`,
`‖ψ x - ψ y‖ ≤ 3 μ(B(0, 1))^{-1/p} (1 - n/p)⁻¹ ‖x - y‖^{1 - n/p} ‖Dψ‖_{Lᵖ(B)}`. -/
theorem enorm_sub_le_of_ball [Nontrivial E] {ψ : E → F} {U : Set E} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ 1 ψ U) {x y : E} (hB : ball (midpoint ℝ x y) ‖x - y‖ ⊆ U)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hnp : (finrank ℝ E : ℝ≥0∞) < p) :
    ‖ψ x - ψ y‖ₑ ≤ 3 * μ (ball 0 1) ^ (-(1 / p.toReal)) *
      ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ *
        ENNReal.ofReal (‖x - y‖ ^ (1 - finrank ℝ E / p.toReal)) *
          eLpNorm (fderiv ℝ ψ) p (μ.restrict (ball (midpoint ℝ x y) ‖x - y‖)) := by
  obtain ⟨hq, ha⟩ := exponent_bounds_of_lt hp1 hnp
  rcases eq_or_ne x y with rfl | hxy
  · simp
  set δ := ‖x - y‖
  set m := midpoint ℝ x y
  set n := finrank ℝ E
  set c := ENNReal.ofReal (1 - n / p.toReal)⁻¹
  set L := eLpNorm (fderiv ℝ ψ) p (μ.restrict (ball m δ))
  have hδ : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hxm : dist x m = δ / 2 := by
    rw [dist_left_midpoint, Real.norm_two, dist_eq_norm]; ring
  have hym : dist y m = δ / 2 := by
    rw [dist_right_midpoint, Real.norm_two, dist_eq_norm]; ring
  have hR : ∀ w : E, dist w m = δ / 2 → ∀ z ∈ ball m δ, ‖z - w‖ ≤ 3 / 2 * δ := by
    intro w hw z hz
    rw [← dist_eq_norm]
    have := dist_triangle z m w
    rw [dist_comm m w, hw] at this
    linarith [mem_ball.1 hz]
  have hmain := enorm_sub_le_of_convex (μ := μ) hU hψ measurableSet_ball (convex_ball m δ) hB
    (measure_ball_pos μ m hδ).ne' measure_ball_lt_top.ne (mem_ball.2 (by linarith))
    (mem_ball.2 (by linarith)) (hR x hxm) (hR y hym) hp1 hnp
  have hB1 : 0 < μ (ball (0 : E) 1) := measure_ball_pos μ 0 one_pos
  have hB1t : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [Measure.addHaar_ball μ m hδ.le, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul hδ.le] at hmain
  set K := ENNReal.ofReal (δ ^ ((n : ℝ) * (1 / p.toReal))) * μ (ball (0 : E) 1) ^ (1 / p.toReal)
  have hK0 : K ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
    (ENNReal.rpow_pos hB1 hB1t).ne'
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg' hB1 hB1t)
  calc ‖ψ x - ψ y‖ₑ = K⁻¹ * (K * ‖ψ x - ψ y‖ₑ) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hK0 hKt, one_mul]
    _ ≤ K⁻¹ * (2 * ENNReal.ofReal (3 / 2 * δ) * c * L) := by gcongr
    _ = _ := by
        rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne')
          (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.rpow_neg,
          ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_inv_of_pos (by positivity)]
        have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (3 / 2) = 3 := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
        have h3 : ENNReal.ofReal (δ ^ ((n : ℝ) * (1 / p.toReal)))⁻¹ * ENNReal.ofReal δ =
            ENNReal.ofReal (δ ^ (1 - n / p.toReal)) := by
          rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_sub hδ, Real.rpow_one, mul_one_div]
          ring_nf
        calc _ = (2 * ENNReal.ofReal (3 / 2)) * μ (ball 0 1) ^ (-(1 / p.toReal)) * c *
              (ENNReal.ofReal (δ ^ ((n : ℝ) * (1 / p.toReal)))⁻¹ * ENNReal.ofReal δ) * L := by ring
          _ = _ := by rw [h2, h3]

/-! ### The Riesz-potential form -/

/-- `∫_{a}^{∞} t^{-(n+1)} dt = a^{-n} / n` for `a > 0`, `n ≥ 1`, as a lower integral over
`t ≥ a`. -/
theorem lintegral_Ici_rpow_neg_succ {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Ici a, ENNReal.ofReal (t ^ (-((n : ℝ) + 1))) = ENNReal.ofReal (a ^ (-(n : ℝ)) / n) := by
  have hlt : -((n : ℝ) + 1) < -1 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_rpow_of_lt hlt ha)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht =>
        Real.rpow_nonneg (ha.trans ht).le _)), integral_Ioi_rpow_of_lt hlt ha]
  congr 1
  rw [show -((n : ℝ) + 1) + 1 = -(n : ℝ) by ring, neg_div, div_neg, neg_neg]

/-- **Oscillation estimate, Riesz-potential form**: let `ψ` be `C¹` on an open set `U`, `S ⊆ U`
measurable and star-shaped with respect to `x`, `‖y - x‖ ≤ R` on `S`, and `n = dim E ≥ 1`. Then
`∫_S ‖ψ y - ψ x‖ dμ(y) ≤ (Rⁿ / n) ∫_S ‖Dψ z‖ / ‖z - x‖^{n-1} dμ(z)`. For `S = B(x, r)` this is
Evans' local estimate (§5.6.2, Lemma 3). -/
theorem setLIntegral_enorm_sub_le_riesz_of_starShaped [Nontrivial E] {ψ : E → F} {U : Set E}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ 1 ψ U) {S : Set E} (hS : MeasurableSet S) (hSU : S ⊆ U)
    {x : E} (hstar : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ S) {R : ℝ}
    (hR : ∀ y ∈ S, ‖y - x‖ ≤ R) :
    ∫⁻ y in S, ‖ψ y - ψ x‖ₑ ∂μ ≤ ENNReal.ofReal (R ^ finrank ℝ E / finrank ℝ E) *
      ∫⁻ z in S, ‖fderiv ℝ ψ z‖ₑ / ‖z - x‖ₑ ^ (finrank ℝ E - 1) ∂μ := by
  set n := finrank ℝ E
  have hn : 0 < n := finrank_pos
  set g : E → ℝ≥0∞ := fun z => ‖fderiv ℝ ψ z‖ₑ * ‖z - x‖ₑ
  set w : ℝ → E → ℝ≥0∞ := fun t z =>
    if ‖z - x‖ ≤ t * R then ENNReal.ofReal (t ^ (-((n : ℝ) + 1))) else 0
  have hg : Measurable g := (measurable_fderiv ℝ ψ).enorm.mul (by fun_prop)
  have hw : Measurable (Function.uncurry w) := by
    refine Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
      (Measurable.ennreal_ofReal (by fun_prop)) measurable_const
  refine (setLIntegral_enorm_sub_le_lintegral_segment hU hψ hS hSU hstar).trans ?_
  calc ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in S, ‖fderiv ℝ ψ (x + t • (y - x))‖ₑ * ‖y - x‖ₑ ∂μ
      ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ z in S, w t z * g z ∂μ := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        have ht0 := ht.1
        have hG : ∀ y, ‖fderiv ℝ ψ (x + t • (y - x))‖ₑ * ‖y - x‖ₑ =
            (fun z => ENNReal.ofReal t⁻¹ * g z) (x + t • (y - x)) := by
          intro y
          simp only [g, add_sub_cancel_left, enorm_smul, Real.enorm_eq_ofReal ht0.le]
          have h1 : ENNReal.ofReal t⁻¹ * ENNReal.ofReal t = 1 := by
            rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ ht0.ne', ENNReal.ofReal_one]
          calc _ = (ENNReal.ofReal t⁻¹ * ENNReal.ofReal t) *
                (‖fderiv ℝ ψ (x + t • (y - x))‖ₑ * ‖y - x‖ₑ) := by rw [h1, one_mul]
            _ = _ := by ring
        have hcv := setLIntegral_comp_homothety (μ := μ) hS x ht0
          (fun z => ENNReal.ofReal t⁻¹ * g z)
        simp_rw [hG]
        rw [hcv, ← lintegral_indicator
          (hS.preimage (by fun_prop)), ← lintegral_indicator hS, ← lintegral_const_mul' _ _
          ENNReal.ofReal_ne_top]
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ (fun z => x + t⁻¹ • (z - x)) ⁻¹' S
        · have hzS : z ∈ S := preimage_homothety_subset hstar ht0 ht.2 hz
          have hzR : ‖z - x‖ ≤ t * R := by
            have := hR _ hz
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
              at this
            rwa [inv_mul_le_iff₀ ht0] at this
          rw [indicator_of_mem hz, indicator_of_mem hzS]
          simp only [w, if_pos hzR]
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          refine le_of_eq (congrArg₂ _ (congrArg _ ?_) rfl)
          rw [← Real.rpow_natCast, ← Real.rpow_neg_one, ← Real.rpow_mul ht0.le,
            ← Real.rpow_neg_one t, ← Real.rpow_add ht0]
          congr 1
          ring
        · rw [indicator_of_notMem hz, mul_zero]
          exact bot_le
    _ = ∫⁻ z in S, (∫⁻ t in Ioc (0 : ℝ) 1, w t z) * g z ∂μ := by
        rw [lintegral_lintegral_swap ((hw.mul (hg.comp measurable_snd)).aemeasurable)]
        refine lintegral_congr fun z => ?_
        rw [lintegral_mul_const _ hw.of_uncurry_right]
    _ ≤ ∫⁻ z in S, ENNReal.ofReal (R ^ n / n) * (‖fderiv ℝ ψ z‖ₑ / ‖z - x‖ₑ ^ (n - 1)) ∂μ := by
        refine lintegral_mono fun z => ?_
        rcases eq_or_ne z x with rfl | hzx
        · simp [g]
        have hd : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hzx)
        by_cases hR0 : R ≤ 0
        · have : ∀ t ∈ Ioc (0 : ℝ) 1, w t z = 0 := fun t ht => if_neg (by
            have : t * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1.le hR0
            linarith)
          rw [setLIntegral_congr_fun measurableSet_Ioc this, lintegral_zero, zero_mul]
          exact bot_le
        push Not at hR0
        set a := ‖z - x‖ / R
        have ha : 0 < a := div_pos hd hR0
        have hint : ∫⁻ t in Ioc (0 : ℝ) 1, w t z ≤ ENNReal.ofReal (a ^ (-(n : ℝ)) / n) := by
          rw [← lintegral_Ici_rpow_neg_succ hn ha, ← lintegral_indicator measurableSet_Ici,
            ← lintegral_indicator measurableSet_Ioc]
          refine lintegral_mono fun t => ?_
          by_cases ht : t ∈ Ioc (0 : ℝ) 1
          · rw [indicator_of_mem ht]
            simp only [w]
            split_ifs with h
            · rw [indicator_of_mem (show t ∈ Ici a from (div_le_iff₀ hR0).2 h)]
            · exact bot_le
          · rw [indicator_of_notMem ht]; exact bot_le
        calc (∫⁻ t in Ioc (0 : ℝ) 1, w t z) * g z
            ≤ ENNReal.ofReal (a ^ (-(n : ℝ)) / n) * g z := by gcongr
          _ = _ := by
            simp only [g, ← ofReal_norm (z - x)]
            rw [← ENNReal.rpow_natCast, ENNReal.ofReal_rpow_of_pos hd,
              ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (by positivity)]
            calc _ = ENNReal.ofReal (a ^ (-(n : ℝ)) / n * ‖z - x‖) * ‖fderiv ℝ ψ z‖ₑ := by
                  rw [ENNReal.ofReal_mul (by positivity)]; ring
              _ = ENNReal.ofReal (R ^ n / n * (‖z - x‖ ^ ((n - 1 : ℕ) : ℝ))⁻¹) *
                    ‖fderiv ℝ ψ z‖ₑ := by
                  congr 2
                  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
                  rw [Real.div_rpow hd.le hR0.le, Real.rpow_neg hd.le, Real.rpow_neg hR0.le,
                    Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, hk,
                    Nat.succ_sub_one, pow_succ]
                  field_simp
              _ = _ := by
                  rw [ENNReal.ofReal_mul (by positivity)]; ring
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end PDEResLib
