import Mathlib.Analysis.Calculus.Taylor

/-!
# Second-order Taylor formula along a segment
-/

open Set MeasureTheory
open scoped ContDiff ENNReal Interval

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The first-order Taylor remainder along a segment is the integral of the
second derivative with the factor `1 - t`. -/
theorem sub_sub_fderiv_eq_integral_fderiv_fderiv {f : E → F} (hf : ContDiff ℝ 2 f)
    (x u : E) :
    f (x + u) - f x - fderiv ℝ f x u =
      ∫ t in (0 : ℝ)..1, (1 - t) • fderiv ℝ (fderiv ℝ f) (x + t • u) u u := by
  have hz (t : ℝ) : HasDerivAt (fun t : ℝ ↦ x + t • u) u t := by
    simpa using ((hasDerivAt_id t).smul_const u).const_add x
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h1 (t : ℝ) : HasDerivAt (fun t : ℝ ↦ f (x + t • u)) (fderiv ℝ f (x + t • u) u) t :=
    (hf.differentiable two_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hz t)
  have h2 (t : ℝ) : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (x + t • u) u)
      (fderiv ℝ (fderiv ℝ f) (x + t • u) u u) t := by
    simpa using ((hf'.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      (hz t)).clm_apply (hasDerivAt_const t u)
  -- `(1 - t) D²f(x + tu)(u, u)` is the derivative of `(1 - t) Df(x + tu) u + f(x + tu)`
  have h3 (t : ℝ) : HasDerivAt (fun t : ℝ ↦ (1 - t) • fderiv ℝ f (x + t • u) u + f (x + t • u))
      ((1 - t) • fderiv ℝ (fderiv ℝ f) (x + t • u) u u) t := by
    simpa [Pi.add_def, Pi.smul_def'] using (((hasDerivAt_id t).const_sub 1).smul (h2 t)).add (h1 t)
  have hc : Continuous fun t : ℝ ↦ (1 - t) • fderiv ℝ (fderiv ℝ f) (x + t • u) u u := by
    have := hf'.continuous_fderiv one_ne_zero
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ h3 t) (hc.intervalIntegrable _ _)]
  simp only [sub_self, zero_smul, one_smul, sub_zero, add_zero, zero_add]
  abel


/-- The absolute first-order Taylor remainder is bounded by the squared
displacement times the mean operator norm of the Hessian on the segment. -/
theorem enorm_sub_sub_fderiv_le_lintegral_fderiv_fderiv {f : E → F} (hf : ContDiff ℝ 2 f)
    (x u : E) :
    ‖f (x + u) - f x - fderiv ℝ f x u‖ₑ ≤ ENNReal.ofReal (‖u‖ ^ 2) *
      ∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ f) (x + t • u)‖ₑ := by
  have hC : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hseg : Continuous (fun t : ℝ ↦ x + t • u) := by fun_prop
  have hm : Measurable (fun t : ℝ ↦ ‖fderiv ℝ (fderiv ℝ f) (x + t • u)‖ₑ) := by
    simp only [← ofReal_norm]
    exact (hC.comp hseg).norm.measurable.ennreal_ofReal
  rw [sub_sub_fderiv_eq_integral_fderiv_fderiv hf x u,
    intervalIntegral.integral_of_le zero_le_one, ← lintegral_const_mul _ hm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    ((setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_).trans
      (lintegral_mono_set Ioc_subset_Icc_self))
  let D := fderiv ℝ (fderiv ℝ f) (x + t • u)
  rw [← ofReal_norm, ← ofReal_norm D, ← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  calc
    _ ≤ 1 * ‖D u u‖ :=
      mul_le_mul_of_nonneg_right (sub_le_self _ ht.1.le) (norm_nonneg _)
    _ ≤ ‖u‖ ^ 2 * ‖D‖ := by
      rw [one_mul]
      calc
        _ ≤ ‖D u‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖D‖ * ‖u‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = _ := by ring
