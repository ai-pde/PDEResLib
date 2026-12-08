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
  let z (t : ℝ) := x + t • u
  let g : ℝ → F := f ∘ z
  have hz (t : ℝ) : HasDerivAt z u t := by
    simpa [z] using ((hasDerivAt_id t).smul_const u).const_add x
  have hgd : ContDiff ℝ 2 g := hf.comp (by unfold z; fun_prop)
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hderiv (t : ℝ) : deriv g t = fderiv ℝ f (z t) u :=
    (((hf.differentiable (by norm_num)) (z t)).hasFDerivAt.comp_hasDerivAt t (hz t)).deriv
  have hderiv₂ (t : ℝ) : iteratedDeriv 2 g t = fderiv ℝ (fderiv ℝ f) (z t) u u := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
    rw [funext hderiv]
    exact (((hf'.differentiable (by norm_num) (z t)).hasFDerivAt.comp_hasDerivAt t (hz t)
      ).clm_apply (hasDerivAt_const t u)).deriv.trans (by simp)
  have hS : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have htaylor := taylor_integral_remainder (f := g) (n := 1) (x₀ := 0) (x := 1)
    (hgd.contDiffOn)
  rw [uIcc_of_le zero_le_one] at htaylor
  have hpoly : taylorWithinEval g 1 (Icc (0 : ℝ) 1) 0 1 =
      f x + fderiv ℝ f x u := by
    have h := iteratedDerivWithin_eq_iteratedDeriv (n := 1)
      hS ((hgd.of_le (by norm_num)).contDiffAt (x := 0))
      (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    rw [iteratedDeriv_one, hderiv] at h
    rw [show (1 : ℕ) = 0 + 1 by norm_num, taylorWithinEval_succ, taylor_within_zero_eval]
    norm_num [h, g, z]
  rw [hpoly, ← sub_sub] at htaylor
  calc
    _ = ∫ t in (0 : ℝ)..1, ((1 - t) ^ (1 : ℕ) / ↑(Nat.factorial 1)) •
        iteratedDerivWithin 2 g (Icc (0 : ℝ) 1) t := by simpa [g, z] using htaylor
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      dsimp only
      rw [iteratedDerivWithin_eq_iteratedDeriv hS hgd.contDiffAt ht, hderiv₂]
      simp [z]


/-- The absolute first-order Taylor remainder is bounded by the squared
displacement times the mean operator norm of the Hessian on the segment. -/
theorem enorm_sub_sub_fderiv_le_lintegral_fderiv_fderiv {f : E → F} (hf : ContDiff ℝ 2 f)
    (x u : E) :
    ‖f (x + u) - f x - fderiv ℝ f x u‖ₑ ≤ ENNReal.ofReal (‖u‖ ^ 2) *
      ∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ f) (x + t • u)‖ₑ := by
  have hC : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hseg : Continuous (fun t : ℝ => x + t • u) := by fun_prop
  have hm : Measurable (fun t : ℝ => ‖fderiv ℝ (fderiv ℝ f) (x + t • u)‖ₑ) := by
    simp only [← ofReal_norm]
    exact (hC.comp hseg).norm.measurable.ennreal_ofReal
  rw [sub_sub_fderiv_eq_integral_fderiv_fderiv hf x u,
    intervalIntegral.integral_of_le zero_le_one, ← lintegral_const_mul _ hm]
  refine (enorm_integral_le_lintegral_enorm _).trans
    ((setLIntegral_mono' measurableSet_Ioc fun t ht => ?_).trans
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
