import PDEResearchLib.Toolkit.Calculus.Cutoffs.SmoothStepDerivatives
import PDEResearchLib.Toolkit.MeasureTheory.Lp.WeightedLpIntersection

/-! # Smooth disjoint sign parts for (7.15) -/

open MeasureTheory Set Filter PDEResLib
open scoped ContDiff NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The primitive of the shifted smooth transition function, normalized to vanish at one. -/
private def signTransitionPrimitive (t : ℝ) : ℝ :=
  ∫ r in (1 : ℝ)..t, Real.smoothTransition (r - 1)

/-- The derivative of `signTransitionPrimitive` at `t` is `Real.smoothTransition (t - 1)`. -/
private theorem hasDerivAt_signTransitionPrimitive (t : ℝ) :
    HasDerivAt signTransitionPrimitive (Real.smoothTransition (t - 1)) t :=
  (Real.smoothTransition.continuous.comp
    (continuous_id.sub continuous_const)).integral_hasStrictDerivAt 1 t |>.hasDerivAt

/-- `signTransitionPrimitive` is smooth. -/
private theorem contDiff_signTransitionPrimitive : ContDiff ℝ ∞ signTransitionPrimitive := by
  refine contDiff_infty.mpr fun n => ?_
  cases n with
  | zero =>
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_signTransitionPrimitive t).continuousAt)
  | succ n =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun t => (hasDerivAt_signTransitionPrimitive t).differentiableAt,
        fun h => by simp at h, ?_⟩
      rw [show deriv signTransitionPrimitive = fun t => Real.smoothTransition (t - 1)
        from funext fun t => (hasDerivAt_signTransitionPrimitive t).deriv]
      exact Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

/-- If `t ≤ 1`, then `signTransitionPrimitive t` vanishes. -/
private theorem signTransitionPrimitive_eq_zero {t : ℝ} (ht : t ≤ 1) :
    signTransitionPrimitive t = 0 := by
  unfold signTransitionPrimitive
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_,
    intervalIntegral.integral_zero]
  intro r hr
  rw [uIcc_of_ge ht] at hr
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hr.2)

/-- `signTransitionPrimitive t` is nonnegative. -/
private theorem signTransitionPrimitive_nonneg (t : ℝ) : 0 ≤ signTransitionPrimitive t := by
  rcases le_total t 1 with ht | ht
  · rw [signTransitionPrimitive_eq_zero ht]
  · exact intervalIntegral.integral_nonneg ht fun r _ => Real.smoothTransition.nonneg _

/-- `signTransitionPrimitive t` is bounded above by `max t 0`. -/
private theorem signTransitionPrimitive_le (t : ℝ) : signTransitionPrimitive t ≤ max t 0 := by
  rcases le_total t 1 with ht | ht
  · rw [signTransitionPrimitive_eq_zero ht]
    exact le_max_right _ _
  · have hc : Continuous (fun r : ℝ => Real.smoothTransition (r - 1)) :=
      Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)
    calc
      signTransitionPrimitive t ≤ ∫ _ in (1 : ℝ)..t, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ht (hc.intervalIntegrable _ _)
          intervalIntegrable_const fun _ _ => Real.smoothTransition.le_one _
      _ ≤ max t 0 := by
        simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
        linarith [le_max_left t (0 : ℝ)]

/-- `t - 2` is bounded above by `signTransitionPrimitive t`. -/
private theorem le_signTransitionPrimitive (t : ℝ) : t - 2 ≤ signTransitionPrimitive t := by
  rcases le_total t 2 with ht | ht
  · linarith [signTransitionPrimitive_nonneg t]
  · have hc : Continuous (fun r : ℝ => Real.smoothTransition (r - 1)) :=
      Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 1 2) (hc.intervalIntegrable 2 t)
    have h₁ : ∫ r in (2 : ℝ)..t, Real.smoothTransition (r - 1) = t - 2 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)), intervalIntegral.integral_const,
        smul_eq_mul, mul_one]
      intro r hr
      rw [uIcc_of_le ht] at hr
      exact Real.smoothTransition.one_of_one_le (by linarith [hr.1])
    rw [h₁] at h
    have h₂ := signTransitionPrimitive_nonneg 2
    unfold signTransitionPrimitive at h₂ ⊢
    linarith

/-- The smooth positive-part approximation vanishes below its positive threshold. -/
def smoothPosPart (ε t : ℝ) : ℝ :=
  ε * signTransitionPrimitive (t / ε)

/-- If `0 < ε` and `t ≤ ε`, then `smoothPosPart ε t` vanishes. -/
theorem smoothPosPart_eq_zero {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ ε) :
    smoothPosPart ε t = 0 := by
  rw [smoothPosPart, signTransitionPrimitive_eq_zero ((div_le_one hε).mpr ht), mul_zero]

/-- `smoothPosPart ε` is smooth. -/
theorem contDiff_smoothPosPart (ε : ℝ) : ContDiff ℝ ∞ (smoothPosPart ε) :=
  contDiff_const.mul (contDiff_signTransitionPrimitive.comp (contDiff_id.div_const _))

/-- If `0 < ε`, then `smoothPosPart ε` is Lipschitz with constant `1`. -/
theorem lipschitzWith_smoothPosPart {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith 1 (smoothPosPart ε) := by
  have hderiv (t : ℝ) : HasDerivAt (smoothPosPart ε) (Real.smoothTransition (t / ε - 1)) t := by
    have h := ((hasDerivAt_signTransitionPrimitive (t / ε)).comp t
      ((hasDerivAt_id t).div_const ε)).const_mul ε
    convert h using 1 <;> first | rfl | field_simp [hε.ne']
  refine lipschitzWith_of_nnnorm_deriv_le (fun t => (hderiv t).differentiableAt) fun t => ?_
  rw [(hderiv t).deriv]
  have h := (Real.smoothTransition.le_one (t / ε - 1))
  rw [← Real.norm_of_nonneg (Real.smoothTransition.nonneg _)] at h
  exact_mod_cast h

/-- If `0 < ε`, then `smoothPosPart ε t` is nonnegative. -/
theorem smoothPosPart_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 ≤ smoothPosPart ε t :=
  mul_nonneg hε.le (signTransitionPrimitive_nonneg _)

/-- If `0 < ε`, then the absolute value of `smoothPosPart ε t - max t 0` is bounded above by `2 *
ε`. -/
theorem smoothPosPart_error_le {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |smoothPosPart ε t - max t 0| ≤ 2 * ε := by
  have hlo := mul_le_mul_of_nonneg_left (le_signTransitionPrimitive (t / ε)) hε.le
  have hhi := mul_le_mul_of_nonneg_left (signTransitionPrimitive_le (t / ε)) hε.le
  rw [mul_max_of_nonneg _ _ hε.le, mul_zero,
    show ε * (t / ε) = t by field_simp] at hhi
  change smoothPosPart ε t ≤ _ at hhi
  have hl : max t 0 - 2 * ε ≤ smoothPosPart ε t := by
    rcases le_total 0 t with ht | ht
    · rw [max_eq_left ht]
      change _ ≤ ε * signTransitionPrimitive (t / ε)
      rwa [mul_sub, show ε * (t / ε) = t by field_simp, mul_comm ε 2] at hlo
    · rw [max_eq_right ht]
      linarith [smoothPosPart_nonneg hε t]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

section Schwartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- If `0 < ε`, then the map `fun x => smoothPosPart ε (f x)` has compact support. -/
private theorem hasCompactSupport_smoothPosPart {ε : ℝ} (hε : 0 < ε) (f : 𝓢(E, ℝ)) :
    HasCompactSupport (fun x => smoothPosPart ε (f x)) := by
  let C := SchwartzMap.seminorm ℝ 1 0 f
  have hC : 0 ≤ C := apply_nonneg _ _
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E) (C / ε))
  intro x hx
  by_contra hn
  have hnx : C < ‖x‖ * ε := by
    apply (div_lt_iff₀ hε).mp
    apply lt_of_not_ge
    simpa only [Metric.mem_closedBall, dist_zero_right] using hn
  have hdecay : ‖x‖ * |f x| ≤ C := by
    simpa only [pow_one, Real.norm_eq_abs] using
      SchwartzMap.norm_pow_mul_le_seminorm ℝ f 1 x
  have hxpos : 0 < ‖x‖ := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h hε.le))
      (hC.trans_lt hnx)
  have hfx : f x ≤ ε := by
    by_contra! h
    exact (not_lt_of_ge hdecay)
      (hnx.trans (mul_lt_mul_of_pos_left (h.trans_le (le_abs_self _)) hxpos))
  exact hx (smoothPosPart_eq_zero hε hfx)

/-- A smooth thresholded positive part of a Schwartz coefficient is
compactly supported. -/
def smoothPositiveSchwartz {ε : ℝ} (hε : 0 < ε) (f : 𝓢(E, ℝ)) : 𝓢(E, ℝ) :=
  (hasCompactSupport_smoothPosPart hε f).toSchwartzMap
    ((contDiff_smoothPosPart ε).comp (f.smooth ⊤))

/-- If `0 < ε`, then `smoothPositiveSchwartz hε f x` equals `smoothPosPart ε (f x)`. -/
@[simp]
theorem smoothPositiveSchwartz_apply {ε : ℝ} (hε : 0 < ε) (f : 𝓢(E, ℝ)) (x : E) :
    smoothPositiveSchwartz hε f x = smoothPosPart ε (f x) := rfl

/-- The smooth negative part is signed and has disjoint support from
the corresponding positive part. -/
theorem smoothSchwartzSignParts {ε : ℝ} (hε : 0 < ε) (f : 𝓢(E, ℝ)) (x : E) :
    let p := smoothPositiveSchwartz hε f
    let q := -smoothPositiveSchwartz hε (-f)
    0 ≤ p x ∧ q x ≤ 0 ∧ p x * q x = 0 := by
  intro p q
  change 0 ≤ smoothPosPart ε (f x) ∧ -smoothPosPart ε (-f x) ≤ 0 ∧
    smoothPosPart ε (f x) * -smoothPosPart ε (-f x) = 0
  refine ⟨smoothPosPart_nonneg hε _, neg_nonpos.mpr (smoothPosPart_nonneg hε _), ?_⟩
  rcases le_total (f x) 0 with h | h
  · rw [smoothPosPart_eq_zero hε (h.trans hε.le), zero_mul]
  · rw [smoothPosPart_eq_zero hε ((neg_nonpos.mpr h).trans hε.le), neg_zero, mul_zero]

end Schwartz

end KineticTheory.Boltzmann.AMSY
