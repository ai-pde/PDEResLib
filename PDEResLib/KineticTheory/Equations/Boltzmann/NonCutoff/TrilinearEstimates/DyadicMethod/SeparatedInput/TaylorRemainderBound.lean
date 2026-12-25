import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedInput.InputDifferenceBounds
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.WeakForm.SeparatedWeakForm

/-!
# Small-displacement estimate after Taylor cancellation

The first-order term of the input difference cancels at fixed partner
velocity. The estimate is therefore controlled by the (L²) norm of
the second derivative.
-/

open MeasureTheory Metric Set AffineMap
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The near contribution to the separated input difference for a
kinetic profile with bounded weighted supremum, at fixed partner velocity. -/
theorem HasAngularTailBound.enorm_integral_small_inputDifference_le
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hforward : IsForwardSupported K) (hd : 2 ≤ d)
    (hs : s < 1) (vs : Vel d) {r : ℝ} (hr : 0 < r)
    {Φ : ℝ → ℝ} (hΦm : Measurable Φ)
    {M : ℝ} (hM : 0 ≤ M) (hΦ : ∀ u > 0, |Φ u| ≤ M * u ^ (-2 * s))
    {g : Vel d → ℝ} (hg : ContDiff ℝ 2 g) {f : Vel d → ℂ} (hf : Continuous f) :
    let μ := (volume : Measure (Vel d)).prod (sphereMeasure d)
    let vPost := fun x : Vel d × sphere (0 : Vel d) 1 => postVel x.1 vs x.2
    let ψ := fun a : ℝ => if a ≤ r then (1 : ℝ) else 0
    let W := fun x : Vel d × sphere (0 : Vel d) 1 =>
      Φ ‖x.1 - vs‖ * K.ang (⟪x.1 - vs, x.2⟫ / ‖x.1 - vs‖) * ψ ‖vPost x - x.1‖
    let D := fun x => (W x * (g x.1 - g (vPost x))) • f (vPost x)
    let L := fun x => (W x * fderiv ℝ g (vPost x) (x.1 - vPost x)) • f (vPost x)
    Integrable D μ → Integrable L μ →
      ‖∫ x, D x ∂μ‖ₑ ≤
        ENNReal.ofReal M *
          (displacementConst d s C * ENNReal.ofReal (2 ^ (1 - s) * r ^ (2 - 2 * s))) *
          (eLpNorm (fun v => ‖fderiv ℝ (fderiv ℝ g) v‖) 2 volume * eLpNorm f 2 volume) := by
  intro μ vPost ψ W D L hD hL
  let S := sphere (0 : Vel d) 1
  let G (v : Vel d) := ‖fderiv ℝ (fderiv ℝ g) v‖
  have hG : Continuous G :=
    ((hg.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).norm
  have ht := integral_inputDifference_eq_integral_taylor vs Φ K.ang ψ hg f hD hL
  let U (x : Vel d × S) (t : ℝ) : ℝ :=
    (1 - t) * fderiv ℝ (fderiv ℝ g) (vPost x + t • (x.1 - vPost x))
      (x.1 - vPost x) (x.1 - vPost x)
  let R (x : Vel d × S) := (W x * (∫ t in (0 : ℝ)..1, U x t)) • f (vPost x)
  change (∫ x, D x ∂μ) = ∫ x, R x ∂μ at ht
  rw [ht]
  let J (t : ℝ) (v : Vel d) (σ : S) :=
    (if ‖postVel v vs σ - v‖ ≤ r then
      ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
        (‖postVel v vs σ - v‖ ^ 2 * |Φ ‖v - vs‖|)) else 0) *
    (‖G (lineMap (postVel v vs σ) v t)‖ₑ * ‖f (postVel v vs σ)‖ₑ)
  have hJ : Measurable (fun p : ℝ × Vel d × S => J p.1 p.2.1 p.2.2) := by
    let P (p : ℝ × Vel d × S) := postVel p.2.1 vs p.2.2
    have hP : Continuous P := by unfold P postVel; fun_prop
    have hV : Continuous (fun p : ℝ × Vel d × S => p.2.1) := by fun_prop
    have hD := (hP.sub hV).norm.measurable
    have hΦabs : Measurable (fun p : ℝ × Vel d × S => |Φ ‖p.2.1 - vs‖|) :=
      continuous_abs.measurable.comp
        (hΦm.comp (hV.sub (continuous_const (y := vs))).norm.measurable)
    have hline : Continuous (fun p : ℝ × Vel d × S => lineMap (P p) p.2.1 p.1) := by
      simp only [lineMap_apply_module']
      fun_prop
    apply Measurable.mul
    · refine Measurable.ite (measurableSet_le hD measurable_const) ?_ measurable_const
      exact ((h.measurable_ang.comp (by fun_prop)).mul
        ((hD.pow_const _).mul hΦabs)).ennreal_ofReal
    · exact (hG.comp hline).enorm.measurable.mul (hf.comp hP).enorm.measurable
  let V (x : Vel d × S) := ∫⁻ t in Icc (0 : ℝ) 1, J t x.1 x.2
  have hV : Measurable V :=
    (measurable_swap_iff.mpr hJ).lintegral_prod_right' (ν := volume.restrict (Icc 0 1))
  have hpoint (x : Vel d × S) : ‖R x‖ₑ ≤ V x := by
    have hτ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
        ‖U x t‖ₑ ≤ ENNReal.ofReal (‖vPost x - x.1‖ ^ 2) *
          ‖G (lineMap (vPost x) x.1 t)‖ₑ := by
      have hline : lineMap (vPost x) x.1 t =
          vPost x + t • (x.1 - vPost x) := by
        rw [lineMap_apply_module', add_comm]
      have hG₀ : 0 ≤ G (lineMap (vPost x) x.1 t) :=
        norm_nonneg (fderiv ℝ (fderiv ℝ g) (lineMap (vPost x) x.1 t))
      rw [← ofReal_norm (U x t), Real.enorm_eq_ofReal hG₀,
        ← ENNReal.ofReal_mul (sq_nonneg _), hline]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [U, G]
      rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), norm_sub_rev (vPost x) x.1]
      have hC := ContinuousLinearMap.le_opNorm
        ((fderiv ℝ (fderiv ℝ g) (vPost x + t • (x.1 - vPost x))) (x.1 - vPost x))
        (x.1 - vPost x)
      have hC' := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fderiv ℝ g) (vPost x + t • (x.1 - vPost x))) (x.1 - vPost x)
      calc
        _ ≤ (1 - t) * (‖fderiv ℝ (fderiv ℝ g) (vPost x + t • (x.1 - vPost x))‖ *
            ‖x.1 - vPost x‖ * ‖x.1 - vPost x‖) :=
          mul_le_mul_of_nonneg_left (hC.trans (mul_le_mul_of_nonneg_right hC' (norm_nonneg _)))
            (sub_nonneg.mpr ht.2)
        _ ≤ 1 * (‖fderiv ℝ (fderiv ℝ g) (vPost x + t • (x.1 - vPost x))‖ *
            ‖x.1 - vPost x‖ * ‖x.1 - vPost x‖) :=
          mul_le_mul_of_nonneg_right (sub_le_self _ ht.1.le) (by positivity)
        _ = _ := by ring
    let B := ENNReal.ofReal (‖vPost x - x.1‖ ^ 2)
    let Y (t : ℝ) := ‖G (lineMap (vPost x) x.1 t)‖ₑ
    have hY : Measurable Y := (hG.comp lineMap_continuous).enorm.measurable
    have hI : ‖∫ t in (0 : ℝ)..1, U x t‖ₑ ≤ B * ∫⁻ t in Icc (0 : ℝ) 1, Y t := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← lintegral_const_mul _ hY]
      refine (enorm_integral_le_lintegral_enorm _).trans
        ((setLIntegral_mono' measurableSet_Ioc hτ).trans ?_)
      exact lintegral_mono_set (Ioc_subset_Icc_self)
    have hK := K.ang_nonneg (⟪x.1 - vs, (x.2 : Vel d)⟫ / ‖x.1 - vs‖)
    have hJform (t : ℝ) : J t x.1 x.2 = (‖W x‖ₑ * B * ‖f (vPost x)‖ₑ) * Y t := by
      by_cases hcut : ‖vPost x - x.1‖ ≤ r
      · have hnorm : ‖W x‖ₑ = ENNReal.ofReal
            (K.ang (⟪x.1 - vs, (x.2 : Vel d)⟫ / ‖x.1 - vs‖) * |Φ ‖x.1 - vs‖|) := by
          rw [← ofReal_norm]
          simp [W, ψ, hcut, Real.norm_eq_abs, abs_of_nonneg hK, mul_comm]
        change (if ‖vPost x - x.1‖ ≤ r then _ else 0) *
          (Y t * ‖f (vPost x)‖ₑ) = _
        rw [if_pos hcut, hnorm]
        dsimp only [B]
        rw [← ENNReal.ofReal_mul (mul_nonneg hK (abs_nonneg _))]
        rw [show K.ang (⟪x.1 - vs, (x.2 : Vel d)⟫ / ‖x.1 - vs‖) *
            (‖vPost x - x.1‖ ^ 2 * |Φ ‖x.1 - vs‖|) =
          K.ang (⟪x.1 - vs, (x.2 : Vel d)⟫ / ‖x.1 - vs‖) *
            |Φ ‖x.1 - vs‖| * ‖vPost x - x.1‖ ^ 2 by ring]
        ac_rfl
      · simp [J, W, ψ, hcut, vPost] at *
    change ‖R x‖ₑ ≤ ∫⁻ t in Icc (0 : ℝ) 1, J t x.1 x.2
    simp_rw [hJform, lintegral_const_mul _ hY]
    rw [show ‖R x‖ₑ = (‖W x‖ₑ * ‖∫ t in (0 : ℝ)..1, U x t‖ₑ) * ‖f (vPost x)‖ₑ by
      simp only [R, enorm_smul, enorm_mul]]
    exact (mul_le_mul_left (mul_le_mul_right hI _) _).trans_eq (by ac_rfl)
  calc
    _ ≤ ∫⁻ x, ‖R x‖ₑ ∂μ := enorm_integral_le_lintegral_enorm R
    _ ≤ ∫⁻ x, V x ∂μ := lintegral_mono hpoint
    _ ≤ _ := by
      have hV' : AEMeasurable (Function.uncurry fun v (σ : S) => V (v, σ)) μ :=
        hV.aemeasurable
      refine (lintegral_lintegral hV').ge.trans ?_
      exact h.lintegral_small_inputDifference_segment_le hforward hd hs vs hr hΦm hM hΦ hG hf

end KineticTheory.Boltzmann.NonCutoff
