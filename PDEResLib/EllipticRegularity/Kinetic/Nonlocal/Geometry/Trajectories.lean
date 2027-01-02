import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PDEResLib.EllipticRegularity.Kinetic.Equation.Scaling
import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Kernel.VelocityEnergy

/-!
# Trajectories for diffusion of order `2s`

The curves `r ↦ (-r²ˢ, X_r, V_r)` with parameters `(a, b)`, where
`V_r = r (a cos ln r + b sin ln r)` and `X_r' = -2s r²ˢ⁻¹ V_r`. For every `r` the map
`(a, b) ↦ (X_r / r¹⁺²ˢ, V_r / r)` is invertible with bounds that do not depend on `r`. So the points
of the curves at scale `r` fill a box of size `r¹⁺²ˢ` in position and `r` in velocity.

## Main definitions

* `trajectory s r m`: the curves.
* `trajectoryWeight d`: a smooth probability density for the parameters, positive near zero.
* `trajectoryAverage s r f z`: the average of `f` over the points `z ∘ trajectory s r m`.
-/

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic.Nonlocal

variable {d : ℕ} {s : ℝ}

/-- The point at scale `r` of the curve with parameters `m = (a, b)`. -/
def trajectory (s r : ℝ) (m : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : Phase d :=
  (-r ^ (2 * s),
    -(2 * s / ((2 * s + 1) ^ 2 + 1) * r ^ (2 * s + 1)) •
      (((2 * s + 1) * Real.cos (Real.log r) + Real.sin (Real.log r)) • m.1 +
        ((2 * s + 1) * Real.sin (Real.log r) - Real.cos (Real.log r)) • m.2),
    r • (Real.cos (Real.log r) • m.1 + Real.sin (Real.log r) • m.2))

/-- The bump function that defines the weight of the parameters. -/
def trajectoryBump (d : ℕ) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) where
  rIn := 1
  rOut := 2
  rIn_pos := one_pos
  rIn_lt_rOut := one_lt_two

/-- A smooth probability density on the parameters with support in the closed ball of radius `2`,
positive on the ball. -/
def trajectoryWeight (d : ℕ) : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
  (trajectoryBump d).normed volume

/-- The average of `f` over the points at scale `r` of the curves that start at `z`. -/
def trajectoryAverage (s r : ℝ) (f : Phase d → ℝ) (z : Phase d) : ℝ :=
  ∫ m, trajectoryWeight d m * f (kmul z (trajectory s r m))

/-! ### The curves -/

/-- The curves are measurable as functions of all parameters. -/
theorem measurable_trajectory : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d) ↦ trajectory s q.1 q.2 := by
  unfold trajectory; fun_prop

/-- The curves depend smoothly on the parameters. -/
theorem contDiff_trajectory (r : ℝ) : ContDiff ℝ ∞ (trajectory s r : _ → Phase d) := by
  unfold trajectory; fun_prop

/-- A combination of two vectors with coefficients at most `c` has norm at most `2 c ‖m‖`. -/
private theorem norm_smul_add_smul_le {a b c : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ c)
    (m : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ‖a • m.1 + b • m.2‖ ≤ 2 * c * ‖m‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, two_mul, add_mul]
  exact add_le_add (mul_le_mul ha (norm_fst_le m) (norm_nonneg _) ((abs_nonneg a).trans ha))
    (mul_le_mul hb (norm_snd_le m) (norm_nonneg _) ((abs_nonneg a).trans ha))

/-- The velocities at scale `r` are at most `2 r ‖m‖`. -/
theorem norm_trajectory_velocity_le {r : ℝ} (hr : 0 ≤ r)
    (m : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ‖(trajectory s r m).2.2‖ ≤ 2 * r * ‖m‖ := by
  have h := norm_smul_add_smul_le (Real.abs_cos_le_one (Real.log r))
    (Real.abs_sin_le_one (Real.log r)) m
  rw [trajectory, norm_smul, Real.norm_of_nonneg hr]
  exact (mul_le_mul_of_nonneg_left h hr).trans_eq (by ring)

/-- The points at scale `r` converge to the origin as `r → 0`. -/
theorem norm_trajectory_le (hs : 0 < s) {r : ℝ} (hr : 0 ≤ r)
    (m : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ‖trajectory s r m‖ ≤ (r ^ (2 * s) + 2 * r ^ (2 * s + 1) + 2 * r) * (1 + ‖m‖) := by
  have h0 (a : ℝ) := Real.rpow_nonneg hr a
  have hm := norm_nonneg m
  have h1 := abs_le.1 (Real.abs_cos_le_one (Real.log r))
  have h2 := abs_le.1 (Real.abs_sin_le_one (Real.log r))
  have hx := norm_smul_add_smul_le (c := 2 * s + 2)
    (a := (2 * s + 1) * Real.cos (Real.log r) + Real.sin (Real.log r))
    (b := (2 * s + 1) * Real.sin (Real.log r) - Real.cos (Real.log r))
    (abs_le.2 ⟨by nlinarith, by nlinarith⟩) (abs_le.2 ⟨by nlinarith, by nlinarith⟩) m
  have hκ : 2 * s / ((2 * s + 1) ^ 2 + 1) * (2 * (2 * s + 2)) ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  refine norm_phase_le_iff.2 ⟨?_, ?_, (norm_trajectory_velocity_le hr m).trans ?_⟩
  · rw [trajectory, abs_neg, abs_of_nonneg (h0 _)]
    nlinarith [h0 (2 * s), h0 (2 * s + 1), mul_nonneg (h0 (2 * s)) hm,
      mul_nonneg (h0 (2 * s + 1)) hm, mul_nonneg hr hm]
  · rw [trajectory, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
    have := mul_le_mul_of_nonneg_right hκ (mul_nonneg (h0 (2 * s + 1)) hm)
    nlinarith [h0 (2 * s), h0 (2 * s + 1), mul_nonneg (h0 (2 * s)) hm,
      mul_nonneg (h0 (2 * s + 1)) hm, mul_nonneg hr hm]
  · nlinarith [h0 (2 * s), h0 (2 * s + 1), mul_nonneg (h0 (2 * s)) hm,
      mul_nonneg (h0 (2 * s + 1)) hm, mul_nonneg hr hm]

/-- The derivative of the velocity `V_r` in the scale. -/
def trajectoryRate (r : ℝ) (m : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (Real.cos (Real.log r) - Real.sin (Real.log r)) • m.1 +
    (Real.sin (Real.log r) + Real.cos (Real.log r)) • m.2

/-- The derivative of the velocity is at most `4 ‖m‖`. -/
theorem norm_trajectoryRate_le (r : ℝ) (m : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ‖trajectoryRate r m‖ ≤ 4 * ‖m‖ := by
  have h1 := abs_le.1 (Real.abs_cos_le_one (Real.log r))
  have h2 := abs_le.1 (Real.abs_sin_le_one (Real.log r))
  exact (norm_smul_add_smul_le (c := 2) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) m).trans_eq (by ring)

/-- The derivative of a function along a curve. -/
theorem hasDerivAt_comp_trajectory {F : Phase d → ℝ} (hF : Differentiable ℝ F) {r : ℝ} (hr : 0 < r)
    (m : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r ↦ F (trajectory s r m))
      (-(2 * s * r ^ (2 * s - 1) * transport F (trajectory s r m)) +
        fderiv ℝ F (trajectory s r m) (jump (trajectoryRate r m))) r := by
  have hl := Real.hasDerivAt_log hr.ne'
  have hp (a : ℝ) := Real.hasDerivAt_rpow_const (p := a) (.inl hr.ne')
  have e1 : r ^ (2 * s + 1 - 1) = r ^ (2 * s - 1) * r := by
    rw [← Real.rpow_add_one hr.ne']; congr 1; ring
  have e2 : r ^ (2 * s + 1) = r ^ (2 * s - 1) * r * r := by
    rw [← Real.rpow_add_one hr.ne', ← Real.rpow_add_one hr.ne']; congr 1; ring
  have ht : HasDerivAt (fun r ↦ trajectory s r m) ((-(2 * s * r ^ (2 * s - 1))) •
      (1, (trajectory s r m).2.2, 0) + jump (trajectoryRate r m)) r := by
    refine ((hp (2 * s)).fun_neg.prodMk ((((hp (2 * s + 1)).const_mul _).fun_neg.fun_smul
      ((((hl.cos.const_mul (2 * s + 1)).fun_add hl.sin).smul_const m.1).fun_add
        (((hl.sin.const_mul (2 * s + 1)).fun_sub hl.cos).smul_const m.2))).prodMk
          ((hasDerivAt_id' r).fun_smul ((hl.cos.smul_const m.1).fun_add
            (hl.sin.smul_const m.2))))).congr_deriv ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [trajectory, jump, trajectoryRate, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul, add_zero, smul_zero, zero_add, e1, e2] <;>
      [ring; skip; skip] <;>
      match_scalars <;> field_simp <;> ring
  refine ((hF (trajectory s r m)).hasFDerivAt.comp_hasDerivAt r ht).congr_deriv ?_
  rw [map_add, map_smul, transport, smul_eq_mul, neg_mul]

/-- The shift of the parameters that moves the velocity at scale `r` by `h` and does not move the
position. -/
def trajectoryShift (s r : ℝ) (h : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  ((r⁻¹ * (Real.cos (Real.log r) - (2 * s + 1) * Real.sin (Real.log r))) • h,
    (r⁻¹ * (Real.sin (Real.log r) + (2 * s + 1) * Real.cos (Real.log r))) • h)

/-- A shift of the parameters moves the velocity. -/
theorem trajectory_add_trajectoryShift {r : ℝ} (hr : 0 < r)
    (m : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d)) :
    trajectory s r (m + trajectoryShift s r h) = trajectory s r m + jump h := by
  have hc := Real.sin_sq_add_cos_sq (Real.log r)
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [trajectory, trajectoryShift, jump, Prod.fst_add, Prod.snd_add, add_zero]
  · match_scalars <;> ring
  · match_scalars <;> field_simp
    linear_combination hc

/-- The shift of the parameters is at most `4 ‖h‖ / r`. -/
theorem norm_trajectoryShift_le (hs : 0 < s) (hs1 : s < 1) {r : ℝ} (hr : 0 < r)
    (h : EuclideanSpace ℝ (Fin d)) : ‖trajectoryShift s r h‖ ≤ 4 * (‖h‖ / r) := by
  have h1 := abs_le.1 (Real.abs_cos_le_one (Real.log r))
  have h2 := abs_le.1 (Real.abs_sin_le_one (Real.log r))
  have key {c : ℝ} (hc : |c| ≤ 4) : ‖(r⁻¹ * c) • h‖ ≤ 4 * (‖h‖ / r) := by
    rw [norm_smul, norm_mul, norm_inv, Real.norm_of_nonneg hr.le, Real.norm_eq_abs]
    calc _ = |c| * (‖h‖ / r) := by ring
      _ ≤ _ := by gcongr
  exact norm_prod_le_iff.2 ⟨key (abs_le.2 ⟨by nlinarith, by nlinarith⟩),
    key (abs_le.2 ⟨by nlinarith, by nlinarith⟩)⟩

/-! ### The weight and the averages -/

/-- The weight is smooth. -/
@[fun_prop]
theorem contDiff_trajectoryWeight : ContDiff ℝ ∞ (trajectoryWeight d) :=
  (trajectoryBump d).contDiff_normed

/-- The weight is nonnegative. -/
theorem trajectoryWeight_nonneg (m : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    0 ≤ trajectoryWeight d m :=
  (trajectoryBump d).nonneg_normed m

/-- The weight is bounded. -/
theorem exists_trajectoryWeight_le (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ m, trajectoryWeight d m ≤ C := by
  obtain ⟨C, h⟩ := (contDiff_trajectoryWeight (d := d)).continuous.bounded_above_of_compact_support
    (trajectoryBump d).hasCompactSupport_normed
  exact ⟨C + 1, by linarith [(norm_nonneg _).trans (h 0)],
    fun m ↦ ((le_abs_self _).trans (h m)).trans (by linarith)⟩

/-- The Lebesgue measure on the parameters is a Haar measure. -/
instance : Measure.IsAddHaarMeasure
    (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The support of the weight is the closed ball of radius `2`. -/
theorem tsupport_trajectoryWeight : tsupport (trajectoryWeight d) = closedBall 0 2 :=
  (trajectoryBump d).tsupport_normed_eq

/-- The weight has compact support. -/
theorem hasCompactSupport_trajectoryWeight : HasCompactSupport (trajectoryWeight d) :=
  (trajectoryBump d).hasCompactSupport_normed

/-- The weight has integral one. -/
theorem integral_trajectoryWeight : ∫ m, trajectoryWeight d m = 1 :=
  (trajectoryBump d).integral_normed

/-- The weight is integrable. -/
theorem integrable_trajectoryWeight : Integrable (trajectoryWeight d) :=
  (trajectoryBump d).integrable_normed

/-- Right translations preserve integrals. -/
theorem integral_comp_kmul_right (f : Phase d → ℝ) (c : Phase d) :
    ∫ z, f (kmul z c) = ∫ z, f z := by
  have hi : Function.Injective fun z ↦ kmul z c := fun a b h ↦ by
    simpa [kmul_assoc] using congrArg (kmul · (kinv c)) h
  exact (measurePreserving_kmul_right c).integral_comp
    ((by fun_prop : Continuous _).measurableEmbedding hi) f

/-- Products with a translate at a moving point are measurable. -/
theorem aestronglyMeasurable_comp_kmul {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    {c : α → Phase d} (hc : Measurable c) {f : Phase d → ℝ} (hf : AEStronglyMeasurable f) :
    AEStronglyMeasurable (fun q : Phase d × α ↦ f (kmul q.1 (c q.2))) (volume.prod ν) :=
  hf.comp_quasiMeasurePreserving (.prod_of_left (by fun_prop : Measurable _).aemeasurable
    (.of_forall fun q ↦ (measurePreserving_kmul_right (c q)).quasiMeasurePreserving))

/-- Averaging does not increase the norms. -/
theorem eLpNorm_trajectoryAverage_le {f : Phase d → ℝ} (hf : AEStronglyMeasurable f) (r : ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (trajectoryAverage s r f) p volume ≤ eLpNorm f p volume := by
  have hw := contDiff_trajectoryWeight (d := d)
  refine (MinkowskiIntegral.eLpNorm_integral_le_of_aestronglyMeasurable
    (f := fun q : Phase d × _ ↦ trajectoryWeight d q.2 * f (kmul q.1 (trajectory s r q.2)))
    (hw.continuous.aestronglyMeasurable.comp_snd.mul (aestronglyMeasurable_comp_kmul
      (contDiff_trajectory r).continuous.measurable hf)) hp).trans ?_
  calc _ ≤ ∫⁻ m, ‖trajectoryWeight d m‖ₑ * eLpNorm f p volume := lintegral_mono fun m ↦
        (eLpNorm_const_smul_le (c := trajectoryWeight d m)).trans_eq (congrArg _
          (eLpNorm_comp_measurePreserving hf (measurePreserving_kmul_right (trajectory s r m))))
    _ = _ := by
        rw [lintegral_mul_const _ hw.continuous.measurable.eNorm,
          ← ofReal_integral_norm_eq_lintegral_eNorm integrable_trajectoryWeight]
        simp [Real.norm_of_nonneg (trajectoryWeight_nonneg _), integral_trajectoryWeight]

/-- The averages of a nonnegative function are nonnegative. -/
theorem trajectoryAverage_nonneg {f : Phase d → ℝ} (hf : ∀ z, 0 ≤ f z) (r : ℝ) (z : Phase d) :
    0 ≤ trajectoryAverage s r f z :=
  integral_nonneg fun m ↦ mul_nonneg (trajectoryWeight_nonneg m) (hf _)

/-- The integrand of the average of an integrable function is integrable in both variables. -/
theorem integrable_trajectoryWeight_mul {f : Phase d → ℝ} (hf : Integrable f) (r : ℝ) :
    Integrable (fun q : Phase d × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      trajectoryWeight d q.2 * f (kmul q.1 (trajectory s r q.2))) (volume.prod volume) := by
  refine (integrable_prod_iff' (contDiff_trajectoryWeight.continuous.aestronglyMeasurable.comp_snd
    |>.mul (aestronglyMeasurable_comp_kmul (contDiff_trajectory r).continuous.measurable
      hf.1))).2 ⟨.of_forall fun m ↦ ?_, ?_⟩
  · exact ((measurePreserving_kmul_right (trajectory s r m)).integrable_comp_of_integrable
      hf).const_mul (trajectoryWeight d m)
  · simp only [Pi.mul_apply, norm_mul, integral_const_mul]
    simp_rw [fun m ↦ (integral_comp_kmul_right (fun z ↦ ‖f z‖) (trajectory s r m))]
    exact integrable_trajectoryWeight.norm.mul_const _

/-- Averaging preserves the integral. -/
theorem integral_trajectoryAverage {f : Phase d → ℝ} (hf : Integrable f) (r : ℝ) :
    Integrable (trajectoryAverage s r f) ∧ ∫ z, trajectoryAverage s r f z = ∫ z, f z := by
  have hi := integrable_trajectoryWeight_mul (s := s) hf r
  refine ⟨hi.integral_prod_left, (integral_integral_swap hi).trans ?_⟩
  simp_rw [integral_const_mul, integral_comp_kmul_right f, integral_mul_const,
    integral_trajectoryWeight, one_mul]

/-- Averaging is linear. -/
theorem trajectoryAverage_sub_ae {f g : Phase d → ℝ} (hf : Integrable f) (hg : Integrable g)
    (r : ℝ) : trajectoryAverage s r (f - g) =ᵐ[volume]
      trajectoryAverage s r f - trajectoryAverage s r g := by
  filter_upwards [(integrable_trajectoryWeight_mul (s := s) hf r).prod_right_ae,
    (integrable_trajectoryWeight_mul (s := s) hg r).prod_right_ae] with z h1 h2
  simp only [trajectoryAverage, Pi.sub_apply, mul_sub]
  exact integral_sub h1 h2

end EllipticRegularity.Kinetic.Nonlocal
