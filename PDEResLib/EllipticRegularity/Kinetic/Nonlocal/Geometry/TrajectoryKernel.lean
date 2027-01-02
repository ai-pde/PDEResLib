import Mathlib.Probability.Distributions.Fernique
import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Geometry.Scaling
import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Geometry.Trajectories
import PDEResLib.EllipticRegularity.Foundations.Geometry.Affine

/-!
# The change of variables for the trajectories

The map `(r, m) ↦ trajectory s r m` is a change of variables onto the negative times, whose Jacobian
is a multiple of `r^{2s + 2d(1+s) - 1}`. So the points of the curves with scales up to `ϱ` and the
weight `r^{θ-1}` have a density in `Lᵇ` for some `b > 1`, and Young's inequality applies.

## Main results

* `measurePreserving_trajectory`: the change of variables.
* `exists_eLpNorm_lintegral_trajectory_le`: averages over the curves gain integrability.
* `exists_lintegral_scaleMap_le`: averages over the curves with scales in `(ϱ, 2ϱ]` control the
  average over a cylinder of size comparable to `ϱ`.
-/

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic.Nonlocal

variable {d : ℕ} {s : ℝ}

/-- The points of the curves are measurable functions of a parameter. -/
@[fun_prop]
theorem _root_.Measurable.jumpTrajectory {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    {g : X → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x ↦ trajectory s (f x) (g x) :=
  measurable_trajectory.comp (hf.prodMk hg)

/-- The inverse is a measurable function of a parameter. -/
@[fun_prop]
theorem _root_.Measurable.kinv {X : Type*} [MeasurableSpace X] {f : X → Phase d}
    (hf : Measurable f) : Measurable fun x ↦ kinv (f x) :=
  contDiff_kinv.continuous.measurable.comp hf

/-- The constant `2s / ((2s+1)² + 1)` in the position of the curves. -/
def trajectoryConst (s : ℝ) : ℝ := 2 * s / ((2 * s + 1) ^ 2 + 1)

/-- The constant of the curves is positive. -/
theorem trajectoryConst_pos (hs : 0 < s) : 0 < trajectoryConst s := by
  unfold trajectoryConst; positivity

/-- The Jacobian of `(r, m) ↦ trajectory s r m`. -/
def trajectoryJacobian (d : ℕ) (s r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * s * trajectoryConst s ^ d * r ^ (2 * s + 2 * d * (1 + s) - 1))

/-- The Jacobian is measurable as a function of all parameters. -/
theorem measurable_trajectoryJacobian_fst : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d) ↦ trajectoryJacobian d s q.1 := by
  unfold trajectoryJacobian; fun_prop

/-- The Jacobian is positive at positive scales. -/
theorem trajectoryJacobian_ne_zero (hs : 0 < s) {r : ℝ} (hr : 0 < r) :
    trajectoryJacobian d s r ≠ 0 := by
  have := trajectoryConst_pos hs
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

/-! ### The change of variables -/

/-- Rotations of pairs of vectors preserve the sum of the squares of the norms. -/
private theorem norm_rotation_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ : ℝ) (x : E × E) : ‖(ContinuousLinearMap.rotation θ x).1‖ ^ 2 +
      ‖(ContinuousLinearMap.rotation θ x).2‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  simp only [ContinuousLinearMap.rotation_apply, norm_add_sq_real, norm_smul, mul_pow,
    real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, sq_abs, neg_sq]
  linear_combination (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) * Real.sin_sq_add_cos_sq θ

/-- Rotations of pairs of vectors preserve the Lebesgue measure. -/
theorem measurePreserving_rotation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (θ : ℝ) :
    MeasurePreserving (ContinuousLinearMap.rotation (E := E) θ) volume volume := by
  let L : WithLp 2 (E × E) →ₗᵢ[ℝ] WithLp 2 (E × E) :=
    { toLinearMap := (WithLp.linearEquiv 2 ℝ (E × E)).symm.toLinearMap ∘ₗ
        (ContinuousLinearMap.rotation θ).toLinearMap ∘ₗ
          (WithLp.linearEquiv 2 ℝ (E × E)).toLinearMap
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        exact norm_rotation_sq θ x.ofLp }
  exact (WithLp.volume_preserving_ofLp E E).comp ((LinearIsometryEquiv.ofSurjective L
    (LinearMap.surjective_of_injective L.injective)).measurePreserving.comp
      (WithLp.volume_preserving_toLp E E))

/-- The position on the curves in terms of the rotated parameters. -/
private theorem trajectory_position (s r : ℝ)
    (m : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (trajectory s r m).2.1 = (-(trajectoryConst s * r ^ (2 * s + 1) * (2 * s + 1))) •
      (ContinuousLinearMap.rotation (Real.log r) m).1 + (trajectoryConst s * r ^ (2 * s + 1)) •
        (ContinuousLinearMap.rotation (Real.log r) m).2 := by
  simp only [trajectory, ContinuousLinearMap.rotation_apply, trajectoryConst]
  module

/-- For fixed `r > 0` the position and the velocity of `trajectory s r m` depend on `m` by a linear
change of variables with determinant `± (κ r^{2s+2})^d`. -/
theorem lintegral_eq_mul_lintegral_trajectory_snd (hs : 0 < s) {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y = ENNReal.ofReal ((trajectoryConst s * r ^ (2 * s + 1) * r) ^ d) *
      ∫⁻ m, g (trajectory s r m).2 := by
  have hκ := trajectoryConst_pos hs
  have he (m) := Prod.ext (y := (_, r • (ContinuousLinearMap.rotation (Real.log r) m).1))
    (trajectory_position (d := d) s r m) rfl
  simp_rw [he]
  set a := trajectoryConst s * r ^ (2 * s + 1)
  have ha : 0 < a := by positivity
  have hΦ : Measurable fun m : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    g ((-(a * (2 * s + 1))) • m.1 + a • m.2, r • m.1) := by fun_prop
  rw [(measurePreserving_rotation _).lintegral_comp hΦ, Measure.volume_eq_prod,
    lintegral_prod_symm _ hg.aemeasurable, lintegral_prod _ hΦ.aemeasurable,
    lintegral_eq_comp_affine _ 0 hr, mul_pow, mul_comm (a ^ d), ENNReal.ofReal_mul (by positivity),
    mul_assoc, ← lintegral_const_mul' (ENNReal.ofReal (a ^ d)) _ ENNReal.ofReal_ne_top]
  refine congrArg _ (lintegral_congr fun p ↦ ?_)
  rw [lintegral_eq_comp_affine _ ((-(a * (2 * s + 1))) • p) ha, zero_add]

/-- The substitution `t = -r²ˢ` of the time. -/
private theorem setLIntegral_Iio_eq_comp_neg_rpow (hs : 0 < s) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t in Iio 0, f t = ∫⁻ r in Ioi 0, ENNReal.ofReal (2 * s * r ^ (2 * s - 1)) *
      f (-r ^ (2 * s)) := by
  have h2 : 2 * s ≠ 0 := by positivity
  have h : (fun r : ℝ ↦ -r ^ (2 * s)) '' Ioi 0 = Iio 0 := by
    refine Subset.antisymm (image_subset_iff.2 fun r hr ↦ by simpa using Real.rpow_pos_of_pos hr _)
      fun t ht ↦ ⟨(-t) ^ (2 * s)⁻¹, Real.rpow_pos_of_pos (neg_pos.2 ht) _, ?_⟩
    simpa using congrArg Neg.neg (Real.rpow_inv_rpow (neg_pos.2 ht).le h2)
  rw [← h, lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn measurableSet_Ioi
    (fun r hr ↦ (Real.hasDerivAt_rpow_const (.inl (ne_of_gt hr))).fun_neg.hasDerivWithinAt)
    fun a ha b _ hab ↦ neg_le_neg (Real.rpow_le_rpow (le_of_lt (mem_Ioi.1 ha)) hab
      (by positivity))]
  simp

/-- **Change of variables for the trajectories**: `(r, m) ↦ trajectory s r m` maps the measure
`J(r) dr dm` on `r > 0` to the Lebesgue measure on `t < 0`. -/
theorem measurePreserving_trajectory (d : ℕ) (hs : 0 < s) :
    MeasurePreserving (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        trajectory s q.1 q.2)
      ((volume.restrict (Ioi 0 ×ˢ univ)).withDensity fun q ↦ trajectoryJacobian d s q.1)
      (volume.restrict (Iio (0 : ℝ) ×ˢ univ)) := by
  refine ⟨measurable_trajectory, Measure.ext_of_lintegral _ fun g hg ↦ ?_⟩
  have hgT := hg.comp (measurable_trajectory (d := d) (s := s))
  have hκ := trajectoryConst_pos hs
  rw [lintegral_map hg measurable_trajectory]
  refine (lintegral_withDensity_eq_lintegral_mul _ measurable_trajectoryJacobian_fst hgT).trans ?_
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hg.aemeasurable, setLIntegral_prod _
    (measurable_trajectoryJacobian_fst.mul hgT).aemeasurable, setLIntegral_Iio_eq_comp_neg_rpow hs]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have e : 2 * s * trajectoryConst s ^ d * r ^ (2 * s + 2 * d * (1 + s) - 1) =
      2 * s * r ^ (2 * s - 1) * (trajectoryConst s * r ^ (2 * s + 1) * r) ^ d := by
    rw [mul_assoc (trajectoryConst s), ← Real.rpow_add_one hr.ne', mul_pow, ← Real.rpow_natCast
      (r ^ _), ← Real.rpow_mul hr.le, mul_mul_mul_comm, ← Real.rpow_add hr]
    congr 2; ring
  simp only [Measure.restrict_univ, Pi.mul_apply, trajectoryJacobian]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_eq_mul_lintegral_trajectory_snd hs
    hr (g := fun y ↦ g (-r ^ (2 * s), y)) (by fun_prop), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), e]
  rfl

/-! ### The gain of integrability -/

/-- The scales up to `ϱ` and the parameters in the support of the weight. -/
abbrev trajectorySet (d : ℕ) (ϱ : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  Ioc 0 ϱ ×ˢ closedBall 0 2

/-- Composition with the trajectories does not increase the norms. -/
private theorem eLpNorm_comp_trajectory_le (hs : 0 < s) (ϱ : ℝ) {h : Phase d → ℝ≥0∞}
    (hh : AEMeasurable h volume) (p : ℝ≥0∞) :
    eLpNorm (fun q ↦ h (trajectory s q.1 q.2)) p ((volume.restrict (trajectorySet d ϱ)).withDensity
      fun q ↦ trajectoryJacobian d s q.1) ≤ eLpNorm h p volume := by
  refine (eLpNorm_mono_measure _ ?_).trans ((eLpNorm_comp_measurePreserving
    hh.aestronglyMeasurable.restrict (measurePreserving_trajectory d hs)).trans_le
      (eLpNorm_restrict_le _ _ _ _))
  rw [← restrict_withDensity', ← restrict_withDensity']
  exact Measure.restrict_mono (Set.prod_mono Ioc_subset_Ioi_self (subset_univ _)) le_rfl

/-- A larger power of the scale can be exchanged for a power of its upper bound. -/
theorem lintegral_trajectorySet_rpow_le {α β ϱ N : ℝ} (hαβ : α ≤ β) (hϱ : ϱ ≤ N)
    (g : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ x in trajectorySet d ϱ, ENNReal.ofReal (x.1 ^ (β - 1)) * g x ≤
      ENNReal.ofReal (N ^ (β - α)) *
        ∫⁻ x in trajectorySet d ϱ, ENNReal.ofReal (x.1 ^ (α - 1)) * g x := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (measurableSet_Ioc.prod measurableSet_closedBall) fun x hx ↦ ?_
  have hx0 := hx.1.1
  have hxN := hx.1.2.trans hϱ
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hx0.le.trans hxN) _),
    show β - 1 = β - α + (α - 1) by ring, Real.rpow_add hx0]
  gcongr

/-- The density of the measure `r^{θ-1} dr dm` with respect to `J(r) dr dm`. -/
private def trajectoryDensity (d : ℕ) (s θ r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * s * trajectoryConst s ^ d)⁻¹ * r ^ (θ - (2 * s + 2 * d * (1 + s))))

/-- The density is measurable as a function of all parameters. -/
private theorem measurable_trajectoryDensity (θ : ℝ) : Measurable fun q : ℝ ×
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ trajectoryDensity d s θ q.1 := by
  unfold trajectoryDensity; fun_prop

/-- The product of the Jacobian with a power of the density. -/
private theorem trajectoryJacobian_mul_rpow (hs : 0 < s) {r : ℝ} (hr : 0 < r) (θ : ℝ) {b : ℝ}
    (hb : 0 ≤ b) : trajectoryJacobian d s r * trajectoryDensity d s θ r ^ b =
      ENNReal.ofReal (2 * s * trajectoryConst s ^ d * (2 * s * trajectoryConst s ^ d)⁻¹ ^ b *
        r ^ (θ * b - (b - 1) * (2 * s + 2 * d * (1 + s)) - 1)) := by
  have hκ := trajectoryConst_pos hs
  rw [trajectoryJacobian, trajectoryDensity, ENNReal.ofReal_rpow_of_nonneg (by positivity) hb,
    ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hr.le, mul_mul_mul_comm, ← Real.rpow_add hr]
  ring_nf

/-- The density is in `Lᵇ(J dr dm)` on bounded sets for small `b > 1`. -/
private theorem eLpNorm_trajectoryDensity_lt_top (hs : 0 < s) {θ b : ℝ} (hb : 0 < b)
    (hθ : (b - 1) * (2 * s + 2 * d * (1 + s)) < θ * b) (N : ℝ) :
    eLpNorm (fun q ↦ trajectoryDensity d s θ q.1) (ENNReal.ofReal b) ((volume.restrict
      (trajectorySet d N)).withDensity fun q ↦ trajectoryJacobian d s q.1) < ⊤ := by
  have hf := measurable_trajectoryDensity (d := d) (s := s) θ
  refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simpa) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable).2 ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_trajectoryJacobian_fst
    (hf.eNorm.pow_const _), ENNReal.toReal_ofReal hb.le]
  refine (setLIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_closedBall)
    fun q hq ↦ trajectoryJacobian_mul_rpow hs hq.1.1 θ hb.le).trans_lt ?_
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have := isFiniteMeasure_restrict.2 (measure_closedBall_lt_top (μ := volume) (r := 2)
    (x := (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))).ne
  have hi : IntegrableOn (fun r : ℝ ↦ r ^ (θ * b - (b - 1) * (2 * s + 2 * d * (1 + s)) - 1))
    (Ioc 0 N) := (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1
  exact ((hi.integrable.const_mul _).comp_fst _).lintegral_lt_top

/-- Integrals with the weight `r^{θ-1}` in terms of the measure `J(r) dr dm` on a larger set. -/
private theorem lintegral_trajectorySet_le_lintegral_density (hs : 0 < s) {θ : ℝ} (hθ : 0 < θ)
    {ϱ N : ℝ} (hϱ : ϱ ≤ N)
    (g : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ x in trajectorySet d ϱ, ENNReal.ofReal (x.1 ^ (θ - 1)) * g x ≤
      ENNReal.ofReal (ϱ ^ (θ / 2)) * ∫⁻ x, trajectoryDensity d s (θ / 2) x.1 * g x
        ∂(volume.restrict (trajectorySet d N)).withDensity fun q ↦ trajectoryJacobian d s q.1 := by
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ measurable_trajectoryJacobian_fst
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (lintegral_trajectorySet_rpow_le (half_le_self hθ.le) le_rfl g).trans ?_
  rw [sub_half]
  refine mul_le_mul_right ((lintegral_mono_set (Set.prod_mono_left
    (Ioc_subset_Ioc_right hϱ))).trans_eq (setLIntegral_congr_fun (measurableSet_Ioc.prod
      measurableSet_closedBall) fun x hx ↦ ?_)) _
  have hκ := trajectoryConst_pos hs
  have h := trajectoryJacobian_mul_rpow (d := d) hs hx.1.1 (θ / 2) zero_le_one
  rw [ENNReal.rpow_one, Real.rpow_one, mul_inv_cancel₀ (by positivity), one_mul, mul_one,
    sub_self, zero_mul, sub_zero] at h
  rw [Pi.mul_apply, ← mul_assoc, h]

/-- The exponents of Young's inequality: `b > 1` close to `1`, and `p > 2` with
`1/2 + 1/p = 1/b`. -/
private theorem exists_exponents {E θ : ℝ} (hE : 0 < E) (hθ : 0 < θ) : ∃ b p : ℝ, 1 < b ∧ 2 < p ∧
    (b - 1) * E < θ * b ∧ 2⁻¹ + (ENNReal.ofReal p)⁻¹ = (ENNReal.ofReal b)⁻¹ := by
  obtain ⟨b, hb1, hb2, hb⟩ : ∃ b, 1 < b ∧ b < 2 ∧ (b - 1) * E < θ * b := by
    have h := div_mul_cancel₀ θ (by positivity : E + θ ≠ 0)
    have h0 : 0 < θ / (E + θ) := by positivity
    exact ⟨1 + θ / (E + θ), by linarith, by nlinarith, by nlinarith⟩
  have h2b : 0 < 2 - b := by linarith
  refine ⟨b, 2 * b / (2 - b), hb1, by rw [lt_div_iff₀ h2b]; linarith, hb, ?_⟩
  have := PDEResLib.inv_ofReal_add_inv_ofReal (q := 2 * b / (2 - b)) two_pos
    (by linarith : 0 < b) (by positivity) (by field_simp; ring)
  rw [← ENNReal.inv_two_add_inv_two, add_assoc, ENNReal.ofReal_ofNat] at this
  exact ((ENNReal.add_right_inj (by simp)).1 this).symm

/-- **Averages over the curves gain integrability**: for the weight `r^{θ-1}`, `θ > 0`, they map
`L²` to `Lᵖ` and `L^{p'}` to `L²` for some `p > 2`, with a power of the largest scale. -/
theorem exists_eLpNorm_lintegral_trajectory_le (d : ℕ) (hs : 0 < s) {θ : ℝ} (hθ : 0 < θ) :
    ∃ p : ℝ, 2 < p ∧ ∀ N : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ T : Phase d → Phase d → Phase d,
      PDEResLib.KernelConvolution.IsKernel volume T → ∀ (ϱ : ℝ) (h : Phase d → ℝ≥0∞)
        (a q : ℝ≥0∞), 0 < ϱ → ϱ ≤ N → AEMeasurable h volume → 1 ≤ a →
        a⁻¹ + (2⁻¹ + (ENNReal.ofReal p)⁻¹) = 1 + q⁻¹ →
      eLpNorm (fun z ↦ ∫⁻ x in trajectorySet d ϱ,
        ENNReal.ofReal (x.1 ^ (θ - 1)) * h (T z (trajectory s x.1 x.2))) q volume ≤
        ENNReal.ofReal (C * ϱ ^ (θ / 2)) * eLpNorm h a volume := by
  obtain ⟨b, p, hb1, hp, hθb, hb'⟩ := exists_exponents
    (by positivity : 0 < 2 * s + 2 * d * (1 + s)) (half_pos hθ)
  refine ⟨p, hp, fun N ↦ ?_⟩
  obtain ⟨C, hC, -⟩ := ENNReal.lt_iff_exists_coe.1
    (eLpNorm_trajectoryDensity_lt_top (d := d) hs (by linarith) hθb N)
  refine ⟨C + 1, by positivity, fun T hT ϱ h a q hϱ hϱN hh ha hq ↦ ?_⟩
  rw [hb'] at hq
  have hK (ν : Measure (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) [SFinite ν] :
      AEMeasurable (fun q : Phase d × _ ↦ h (T q.1 (trajectory s q.2.1 q.2.2)))
        (volume.prod ν) :=
    hh.comp_quasiMeasurePreserving (.prod_of_left (hT.measurable.comp (measurable_fst.prodMk
      (measurable_trajectory.comp measurable_snd))).aemeasurable
        (.of_forall fun x ↦ (hT.right (trajectory s x.1 x.2)).quasiMeasurePreserving))
  have hw : Measurable fun x : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    ENNReal.ofReal (x.1 ^ (θ - 1)) := by fun_prop
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (g := fun z ↦ ∫⁻ x, trajectoryDensity d s (θ / 2)
    x.1 * h (T z (trajectory s x.1 x.2)) ∂(volume.restrict (trajectorySet d N)).withDensity
      fun q ↦ trajectoryJacobian d s q.1) q (((hw.comp measurable_snd).aemeasurable.mul
        (hK _)).lintegral_prod_right'.aestronglyMeasurable) (.of_forall fun z ↦
          lintegral_trajectorySet_le_lintegral_density hs hθ hϱN _)).trans ?_
  have := PDEResLib.eLpNorm_lintegral_mul_le_of_ae_eLpNorm_le (p := a) (B := eLpNorm h a volume)
    (measurable_trajectoryDensity (s := s) (θ / 2)).aemeasurable (hK _) ha
    (by simpa using hb1.le) hq
    (.of_forall fun z ↦ (eLpNorm_comp_trajectory_le hs N (hh.comp_quasiMeasurePreserving
      (hT.left z).quasiMeasurePreserving) a).trans_eq
        (eLpNorm_comp_measurePreserving hh.aestronglyMeasurable (hT.left z)))
    (.of_forall fun x ↦ (eLpNorm_comp_measurePreserving hh.aestronglyMeasurable (hT.right _)).le)
  rw [hC] at this
  refine (mul_le_mul_right this _).trans ?_
  grw [mul_comm (C + 1 : ℝ), ENNReal.ofReal_mul (by positivity), mul_assoc,
    ← le_add_of_nonneg_right zero_le_one, ENNReal.ofReal_coe_nnreal]

/-! ### The bound from below -/

/-- The parameters are bounded by the position and the velocity. -/
theorem norm_le_of_norm_trajectory_le (hs : 0 < s) (hs1 : s < 1) {r a : ℝ} (hr : 0 < r)
    {m : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hx : ‖(trajectory s r m).2.1‖ ≤ a * r ^ (2 * s + 1))
    (hv : ‖(trajectory s r m).2.2‖ ≤ a * r) : ‖m‖ ≤ (4 + (trajectoryConst s)⁻¹) * a := by
  have hκ := trajectoryConst_pos hs
  have hp := Real.rpow_pos_of_pos hr (2 * s + 1)
  have h1 := norm_rotation_sq (Real.log r) m
  have h2 := trajectory_position s r m
  set p := (ContinuousLinearMap.rotation (Real.log r) m).1
  set q := (ContinuousLinearMap.rotation (Real.log r) m).2
  have h3 : ‖p‖ ≤ a := by
    rw [show (trajectory s r m).2.2 = r • p from rfl, norm_smul, Real.norm_of_nonneg hr.le] at hv
    exact le_of_mul_le_mul_left (hv.trans_eq (mul_comm a r)) hr
  have h4 : ‖q‖ ≤ (trajectoryConst s)⁻¹ * a + 3 * a := by
    have e : q = (trajectoryConst s * r ^ (2 * s + 1))⁻¹ • (trajectory s r m).2.1 +
        (2 * s + 1) • p := by
      rw [h2]; match_scalars <;> field_simp; ring
    rw [e]
    refine norm_add_le_of_le ?_ ?_ <;> rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    · exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by field_simp)
    · gcongr; linarith
  have h5 := norm_nonneg p
  have h6 := norm_nonneg q
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩ <;> refine (abs_le_of_sq_le_sq' ?_ (by nlinarith)).2
  all_goals nlinarith [sq_nonneg ‖m.1‖, sq_nonneg ‖m.2‖, mul_nonneg h5 h6,
    mul_self_le_mul_self (add_nonneg h5 h6) (add_le_add h3 h4)]

/-- The constant that compares the cylinders with the curves. -/
private theorem exists_scale_const (hs : 0 < s) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    (4 + (trajectoryConst s)⁻¹) * c ≤ 1 ∧ c ^ (2 * s) < (3 / 2) ^ (2 * s) - 1 ∧
      c ^ (2 * s) ≤ 2 ^ (2 * s) - (3 / 2) ^ (2 * s) := by
  have h1 : (1 : ℝ) < (3 / 2) ^ (2 * s) := Real.one_lt_rpow (by norm_num) (by positivity)
  have h2 : (3 / 2 : ℝ) ^ (2 * s) < 2 ^ (2 * s) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by positivity)
  have hκ := trajectoryConst_pos hs
  obtain ⟨c, h0, h3, h4⟩ := exists_rpow_mul_le one_pos (4 + (trajectoryConst s)⁻¹) one_pos
  obtain ⟨e, h5, h6, h7⟩ := exists_rpow_mul_le (by positivity : 0 < 2 * s) 2
    (lt_min (sub_pos.2 h1) (sub_pos.2 h2))
  have h8 := Real.rpow_pos_of_pos h5 (2 * s)
  have h9 : min c e ^ (2 * s) ≤ e ^ (2 * s) :=
    Real.rpow_le_rpow (by positivity) (min_le_right c e) (by positivity)
  rw [Real.rpow_one, mul_comm] at h4
  refine ⟨min c e, lt_min h0 h5, (min_le_left c e).trans h3, le_trans ?_ h4, ?_, ?_⟩
  · gcongr; exact min_le_left c e
  · linarith [min_le_left ((3 / 2 : ℝ) ^ (2 * s) - 1) (2 ^ (2 * s) - (3 / 2) ^ (2 * s))]
  · linarith [min_le_right ((3 / 2 : ℝ) ^ (2 * s) - 1) (2 ^ (2 * s) - (3 / 2) ^ (2 * s))]

/-- The times in the small cylinder around time `-(3ϱ/2)²ˢ` belong to scales in `(ϱ, 2ϱ]`. -/
private theorem neg_time_scaleMap_mem {c ϱ : ℝ} (hc : 0 < c)
    (h2 : c ^ (2 * s) < (3 / 2) ^ (2 * s) - 1)
    (h3 : c ^ (2 * s) ≤ 2 ^ (2 * s) - (3 / 2) ^ (2 * s)) (hϱ : 0 < ϱ) {y : Phase d} (hy : ‖y‖ ≤ 1) :
    -(scaleMap s ((-(3 / 2 * ϱ) ^ (2 * s), 0, 0) : Phase d) (c * ϱ) y).1 ∈
      Ioc (ϱ ^ (2 * s)) ((2 * ϱ) ^ (2 * s)) := by
  have hp := Real.rpow_pos_of_pos hϱ (2 * s)
  have hq := Real.rpow_pos_of_pos hc (2 * s)
  obtain ⟨h4, h5⟩ := abs_le.1 ((norm_fst_le y).trans hy)
  simp only [scaleMap, kmul]
  rw [Real.mul_rpow hc.le hϱ.le, Real.mul_rpow two_pos.le hϱ.le, Real.mul_rpow (by norm_num) hϱ.le,
    show -(-((3 / 2) ^ (2 * s) * ϱ ^ (2 * s)) + c ^ (2 * s) * ϱ ^ (2 * s) * y.1) =
      ((3 / 2) ^ (2 * s) - c ^ (2 * s) * y.1) * ϱ ^ (2 * s) by ring]
  exact ⟨lt_mul_of_one_lt_left hp (by nlinarith), by gcongr; nlinarith⟩

/-- Curves that end in a small cylinder around time `-(3ϱ/2)²ˢ` have scales in `(ϱ, 2ϱ]` and
parameters in the unit ball. -/
private theorem mem_of_trajectory_eq_scaleMap (hs : 0 < s) (hs1 : s < 1) {c ϱ r : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 1) (h1 : (4 + (trajectoryConst s)⁻¹) * c ≤ 1)
    (h2 : c ^ (2 * s) < (3 / 2) ^ (2 * s) - 1)
    (h3 : c ^ (2 * s) ≤ 2 ^ (2 * s) - (3 / 2) ^ (2 * s)) (hϱ : 0 < ϱ) (hr : 0 < r)
    {m : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} {y : Phase d} (hy : ‖y‖ ≤ 1)
    (h : trajectory s r m = scaleMap s (-(3 / 2 * ϱ) ^ (2 * s), 0, 0) (c * ϱ) y) :
    r ∈ Ioc ϱ (2 * ϱ) ∧ m ∈ closedBall 0 1 := by
  obtain ⟨-, y2, y3⟩ := norm_phase_le_iff.1 hy
  have hs2 : 0 < 2 * s := by positivity
  obtain ⟨h4, h5⟩ := neg_time_scaleMap_mem hc h2 h3 hϱ hy
  rw [← h, trajectory, neg_neg] at h4 h5
  have hr1 := (Real.rpow_lt_rpow_iff hϱ.le hr.le hs2).1 h4
  refine ⟨⟨hr1, (Real.rpow_le_rpow_iff hr.le (by positivity) hs2).1 h5⟩, mem_closedBall_zero_iff.2
    ((norm_le_of_norm_trajectory_le hs hs1 hr (a := c) ?_ ?_).trans h1)⟩ <;> rw [h] <;>
    simp only [scaleMap, kmul, smul_zero, add_zero, zero_add, norm_smul] <;>
    rw [Real.norm_of_nonneg (by positivity)]
  · have h6 : c ^ (2 * s + 1) ≤ c := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hc hc1 (by linarith : 1 ≤ 2 * s + 1)
    rw [Real.mul_rpow hc.le hϱ.le, add_comm 1, ← mul_one (c * _)]
    gcongr
  · rw [← mul_one (c * r)]
    gcongr

/-- At scales in `(ϱ, 2ϱ]` the Jacobian is bounded by a multiple of the weight on the unit ball. -/
private theorem exists_trajectoryJacobian_le (d : ℕ) (hs : 0 < s) : ∃ C : ℝ, 0 < C ∧ ∀ ϱ : ℝ,
    0 < ϱ → ∀ q ∈ Ioc ϱ (2 * ϱ) ×ˢ closedBall 0 1, trajectoryJacobian d s q.1 ≤
      ENNReal.ofReal (C * ϱ ^ (2 * s + 2 * d * (1 + s)) / ϱ) *
        ENNReal.ofReal (trajectoryWeight d q.2) := by
  have hκ := trajectoryConst_pos hs
  have ha := one_div_pos.2 ((trajectoryBump d).integral_pos (μ := volume))
  set a := 1 / ∫ m, trajectoryBump d m with ha'
  refine ⟨2 * s * trajectoryConst s ^ d * 2 ^ (2 * s + 2 * d * (1 + s)) / a, by positivity,
    fun ϱ hϱ q hq ↦ ?_⟩
  have hq0 : 0 < q.1 := hϱ.trans hq.1.1
  rw [← ENNReal.ofReal_mul (by positivity), trajectoryWeight, ContDiffBump.normed_def,
    (trajectoryBump d).one_of_mem_closedBall hq.2, ← ha', trajectoryJacobian]
  refine ENNReal.ofReal_le_ofReal ?_
  set E := 2 * s + 2 * d * (1 + s) with hE
  have hE0 : 0 < E := by positivity
  calc _ ≤ 2 * s * trajectoryConst s ^ d * ((2 * ϱ) ^ E / ϱ) := by
        rw [Real.rpow_sub_one hq0.ne']; gcongr; exacts [hq.1.2, hq.1.1.le]
    _ = _ := by rw [Real.mul_rpow zero_le_two hϱ.le]; field_simp

/-- Integrals over images of the unit ball under dilations. -/
private theorem setLIntegral_ball_comp_scaleMap (z : Phase d) {r : ℝ} (hr : 0 < r)
    (h : Phase d → ℝ≥0∞) : ∫⁻ y in ball 0 1, h (scaleMap s z r y) =
      ENNReal.ofReal (r ^ (-(2 * s + 2 * d * (1 + s)))) *
        ∫⁻ y in scaleMap s z r '' ball 0 1, h y := by
  have hm := (isHomeomorph_scaleMap (s := s) z hr).isClosedEmbedding.measurableEmbedding
  rw [← smul_eq_mul, ← lintegral_smul_measure, ← Measure.restrict_smul, ← map_scaleMap_volume z hr,
    hm.restrict_map, hm.injective.preimage_image, hm.lintegral_map]

/-- The integral over a set of negative times that is reached only by curves with scales in
`(ϱ, 2ϱ]` and parameters in the unit ball. -/
private theorem exists_setLIntegral_le_lintegral_trajectory (d : ℕ) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ϱ : ℝ) (h : Phase d → ℝ≥0∞) (S : Set (Phase d)), 0 < ϱ → Measurable h →
      MeasurableSet S → S ⊆ Iio 0 ×ˢ univ → (∀ r m, 0 < r → trajectory s r m ∈ S →
        r ∈ Ioc ϱ (2 * ϱ) ∧ m ∈ closedBall 0 1) →
      ∫⁻ y in S, h y ≤ ENNReal.ofReal (C * ϱ ^ (2 * s + 2 * d * (1 + s)) / ϱ) *
        ∫⁻ r in Ioc ϱ (2 * ϱ), ∫⁻ m,
          ENNReal.ofReal (trajectoryWeight d m) * h (trajectory s r m) := by
  obtain ⟨C, hC, hJ⟩ := exists_trajectoryJacobian_le d hs
  refine ⟨C, hC, fun ϱ h S hϱ hh hS hneg hpre ↦ ?_⟩
  have hw := measurable_trajectory (d := d) (s := s) hS
  have hψ := (contDiff_trajectoryWeight (d := d)).continuous.measurable
  have hm : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    ENNReal.ofReal (trajectoryWeight d q.2) * h (trajectory s q.1 q.2) := by fun_prop
  rw [← Measure.restrict_restrict_of_subset hneg,
    ← (measurePreserving_trajectory d hs).setLIntegral_comp_preimage hS hh,
    restrict_withDensity hw, Measure.restrict_restrict hw,
    lintegral_withDensity_eq_lintegral_mul _ measurable_trajectoryJacobian_fst (by fun_prop),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsub : (fun q : ℝ × _ ↦ trajectory s q.1 q.2) ⁻¹' S ∩ Ioi 0 ×ˢ univ ⊆
      Ioc ϱ (2 * ϱ) ×ˢ closedBall 0 1 := fun q hq ↦ hpre _ _ hq.2.1 hq.1
  refine (lintegral_mono_set hsub).trans ((setLIntegral_mono'
    (measurableSet_Ioc.prod measurableSet_closedBall) fun q hq ↦
      (mul_le_mul_left (hJ ϱ hϱ q hq) _).trans_eq (mul_assoc _ _ _)).trans
        ((lintegral_mono_set (Set.prod_mono_right (subset_univ _))).trans_eq ?_))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.volume_eq_prod,
    setLIntegral_prod _ hm.aemeasurable, Measure.restrict_univ,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- **Averages over cylinders are bounded by averages over the curves**, uniformly in the scale. -/
theorem exists_lintegral_scaleMap_le (d : ℕ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧ ∀ (ϱ : ℝ) (h : Phase d → ℝ≥0∞), 0 < ϱ → ϱ ≤ 1 →
      Measurable h →
      ∫⁻ y in ball 0 1, h (scaleMap s (-(3 / 2 * ϱ) ^ (2 * s), 0, 0) (c * ϱ) y) ≤
        ENNReal.ofReal (C / ϱ) * ∫⁻ r in Ioc ϱ (2 * ϱ), ∫⁻ m,
          ENNReal.ofReal (trajectoryWeight d m) * h (trajectory s r m) := by
  obtain ⟨c, hc, hc1, h1, h2, h3⟩ := exists_scale_const hs
  obtain ⟨k, hk, h4⟩ := exists_setLIntegral_le_lintegral_trajectory d hs
  refine ⟨c, c ^ (-(2 * s + 2 * d * (1 + s))) * k, hc, hc1, by positivity, fun ϱ h hϱ _ hh ↦ ?_⟩
  have hcϱ : 0 < c * ϱ := by positivity
  rw [setLIntegral_ball_comp_scaleMap _ hcϱ]
  refine (mul_le_mul_right (h4 ϱ h _ hϱ hh ((isHomeomorph_scaleMap _ hcϱ).isOpenMap _
    isOpen_ball).measurableSet ?_ ?_) _).trans_eq ?_
  · rintro _ ⟨y, hy, rfl⟩
    have := (neg_time_scaleMap_mem hc h2 h3 hϱ (mem_ball_zero_iff.1 hy).le).1
    exact ⟨neg_pos.1 ((Real.rpow_pos_of_pos hϱ _).trans this), mem_univ _⟩
  · rintro r m hr ⟨y, hy, he⟩
    exact mem_of_trajectory_eq_scaleMap hs hs1 hc hc1 h1 h2 h3 hϱ hr (mem_ball_zero_iff.1 hy).le
      he.symm
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hc.le hϱ.le,
      Real.rpow_neg hϱ.le]
    congr 2; field_simp

end EllipticRegularity.Kinetic.Nonlocal
