import PDEResLib.EllipticRegularity.Foundations.Geometry.Affine
import PDEResLib.EllipticRegularity.Kinetic.Trajectories.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Averages over trajectories gain integrability

The map `(σ, m) ↦ trajectory σ m` is a change of variables from `σ > 0` to `t < 0` with Jacobian
`4 (2/21)^d σ^{9d+3}`. On bounded sets of parameters the inverse of the Jacobian is in `L^s` for
some `s > 1`, so by Young's inequality averages over trajectories map `L²` to `L^p` with `p > 2`.
Away from the starting time the Jacobian is bounded.

## Main results

* `measurePreserving_trajectory`: the change of variables.
* `exists_eLpNorm_lintegral_trajectoryMeasure_le`: the gain of integrability.
* `exists_setLIntegral_le_lintegral_trajectory`: averages over trajectories dominate averages over
  sets at earlier times.
-/

open MeasureTheory Set Metric
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- The Jacobian `4 (2/21)^d σ^{9d+3}` of `(σ, m) ↦ trajectory σ m`. -/
def trajectoryJacobian (d : ℕ) (σ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (4 * (2 / 21) ^ d * σ ^ (9 * d + 3))

/-- The measure `4 (2/21)^d σ^{9d+3} dσ dm` on the set `(0, R] × B_M` of parameters. -/
abbrev parameterMeasure (d : ℕ) (R M : ℝ) :
    Measure (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (volume.restrict (Ioc 0 R ×ˢ closedBall 0 M)).withDensity fun q ↦ trajectoryJacobian d q.1

/-- The Jacobian is measurable as a function of all parameters. -/
theorem measurable_trajectoryJacobian_fst : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d) ↦ trajectoryJacobian d q.1 := by
  unfold trajectoryJacobian; fun_prop

/-- The trajectories are measurable as functions of all parameters. -/
theorem measurable_trajectory : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d) ↦ trajectory q.1 q.2 :=
  contDiff_trajectory.continuous.measurable

/-! ### The change of variables -/

/-- For fixed `σ > 0` the position and the velocity of `trajectory σ m` depend on `m` by a linear
change of variables with determinant `(2/21 σ⁹)^d`. -/
theorem lintegral_eq_mul_lintegral_trajectory_snd {σ : ℝ} (hσ : 0 < σ)
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y = ENNReal.ofReal ((2 / 21 * σ ^ 9) ^ d) * ∫⁻ m, g (trajectory σ m).2 := by
  have hm : Measurable fun m ↦ g (trajectory σ m).2 := by unfold trajectory; fun_prop
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hg.aemeasurable,
    lintegral_prod_symm _ hm.aemeasurable, show 2 / 21 * σ ^ 9 = 2 / 21 * σ ^ 7 * σ ^ 2 by ring,
    mul_pow (2 / 21 * σ ^ 7), ENNReal.ofReal_mul (by positivity), mul_assoc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [fun v ↦ lintegral_eq_comp_affine (fun x ↦ g (x, v)) (-(2 / 3 * σ ^ 4) • v)
    (by positivity : 0 < 2 / 21 * σ ^ 7)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap (by fun_prop)]
  refine congrArg _ (lintegral_congr fun b ↦ ?_)
  rw [lintegral_eq_comp_affine _ (σ ^ 3 • b) (pow_pos hσ 2)]
  refine congrArg _ (lintegral_congr fun a ↦ congrArg g (Prod.ext ?_ (add_comm _ _)))
  simp only [trajectory]
  module

/-- The substitution `t = -σ⁴` of the time. -/
private theorem setLIntegral_Iio_eq_comp_neg_pow (f : ℝ → ℝ≥0∞) :
    ∫⁻ t in Iio 0, f t = ∫⁻ σ in Ioi 0, ENNReal.ofReal (4 * σ ^ 3) * f (-σ ^ 4) := by
  have h : (fun σ : ℝ ↦ -σ ^ 4) '' Ioi 0 = Iio 0 := by
    refine Subset.antisymm (image_subset_iff.2 fun σ hσ ↦ by simpa using pow_pos hσ 4)
      fun t ht ↦ ⟨(-t) ^ (4 : ℝ)⁻¹, Real.rpow_pos_of_pos (neg_pos.2 ht) _, ?_⟩
    simpa using congrArg Neg.neg (Real.rpow_inv_natCast_pow (neg_pos.2 ht).le four_ne_zero)
  rw [← h, lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn measurableSet_Ioi
    (fun σ _ ↦ (hasDerivAt_pow 4 σ).fun_neg.hasDerivWithinAt)
    fun a ha b _ hab ↦ neg_le_neg (pow_le_pow_left₀ (le_of_lt ha) hab 4)]
  simp

/-- **Change of variables for the trajectories**: `(σ, m) ↦ trajectory σ m` maps the measure
`4 (2/21)^d σ^{9d+3} dσ dm` on `σ > 0` to the Lebesgue measure on `t < 0`. -/
theorem measurePreserving_trajectory (d : ℕ) :
    MeasurePreserving (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        trajectory q.1 q.2)
      ((volume.restrict (Ioi 0 ×ˢ univ)).withDensity fun q ↦ trajectoryJacobian d q.1)
      (volume.restrict (Iio (0 : ℝ) ×ˢ univ)) := by
  refine ⟨measurable_trajectory, Measure.ext_of_lintegral _ fun g hg ↦ ?_⟩
  have hgT := hg.comp (measurable_trajectory (d := d))
  rw [lintegral_map hg measurable_trajectory]
  refine (lintegral_withDensity_eq_lintegral_mul _ measurable_trajectoryJacobian_fst hgT).trans ?_
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hg.aemeasurable, setLIntegral_prod _
    (measurable_trajectoryJacobian_fst.mul hgT).aemeasurable, setLIntegral_Iio_eq_comp_neg_pow]
  refine setLIntegral_congr_fun measurableSet_Ioi fun σ (hσ : 0 < σ) ↦ ?_
  simp only [Measure.restrict_univ, Pi.mul_apply, trajectoryJacobian]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_eq_mul_lintegral_trajectory_snd hσ
    (g := fun y ↦ g (-σ ^ 4, y)) (by fun_prop), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show 4 * (2 / 21) ^ d * σ ^ (9 * d + 3) = 4 * σ ^ 3 * (2 / 21 * σ ^ 9) ^ d by ring]
  rfl

/-! ### The gain of integrability -/

/-- Composition with the trajectories does not increase the norms. -/
theorem eLpNorm_comp_trajectory_le (R M : ℝ) {h : Phase d → ℝ≥0∞} (hh : AEMeasurable h volume)
    (p : ℝ≥0∞) :
    eLpNorm (fun q ↦ h (trajectory q.1 q.2)) p (parameterMeasure d R M) ≤ eLpNorm h p volume := by
  refine (eLpNorm_mono_measure _ ?_).trans ((eLpNorm_comp_measurePreserving
    hh.aestronglyMeasurable.restrict (measurePreserving_trajectory d)).trans_le
      (eLpNorm_restrict_le _ _ _ _))
  rw [parameterMeasure, ← restrict_withDensity', ← restrict_withDensity']
  exact Measure.restrict_mono (prod_mono Ioc_subset_Ioi_self (subset_univ _)) le_rfl

/-- The power `J^{1-s}` of the Jacobian for `s = 1 + 1/(18d+6)`. -/
private theorem trajectoryJacobian_mul_inv_rpow {σ : ℝ} (hσ : 0 < σ) :
    trajectoryJacobian d σ * (trajectoryJacobian d σ)⁻¹ ^ (1 + 1 / (18 * d + 6) : ℝ) =
      ENNReal.ofReal ((4 * (2 / 21) ^ d) ^ (-(1 / (18 * d + 6)) : ℝ) * σ ^ (-(1 / 2) : ℝ)) := by
  have hA : 0 < 4 * (2 / 21) ^ d * σ ^ (9 * d + 3) := by positivity
  rw [trajectoryJacobian, ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_add, ENNReal.rpow_add _ _
    (ENNReal.ofReal_pos.2 hA).ne' ENNReal.ofReal_ne_top, ENNReal.rpow_neg_one,
    ENNReal.mul_inv_cancel_left (ENNReal.ofReal_pos.2 hA).ne' ENNReal.ofReal_ne_top,
    ENNReal.ofReal_rpow_of_pos hA, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast σ, ← Real.rpow_mul hσ.le]
  congr 3
  push_cast
  field_simp
  ring

/-- On bounded sets of parameters the inverse of the Jacobian is in `L^s`, `s = 1 + 1/(18d+6)`. -/
theorem eLpNorm_inv_trajectoryJacobian_lt_top (d : ℕ) (R M : ℝ) :
    eLpNorm (fun q ↦ (trajectoryJacobian d q.1)⁻¹) (ENNReal.ofReal (1 + 1 / (18 * d + 6)))
      (parameterMeasure d R M) < ∞ := by
  have hs : (0 : ℝ) < 1 + 1 / (18 * d + 6) := by positivity
  have hJ := (measurable_trajectoryJacobian_fst (d := d)).inv
  have hint : IntegrableOn (fun σ : ℝ ↦ (4 * (2 / 21) ^ d : ℝ) ^ (-(1 / (18 * d + 6)) : ℝ) *
      σ ^ (-(1 / 2) : ℝ)) (Ioc 0 R) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (by norm_num)).1.const_mul _
  refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simpa using hs)
    ENNReal.ofReal_ne_top hJ.aestronglyMeasurable).2 ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_trajectoryJacobian_fst
    (hJ.eNorm.pow_const _), ENNReal.toReal_ofReal hs.le]
  refine (setLIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_closedBall)
    fun q hq ↦ trajectoryJacobian_mul_inv_rpow hq.1.1).trans_lt ?_
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have := isFiniteMeasure_restrict.2 (measure_closedBall_lt_top (μ := volume) (r := M)
    (x := (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))).ne
  exact (hint.integrable.comp_fst _).lintegral_lt_top

/-- Averages over trajectories, written with the measure transported to the Lebesgue measure. -/
theorem lintegral_trajectoryMeasure_le (R M : ℝ) (g : Phase d → ℝ≥0∞) :
    ∫⁻ c, g c ∂trajectoryMeasure d R M ≤
      ∫⁻ q, (trajectoryJacobian d q.1)⁻¹ * g (trajectory q.1 q.2) ∂parameterMeasure d R M := by
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ measurable_trajectoryJacobian_fst
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (lintegral_map_le _ measurable_trajectory.aemeasurable).trans_eq (setLIntegral_congr_fun
    (measurableSet_Ioc.prod measurableSet_closedBall) fun q hq ↦ ?_)
  have hq0 : 0 < q.1 := hq.1.1
  exact (ENNReal.mul_inv_cancel_left (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top).symm

/-- Translates of a measurable function are jointly measurable. -/
theorem aemeasurable_comp_kmul {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    {f : α → Phase d} (hf : Measurable f) {h : Phase d → ℝ≥0∞} (hh : AEMeasurable h volume) :
    AEMeasurable (fun q : Phase d × α ↦ h (kmul q.1 (f q.2))) (volume.prod ν) :=
  hh.comp_quasiMeasurePreserving (.prod_of_left (isKernel_kmul.measurable.comp
    (measurable_fst.prodMk (hf.comp measurable_snd))).aemeasurable
      (.of_forall fun q ↦ (measurePreserving_kmul_right (f q)).quasiMeasurePreserving))

/-- **Gain of integrability for averages over trajectories.** -/
theorem exists_eLpNorm_lintegral_trajectoryMeasure_le (d : ℕ) :
    ∃ p : ℝ, 2 < p ∧ ∀ R M : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Phase d → ℝ≥0∞, AEMeasurable h volume →
      eLpNorm (fun z ↦ ∫⁻ c, h (kmul z c) ∂trajectoryMeasure d R M) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm h 2 volume := by
  have hs : (1 : ℝ) ≤ 1 + 1 / (18 * d + 6) := le_add_of_nonneg_right (by positivity)
  refine ⟨2 + 4 / (18 * d + 5), lt_add_of_pos_right _ (by positivity), fun R M ↦ ?_⟩
  obtain ⟨C, hC, -⟩ := ENNReal.lt_iff_exists_coe.1 (eLpNorm_inv_trajectoryJacobian_lt_top d R M)
  refine ⟨C, C.coe_nonneg, fun h hh ↦ ?_⟩
  rw [ENNReal.ofReal_coe_nnreal, ← hC]
  have : SFinite (trajectoryMeasure d R M) := inferInstanceAs (SFinite (Measure.map _ _))
  refine (eLpNorm_mono_eNorm
    (aemeasurable_comp_kmul measurable_id hh).lintegral_prod_right'.aestronglyMeasurable
      fun z ↦ lintegral_trajectoryMeasure_le R M _).trans
    (PDEResLib.eLpNorm_lintegral_mul_le_of_ae_eLpNorm_le (p := 2)
      measurable_trajectoryJacobian_fst.inv.aemeasurable
      (aemeasurable_comp_kmul measurable_trajectory hh) one_le_two (by simpa using hs) ?_
      (.of_forall fun z ↦ ?_) (.of_forall fun q ↦ ?_))
  · simpa using PDEResLib.inv_ofReal_add_inv_ofReal (q := 2 + 4 / (18 * d + 5)) two_pos
      (one_pos.trans_le hs) (by positivity) (by field_simp; ring)
  · have hz := measurePreserving_kmul_left z
    exact (eLpNorm_comp_trajectory_le R M (hh.comp_quasiMeasurePreserving
      hz.quasiMeasurePreserving) 2).trans_eq
        (eLpNorm_comp_measurePreserving hh.aestronglyMeasurable hz)
  · exact (eLpNorm_comp_measurePreserving hh.aestronglyMeasurable
      (measurePreserving_kmul_right _)).le

/-! ### The bound from below -/

/-- Parameters of trajectories with `σ ≥ 1` are bounded by the position and the velocity. -/
theorem norm_le_of_norm_trajectory_le {σ ρ : ℝ} (hσ : 1 ≤ σ)
    {m : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (hx : ‖(trajectory σ m).2.1‖ ≤ ρ)
    (hv : ‖(trajectory σ m).2.2‖ ≤ ρ) : ‖m‖ ≤ 35 / 2 * ρ := by
  have hρ := (norm_nonneg _).trans hv
  have key (k l : ℕ) {c : ℝ} (hc : |c| ≤ 7) : ‖(21 / 2 * (σ ^ k)⁻¹) • (trajectory σ m).2.1 +
      (c * (σ ^ l)⁻¹) • (trajectory σ m).2.2‖ ≤ 35 / 2 * ρ := by
    have h (j : ℕ) : ‖(σ ^ j)⁻¹‖ ≤ 1 := by
      simpa [abs_of_nonneg (zero_le_one.trans hσ)] using inv_le_one_of_one_le₀ (one_le_pow₀ hσ)
    have h' {a c : ℝ} (ha : |a| ≤ c) (j : ℕ) {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ ρ) :
        ‖(a * (σ ^ j)⁻¹) • y‖ ≤ c * 1 * ρ :=
      (norm_smul_le _ _).trans (mul_le_mul (norm_mul_le_of_le ha (h j)) hy (norm_nonneg _)
        (by linarith [abs_nonneg a]))
    linarith [norm_add_le_of_le (h' (abs_of_pos (by norm_num : (0 : ℝ) < 21 / 2)).le k hx)
      (h' hc l hv)]
  refine max_le (((norm_neg m.1).symm.trans (congrArg _ ?_)).trans_le
    (key 6 2 (c := 6) (by norm_num))) ((congrArg _ ?_).trans_le (key 7 3 (c := 7) (by norm_num)))
  all_goals
    simp only [trajectory]
    match_scalars <;> field_simp <;> ring

/-- Trajectories that end in `(-16, -1) × B_ρ × B_ρ` have `1 < σ ≤ 2` and bounded parameters. -/
private theorem preimage_trajectory_inter_subset (d : ℕ) (ρ : ℝ) :
    (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ trajectory q.1 q.2) ⁻¹'
        (Ioo (-16) (-1) ×ˢ closedBall 0 ρ ×ˢ closedBall 0 ρ) ∩ Ioi 0 ×ˢ univ ⊆
      Ioc 1 2 ×ˢ closedBall 0 (35 / 2 * |ρ| + 1) := by
  rintro ⟨σ, m⟩ ⟨⟨⟨h16, h1⟩, hx, hv⟩, hσ, -⟩
  have hσ1 : 1 < σ := lt_of_pow_lt_pow_left₀ 4 (le_of_lt hσ)
    ((one_pow 4).trans_lt (neg_lt_neg_iff.1 h1))
  have hσ2 : σ < 2 := lt_of_pow_lt_pow_left₀ 4 zero_le_two
    ((neg_lt_neg_iff.1 h16).trans_eq (by norm_num))
  have := norm_le_of_norm_trajectory_le hσ1.le (by simpa using hx) (by simpa using hv)
  exact ⟨⟨hσ1, hσ2.le⟩, by simpa using this.trans (by linarith [le_abs_self ρ])⟩

/-- **Averages over trajectories dominate averages over sets at earlier times**: the trajectories
with `1 < σ ≤ 2` and parameters in a large ball cover `(-16, -1) × B_ρ × B_ρ`. -/
theorem exists_setLIntegral_le_lintegral_trajectory (d : ℕ) (ρ : ℝ) :
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧ ∀ h : Phase d → ℝ≥0∞, Measurable h →
      ∫⁻ c in Ioo (-16) (-1) ×ˢ closedBall 0 ρ ×ˢ closedBall 0 ρ, h c ≤ ENNReal.ofReal C *
        ∫⁻ σ in Ioc (1 : ℝ) 2, ∫⁻ m in closedBall 0 M, h (trajectory σ m) := by
  refine ⟨35 / 2 * |ρ| + 1, 4 * (2 / 21) ^ d * 2 ^ (9 * d + 3), by positivity, by positivity,
    fun h hh ↦ ?_⟩
  have hhT : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      h (trajectory q.1 q.2) := hh.comp measurable_trajectory
  have hS : MeasurableSet (Ioo (-16 : ℝ) (-1) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ) := by measurability
  rw [← setLIntegral_prod (fun q ↦ h (trajectory q.1 q.2)) hhT.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← Measure.restrict_restrict_of_subset (prod_mono (Ioo_subset_Iio_self.trans
      (Iio_subset_Iio (by norm_num : (-1 : ℝ) ≤ 0))) (subset_univ _)),
    ← (measurePreserving_trajectory d).setLIntegral_comp_preimage hS hh,
    restrict_withDensity (measurable_trajectory hS),
    Measure.restrict_restrict (measurable_trajectory hS),
    lintegral_withDensity_eq_lintegral_mul _ measurable_trajectoryJacobian_fst hhT]
  refine (lintegral_mono_set (preimage_trajectory_inter_subset d ρ)).trans
    (setLIntegral_mono' (measurableSet_Ioc.prod measurableSet_closedBall) fun q hq ↦
      mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have := hq.1.1
  gcongr
  exact hq.1.2

end EllipticRegularity.Kinetic
