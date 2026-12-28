import PDE.Basics.Laplace.CalculusBasic
import PDE.Background.CalculusMeasureTheory.SphereSurfaceMeasure
import PDE.Background.CalculusMeasureTheory.GraphHausdorffMeasure.SurfaceIntegration
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Real Set MeasureTheory Metric Filter Function Pointwise InnerProductSpace RealInnerProductSpace
open GeneralizedGraphFull
open GeneralizedDivergenceStandalone
open scoped BigOperators Topology

lemma integral_sphere_change_vars (x₀ : E) (r : ℝ) (hr : 0 < r) (u : E → ℝ) :
    ∫ (x : E) in sphere x₀ r, u x ∂surfaceArea =
    r ^ 2 * ∫ (y : E) in sphere 0 1, u (x₀ + r • y) ∂surfaceArea := by
  let e_scale : E ≃ₜ E := Homeomorph.smulOfNeZero r hr.ne'
  let e_trans : E ≃ₜ E := Homeomorph.addRight x₀
  let e_affine : E ≃ₜ E := e_scale.trans e_trans

  have h_domain : e_affine ⁻¹' (sphere x₀ r) = sphere 0 1 := by
    ext y
    simp only [e_affine, e_scale, e_trans, mem_preimage, Homeomorph.trans_apply, Homeomorph.smulOfNeZero_apply, Homeomorph.coe_addRight, mem_sphere_iff_norm, add_sub_cancel_right, sub_zero]
    exact ⟨fun a ↦ mul_left_cancel₀ hr.ne' (by rw [mul_one]; rwa [norm_smul, Real.norm_of_nonneg hr.le] at a), fun a ↦ by rw [norm_smul, Real.norm_of_nonneg hr.le, a, mul_one]⟩

  have h_measure_scale : MeasureTheory.Measure.map e_affine surfaceArea = (ENNReal.ofReal ((r^2)⁻¹)) • surfaceArea := by
    have h_comp : MeasureTheory.Measure.map e_affine surfaceArea =
        MeasureTheory.Measure.map e_trans (MeasureTheory.Measure.map e_scale surfaceArea) :=
      (MeasureTheory.Measure.map_map (g := e_trans) (f := e_scale)
        e_trans.continuous.measurable e_scale.continuous.measurable).symm
    rw [h_comp]
    have h_map_scale : MeasureTheory.Measure.map e_scale surfaceArea = (ENNReal.ofReal ((r^2)⁻¹)) • surfaceArea := by
      ext s hs
      rw [MeasureTheory.Measure.map_apply e_scale.continuous.measurable hs, MeasureTheory.Measure.smul_apply]
      have h_preimage : e_scale ⁻¹' s = r⁻¹ • s := by
        ext w
        simp only [Set.mem_preimage, Set.mem_smul_set]
        constructor
        · intro hw
          exact ⟨r • w, hw, by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩
        · rintro ⟨v, hv, rfl⟩
          change r • (r⁻¹ • v) ∈ s
          rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
          exact hv
      rw [h_preimage, surfaceArea, MeasureTheory.Measure.euclideanHausdorffMeasure_smul₀ 2 (inv_ne_zero hr.ne') s]
      rw [ENNReal.smul_def, smul_eq_mul]
      congr 1
      rw [nnnorm_of_nonneg (inv_nonneg.mpr hr.le), ENNReal.ofReal_inv_of_pos (pow_pos hr 2),
        ENNReal.ofReal_pow hr.le, ENNReal.ofReal_eq_coe_nnreal hr.le]
      rw [ENNReal.inv_pow]
      rw [← ENNReal.coe_inv (fun h ↦ hr.ne' (by simpa using congrArg NNReal.toReal h))]
      congr 1
    have h_map_trans : MeasureTheory.Measure.map e_trans surfaceArea = surfaceArea := by
      unfold surfaceArea
      have h_surj : Function.Surjective (fun x : E ↦ x + x₀) := fun y ↦ ⟨y - x₀, sub_add_cancel y x₀⟩
      have h := (isometry_add_right x₀).map_euclideanHausdorffMeasure (d := 2)
      rw [Set.range_eq_univ.mpr h_surj, MeasureTheory.Measure.restrict_univ] at h
      exact h
    rw [h_map_scale, MeasureTheory.Measure.map_smul _ e_trans.continuous.measurable.aemeasurable,
      h_map_trans]

  have h_cov : ∫ (x : E) in sphere x₀ r, u x ∂(MeasureTheory.Measure.map e_affine surfaceArea) = ∫ (y : E) in e_affine ⁻¹' (sphere x₀ r), u (e_affine y) ∂surfaceArea := by
    rw [MeasureTheory.Measure.restrict_map e_affine.measurableEmbedding.measurable isClosed_sphere.measurableSet, e_affine.measurableEmbedding.integral_map]

  rw [h_measure_scale, h_domain, MeasureTheory.Measure.restrict_smul, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at h_cov
  rw [show (fun y ↦ u (e_affine y)) = (fun y ↦ u (x₀ + r • y)) by ext y; exact congrArg u (add_comm (r • y) x₀)] at h_cov
  rw [← h_cov, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), one_mul]

noncomputable def upperHemisphereGraph (m : ℕ) (r : ℝ) :
    GeneralizedGraphFull.EM m → ℝ :=
  fun z ↦ Real.sqrt (r ^ 2 - ‖z‖ ^ 2)

noncomputable def baseBall (m : ℕ) (r : ℝ) : Set (GeneralizedGraphFull.EM m) :=
  Metric.ball 0 r

lemma contDiffOn_upperHemisphereGraph (m : ℕ) (r : ℝ) (hr : 0 < r) :
    ContDiffOn ℝ 1 (upperHemisphereGraph m r) (baseBall m r) := by
  unfold upperHemisphereGraph baseBall
  apply ContDiffOn.sqrt
  · exact (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn
  · intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have : ‖x‖^2 < r^2 := sq_lt_sq.mpr (by rw [abs_norm, abs_of_pos hr]; exact hx)
    linarith

lemma jac_upperHemisphereGraph (m : ℕ) (r : ℝ) (z : GeneralizedGraphFull.EM m) (hz : z ∈ baseBall m r) :
    GeneralizedGraphFull.jac (upperHemisphereGraph m r) z = r / Real.sqrt (r^2 - ‖z‖^2) := by
  unfold GeneralizedGraphFull.jac upperHemisphereGraph
  have hz_norm : ‖z‖ < r := by
    rw [baseBall, Metric.mem_ball, dist_zero_right] at hz
    exact hz
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hz_norm

  have hz_sq_lt : ‖z‖^2 < r^2 := by
    have hz_nonneg : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith

  have hz_sub_pos : 0 < r^2 - ‖z‖^2 := sub_pos.mpr hz_sq_lt

  have h_fderiv_inner : fderiv ℝ (fun w ↦ r^2 - ‖w‖^2) z = -2 • (innerSL ℝ z) := by
    have h1 : DifferentiableAt ℝ (fun w ↦ r^2) z := differentiableAt_const _
    have h2 : DifferentiableAt ℝ (fun w ↦ ‖w‖^2) z := (hasStrictFDerivAt_norm_sq z).differentiableAt
    erw [fderiv_sub h1 h2, fderiv_const, (hasStrictFDerivAt_norm_sq z).hasFDerivAt.fderiv]
    ext v
    simp

  have h_fderiv_comp : fderiv ℝ (fun w ↦ Real.sqrt (r^2 - ‖w‖^2)) z = (1 / (2 * Real.sqrt (r^2 - ‖z‖^2))) • fderiv ℝ (fun w ↦ r^2 - ‖w‖^2) z := by
    have h1 : DifferentiableAt ℝ (fun w ↦ r^2) z := differentiableAt_const _
    have h2 : DifferentiableAt ℝ (fun w ↦ ‖w‖^2) z := (hasStrictFDerivAt_norm_sq z).differentiableAt
    have h_diff : DifferentiableAt ℝ (fun w ↦ r^2 - ‖w‖^2) z := DifferentiableAt.sub h1 h2
    exact fderiv_sqrt h_diff (ne_of_gt hz_sub_pos)

  have h_fderiv_eval : fderiv ℝ (fun w ↦ Real.sqrt (r^2 - ‖w‖^2)) z = -(1 / Real.sqrt (r^2 - ‖z‖^2)) • (innerSL ℝ z) := by
    rw [h_fderiv_comp, h_fderiv_inner]
    ext v
    simp [smul_eq_mul]
    ring

  have h_fderiv_norm : ‖fderiv ℝ (fun w ↦ Real.sqrt (r^2 - ‖w‖^2)) z‖ = ‖z‖ / Real.sqrt (r^2 - ‖z‖^2) := by
    rw [h_fderiv_eval, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hz_sub_pos))]
    have h_inner_norm : ‖innerSL ℝ z‖ = ‖z‖ := by
      exact innerSL_apply_norm ℝ z
    rw [h_inner_norm]
    ring

  have h_fderiv : ‖fderiv ℝ (fun w ↦ Real.sqrt (r^2 - ‖w‖^2)) z‖^2 = ‖z‖^2 / (r^2 - ‖z‖^2) := by
    rw [h_fderiv_norm]
    rw [div_pow]
    rw [Real.sq_sqrt hz_sub_pos.le]

  rw [h_fderiv]

  have h_algebra : 1 + ‖z‖^2 / (r^2 - ‖z‖^2) = r^2 / (r^2 - ‖z‖^2) := by
    calc
      1 + ‖z‖^2 / (r^2 - ‖z‖^2) = (r^2 - ‖z‖^2) / (r^2 - ‖z‖^2) + ‖z‖^2 / (r^2 - ‖z‖^2) := by
        rw [div_self (ne_of_gt hz_sub_pos)]
      _ = (r^2 - ‖z‖^2 + ‖z‖^2) / (r^2 - ‖z‖^2) := by
        rw [add_div]
      _ = r^2 / (r^2 - ‖z‖^2) := by
        congr 1
        ring

  rw [h_algebra]
  rw [Real.sqrt_div (sq_nonneg r)]
  rw [Real.sqrt_sq hr_pos.le]

lemma surface_integral_upperHemisphere (m : ℕ) (r : ℝ) (hr : 0 < r) (hm : 0 < m)
    {g : GeneralizedGraphFull.EN m → ENNReal} (hg : Measurable g) :
    ∫⁻ x in GeneralizedGraphFull.graph (upperHemisphereGraph m r) (baseBall m r), g x ∂μHE[m] =
    ∫⁻ z in baseBall m r, g (GeneralizedGraphFull.graphMap (upperHemisphereGraph m r) z) * ENNReal.ofReal (r / Real.sqrt (r^2 - ‖z‖^2)) ∂volume := by
  erw [GeneralizedGraph.surface_lintegral hm Metric.isOpen_ball (contDiffOn_upperHemisphereGraph m r hr) hg]
  apply setLIntegral_congr_fun Metric.isOpen_ball.measurableSet
  intro z hz
  simp_rw [jac_upperHemisphereGraph m r z hz]

lemma integral_height_change_variables (m : ℕ) (R : ℝ) (hR : 0 < R) (z : GeneralizedGraphFull.EM m)
    (hz : z ∈ baseBall m R) (f : ℝ → ENNReal) :
    ∫⁻ h in Set.Ioo 0 (Real.sqrt (R^2 - ‖z‖^2)), f h ∂volume =
    ∫⁻ r in Set.Ioo ‖z‖ R, f (Real.sqrt (r^2 - ‖z‖^2)) * ENNReal.ofReal (r / Real.sqrt (r^2 - ‖z‖^2)) ∂volume := by
  have hz_norm : ‖z‖ < R := by
    rw [baseBall, Metric.mem_ball, dist_zero_right] at hz
    exact hz

  have h_image : Set.image (fun r ↦ Real.sqrt (r^2 - ‖z‖^2)) (Set.Ioo ‖z‖ R) = Set.Ioo 0 (Real.sqrt (R^2 - ‖z‖^2)) := by
    ext a
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
      constructor
      · apply Real.sqrt_pos.mpr
        exact sub_pos.mpr (by nlinarith [hr1, norm_nonneg z])
      · apply Real.sqrt_lt_sqrt
        · exact sub_nonneg.mpr (by nlinarith [hr1, norm_nonneg z])
        · have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hr1
          exact sub_lt_sub_right (by nlinarith [hr2, hr_pos]) _
    · rintro ⟨ha1, ha2⟩
      use Real.sqrt (a^2 + ‖z‖^2)
      have ha_pos : 0 ≤ a^2 + ‖z‖^2 := by positivity
      have hB : 0 ≤ R^2 - ‖z‖^2 := sub_nonneg.mpr (by nlinarith [hz_norm, norm_nonneg z])
      constructor
      · constructor
        · have h_z_nonneg : 0 ≤ ‖z‖ := norm_nonneg z
          have : ‖z‖^2 < a^2 + ‖z‖^2 := by nlinarith [ha1, h_z_nonneg]
          exact (Real.lt_sqrt h_z_nonneg).mpr this
        · have ha1_pos : 0 < a := ha1
          have ha2_sq : a^2 < (Real.sqrt (R^2 - ‖z‖^2))^2 := by nlinarith [ha1_pos, ha2]
          rw [Real.sq_sqrt hB] at ha2_sq
          have h_sum_lt : a^2 + ‖z‖^2 < R^2 := by nlinarith [ha2_sq]
          have h_sqrt_lt : Real.sqrt (a^2 + ‖z‖^2) < Real.sqrt (R^2) := Real.sqrt_lt_sqrt ha_pos h_sum_lt
          rw [Real.sqrt_sq hR.le] at h_sqrt_lt
          exact h_sqrt_lt
      · have : (Real.sqrt (a^2 + ‖z‖^2))^2 - ‖z‖^2 = a^2 := by
          rw [Real.sq_sqrt ha_pos]
          ring
        rw [this]
        exact Real.sqrt_sq ha1.le

  have h_inj : Set.InjOn (fun r ↦ Real.sqrt (r^2 - ‖z‖^2)) (Set.Ioo ‖z‖ R) := by
    intro x hx y hy hxy
    have hx_pos : 0 ≤ x^2 - ‖z‖^2 := sub_nonneg.mpr (by nlinarith [hx.1, norm_nonneg z])
    have hy_pos : 0 ≤ y^2 - ‖z‖^2 := sub_nonneg.mpr (by nlinarith [hy.1, norm_nonneg z])
    have h1 : x^2 - ‖z‖^2 = y^2 - ‖z‖^2 := by
      apply_fun (fun a ↦ a^2) at hxy
      rw [Real.sq_sqrt hx_pos, Real.sq_sqrt hy_pos] at hxy
      exact hxy
    have h2 : x^2 = y^2 := by linarith
    have hx_pos' : 0 ≤ x := le_trans (norm_nonneg z) (le_of_lt hx.1)
    have hy_pos' : 0 ≤ y := le_trans (norm_nonneg z) (le_of_lt hy.1)
    apply_fun Real.sqrt at h2
    rw [Real.sqrt_sq hx_pos', Real.sqrt_sq hy_pos'] at h2
    exact h2

  have h_deriv_eq : ∀ r ∈ Set.Ioo ‖z‖ R, HasDerivAt (fun x ↦ Real.sqrt (x^2 - ‖z‖^2)) (r / Real.sqrt (r^2 - ‖z‖^2)) r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hr.1
    have h_sub_pos : 0 < r^2 - ‖z‖^2 := sub_pos.mpr (by nlinarith [hr.1, norm_nonneg z])
    have h_diff : DifferentiableAt ℝ (fun x ↦ x^2 - ‖z‖^2) r := (differentiableAt_id.pow 2).sub (differentiableAt_const _)
    have h_diff_sqrt : DifferentiableAt ℝ (fun x ↦ Real.sqrt (x^2 - ‖z‖^2)) r := DifferentiableAt.sqrt h_diff (ne_of_gt h_sub_pos)
    have hd := h_diff_sqrt.hasDerivAt
    have hd_val : deriv (fun x ↦ Real.sqrt (x^2 - ‖z‖^2)) r = r / Real.sqrt (r^2 - ‖z‖^2) := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x^2 - ‖z‖^2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).sub_const (‖z‖^2)
      rw [(h1.sqrt (ne_of_gt h_sub_pos)).deriv, mul_div_mul_left _ _ two_ne_zero]
    rwa [hd_val] at hd

  have h_deriv_pos : ∀ r ∈ Set.Ioo ‖z‖ R, 0 ≤ r / Real.sqrt (r^2 - ‖z‖^2) := by
    intro r hr
    have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hr.1
    exact div_nonneg hr_pos.le (Real.sqrt_nonneg _)

  have h_meas_g : Measurable (fun r ↦ Real.sqrt (r^2 - ‖z‖^2)) := by
    apply Continuous.measurable
    exact continuous_sqrt.comp (continuous_id.pow 2 |>.sub continuous_const)

  have h_meas_deriv : Measurable (fun r ↦ r / Real.sqrt (r^2 - ‖z‖^2)) := by
    exact Measurable.div measurable_id h_meas_g

  have h_subst : ∫⁻ h in Set.Ioo 0 (Real.sqrt (R^2 - ‖z‖^2)), f h ∂volume = ∫⁻ r in Set.Ioo ‖z‖ R, f (Real.sqrt (r^2 - ‖z‖^2)) * ENNReal.ofReal (r / Real.sqrt (r^2 - ‖z‖^2)) ∂volume := by
    rw [← h_image]
    have h_mono : MonotoneOn (fun r ↦ Real.sqrt (r^2 - ‖z‖^2)) (Set.Ioo ‖z‖ R) := by
      intro x hx y hy hxy
      apply Real.sqrt_le_sqrt
      have h1 : 0 ≤ ‖z‖ := norm_nonneg z
      have h2 : ‖z‖ < x := hx.1
      nlinarith
    have h_int := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo (fun r hr ↦ (h_deriv_eq r hr).hasDerivWithinAt) h_mono f
    rw [h_int]
    apply lintegral_congr
    intro r
    exact mul_comm _ _

  exact h_subst

lemma lintegral_comp_ofLp (m : ℕ) (g : GeneralizedGraphFull.EM m × ℝ → ENNReal) :
    ∫⁻ x : GeneralizedGraphFull.EN m, g (WithLp.ofLp x) ∂volume = ∫⁻ p : GeneralizedGraphFull.EM m × ℝ, g p ∂volume := by
  let e : GeneralizedGraphFull.EN m ≃ᵐ GeneralizedGraphFull.EM m × ℝ := {
    toFun        := WithLp.ofLp
    invFun       := WithLp.toLp 2
    left_inv     := WithLp.toLp_ofLp 2
    right_inv    := WithLp.ofLp_toLp 2
    measurable_toFun  :=
      (WithLp.volume_preserving_ofLp (GeneralizedGraphFull.EM m) ℝ).measurable
    measurable_invFun :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GeneralizedGraphFull.EM m) ℝ).continuous_invFun.measurable
  }
  have h_map_eq : Measure.map e volume = volume :=
    (WithLp.volume_preserving_ofLp (GeneralizedGraphFull.EM m) ℝ).map_eq
  calc ∫⁻ x : GeneralizedGraphFull.EN m, g (WithLp.ofLp x) ∂volume
      = ∫⁻ x, g (e x) ∂volume := rfl
    _ = ∫⁻ p, g p ∂Measure.map e volume := (MeasureTheory.lintegral_map_equiv g e).symm
    _ = ∫⁻ p, g p ∂volume := by rw [h_map_eq]

lemma integral_upperHalfBall_fubini_1 (m : ℕ) (R : ℝ) (hR : 0 < R)
    {f : GeneralizedGraphFull.EN m → ENNReal} (hf : Measurable f) :
    ∫⁻ x in (Metric.ball (0 : GeneralizedGraphFull.EN m) R) ∩ {x | 0 < (WithLp.ofLp x).2}, f x ∂volume =
    ∫⁻ z in baseBall m R, ∫⁻ h in Set.Ioo 0 (Real.sqrt (R^2 - ‖z‖^2)), f (WithLp.toLp 2 (z, h)) ∂volume ∂volume := by
  have h_decomp : (Metric.ball (0 : GeneralizedGraphFull.EN m) R) ∩ {x | 0 < (WithLp.ofLp x).2} =
    {x | (WithLp.ofLp x).1 ∈ baseBall m R ∧ (WithLp.ofLp x).2 ∈ Set.Ioo 0 (Real.sqrt (R^2 - ‖(WithLp.ofLp x).1‖^2))} := by
    ext x
    simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq, Set.mem_Ioo, baseBall]
    have h_norm' : ‖x‖^2 = ‖(WithLp.ofLp x).1‖^2 + ((WithLp.ofLp x).2)^2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2 x]
      have eq1 : ‖x.fst‖ = ‖(WithLp.ofLp x).1‖ := rfl
      have eq2 : ‖x.snd‖^2 = ((WithLp.ofLp x).2)^2 := by
        have h_snd : ‖x.snd‖ = ‖(WithLp.ofLp x).2‖ := rfl
        rw [h_snd]
        simp only [Real.norm_eq_abs, sq_abs]
      rw [eq1, eq2]
    constructor
    · rintro ⟨h1, h2⟩
      have h1_sq : ‖x‖^2 < R^2 := by
        have H1 : 0 ≤ ‖x‖ := norm_nonneg x
        nlinarith [h1, hR, H1]
      rw [h_norm'] at h1_sq
      constructor
      · have H_pos : 0 ≤ ‖(WithLp.ofLp x).1‖ := norm_nonneg _
        have H_pos2 : 0 ≤ ((WithLp.ofLp x).2)^2 := sq_nonneg _
        have : ‖(WithLp.ofLp x).1‖^2 < R^2 := by nlinarith [h1_sq, H_pos2]
        have h_sqrt : Real.sqrt (‖(WithLp.ofLp x).1‖^2) < Real.sqrt (R^2) := Real.sqrt_lt_sqrt (sq_nonneg _) this
        rw [Real.sqrt_sq H_pos, Real.sqrt_sq hR.le] at h_sqrt
        exact h_sqrt
      · constructor
        · exact h2
        · apply (Real.lt_sqrt (le_of_lt h2)).mpr
          nlinarith [h1_sq]
    · rintro ⟨_, h2, h3⟩
      constructor
      · have h3_sq : ((WithLp.ofLp x).2)^2 < R^2 - ‖(WithLp.ofLp x).1‖^2 := (Real.lt_sqrt (le_of_lt h2)).mp h3
        have : ‖x‖^2 < R^2 := by
          rw [h_norm']
          nlinarith [h3_sq]
        have h_sqrt : Real.sqrt (‖x‖^2) < Real.sqrt (R^2) := Real.sqrt_lt_sqrt (sq_nonneg _) this
        rw [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq hR.le] at h_sqrt
        exact h_sqrt
      · exact h2

  rw [h_decomp]

  let g : GeneralizedGraphFull.EM m × ℝ → ENNReal := fun p ↦
    {p | p.1 ∈ baseBall m R ∧ p.2 ∈ Set.Ioo 0 (Real.sqrt (R^2 - ‖p.1‖^2))}.indicator (fun p ↦ f (WithLp.toLp 2 p)) p

  have h_eq : ∫⁻ x in {x | (WithLp.ofLp x).1 ∈ baseBall m R ∧ (WithLp.ofLp x).2 ∈ Set.Ioo 0 (Real.sqrt (R^2 - ‖(WithLp.ofLp x).1‖^2))}, f x ∂volume =
    ∫⁻ p : GeneralizedGraphFull.EM m × ℝ, g p ∂(Measure.prod volume volume) := by
    have h_vol_eq : (Measure.prod volume volume : Measure (GeneralizedGraphFull.EM m × ℝ)) = volume := rfl
    rw [h_vol_eq]

    have h_meas_S : MeasurableSet {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R ∧ p.2 ∈ Set.Ioo 0 (Real.sqrt (R^2 - ‖p.1‖^2))} := by
      have h1 : MeasurableSet {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R} :=
        measurable_fst Metric.isOpen_ball.measurableSet
      have h2 : MeasurableSet {p : GeneralizedGraphFull.EM m × ℝ | 0 < p.2} :=
        isOpen_lt continuous_const continuous_snd |>.measurableSet
      have h_sub : Continuous (fun p : GeneralizedGraphFull.EM m × ℝ ↦ R^2 - ‖p.1‖^2) :=
        continuous_const.sub ((continuous_norm.comp continuous_fst).pow 2)
      have h3 : MeasurableSet {p : GeneralizedGraphFull.EM m × ℝ | p.2 < Real.sqrt (R^2 - ‖p.1‖^2)} :=
        isOpen_lt continuous_snd (Real.continuous_sqrt.comp h_sub) |>.measurableSet
      have h_eq_set : {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R ∧ p.2 ∈ Set.Ioo 0 (Real.sqrt (R^2 - ‖p.1‖^2))} = {p | p.1 ∈ baseBall m R} ∩ ({p | 0 < p.2} ∩ {p | p.2 < Real.sqrt (R^2 - ‖p.1‖^2)}) := by
        ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo]
      rw [h_eq_set]
      exact h1.inter (h2.inter h3)

    have h_meas_LHS : MeasurableSet {x : GeneralizedGraphFull.EN m | (WithLp.ofLp x).1 ∈ baseBall m R ∧ (WithLp.ofLp x).2 ∈ Set.Ioo 0 (Real.sqrt (R^2 - ‖(WithLp.ofLp x).1‖^2))} := by
      exact WithLp.measurable_ofLp 2 (GeneralizedGraphFull.EM m × ℝ) h_meas_S

    rw [← lintegral_indicator h_meas_LHS]
    rw [← lintegral_comp_ofLp m g]
    dsimp [g]
    rfl

  rw [h_eq]

  have h_meas : MeasurableSet {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R ∧ p.2 ∈ Set.Ioo 0 (Real.sqrt (R^2 - ‖p.1‖^2))} := by
    have h1 : MeasurableSet {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R} :=
      measurable_fst Metric.isOpen_ball.measurableSet
    have h2 : MeasurableSet {p : GeneralizedGraphFull.EM m × ℝ | 0 < p.2} :=
      isOpen_lt continuous_const continuous_snd |>.measurableSet
    have h_sub : Continuous (fun p : GeneralizedGraphFull.EM m × ℝ ↦ R^2 - ‖p.1‖^2) :=
      continuous_const.sub ((continuous_norm.comp continuous_fst).pow 2)
    have h3 : MeasurableSet {p : GeneralizedGraphFull.EM m × ℝ | p.2 < Real.sqrt (R^2 - ‖p.1‖^2)} :=
      isOpen_lt continuous_snd (Real.continuous_sqrt.comp h_sub) |>.measurableSet
    have h_eq_set : {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R ∧ p.2 ∈ Set.Ioo 0 (Real.sqrt (R^2 - ‖p.1‖^2))} = {p | p.1 ∈ baseBall m R} ∩ ({p | 0 < p.2} ∩ {p | p.2 < Real.sqrt (R^2 - ‖p.1‖^2)}) := by
      ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo]
    rw [h_eq_set]
    exact h1.inter (h2.inter h3)

  have h_aemeas : AEMeasurable g (Measure.prod volume volume) := by
    apply Measurable.aemeasurable
    have h_toLp : Measurable (fun p : GeneralizedGraphFull.EM m × ℝ ↦ WithLp.toLp 2 p) :=
      WithLp.measurable_toLp 2 (GeneralizedGraphFull.EM m × ℝ)
    have h_f_comp : Measurable (fun p : GeneralizedGraphFull.EM m × ℝ ↦ f (WithLp.toLp 2 p)) :=
      hf.comp h_toLp
    exact h_f_comp.indicator h_meas

  rw [lintegral_prod g h_aemeas]

  have h_base_meas : MeasurableSet (baseBall m R) := Metric.isOpen_ball.measurableSet
  rw [← lintegral_indicator h_base_meas]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ baseBall m R
  · rw [Set.indicator_of_mem hz]
    have h_meas_inner : MeasurableSet (Set.Ioo 0 (Real.sqrt (R^2 - ‖z‖^2))) := measurableSet_Ioo
    rw [← lintegral_indicator h_meas_inner]
    apply lintegral_congr
    intro h
    by_cases hh : h ∈ Set.Ioo 0 (Real.sqrt (R^2 - ‖z‖^2))
    · have h_in : (z, h) ∈ {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R ∧ p.2 ∈ Set.Ioo 0 (Real.sqrt (R^2 - ‖p.1‖^2))} := ⟨hz, hh⟩
      change {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R ∧ p.2 ∈ Set.Ioo 0 (Real.sqrt (R^2 - ‖p.1‖^2))}.indicator (fun p ↦ f (WithLp.toLp 2 p)) (z, h) = _
      rw [Set.indicator_of_mem h_in, Set.indicator_of_mem hh]
    · have h_not_in : (z, h) ∉ {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R ∧ p.2 ∈ Set.Ioo 0 (Real.sqrt (R^2 - ‖p.1‖^2))} := fun h_mem ↦ hh h_mem.2
      change {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R ∧ p.2 ∈ Set.Ioo 0 (Real.sqrt (R^2 - ‖p.1‖^2))}.indicator (fun p ↦ f (WithLp.toLp 2 p)) (z, h) = _
      rw [Set.indicator_of_notMem h_not_in, Set.indicator_of_notMem hh]
  · rw [Set.indicator_of_notMem hz]
    have h_zero_int : ∫⁻ h, g (z, h) ∂volume = 0 := by
      have h_zero_fun : (fun h ↦ g (z, h)) = 0 := by
        ext h
        change {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R ∧ p.2 ∈ Set.Ioo 0 (Real.sqrt (R^2 - ‖p.1‖^2))}.indicator (fun p ↦ f (WithLp.toLp 2 p)) (z, h) = 0
        refine Set.indicator_of_notMem (s := {p | _ ∧ _}) ?_ _
        exact fun h_mem ↦ hz h_mem.1
      rw [h_zero_fun]
      exact lintegral_zero
    exact h_zero_int

lemma integral_upperHalfBall_fubini_swap_aemeas (m : ℕ) (R : ℝ)
    {f : GeneralizedGraphFull.EN m → ENNReal} (hf : Measurable f) :
    AEMeasurable (uncurry fun (z : GeneralizedGraphFull.EM m) (r : ℝ) ↦
      {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R ∧ p.2 ∈ Set.Ioo ‖p.1‖ R}.indicator
      (fun p ↦ f (WithLp.toLp 2 (p.1, Real.sqrt (p.2^2 - ‖p.1‖^2))) * ENNReal.ofReal (p.2 / Real.sqrt (p.2^2 - ‖p.1‖^2)))
      (z, r)) (Measure.prod volume volume) := by

  have h_eq : (uncurry fun (z : GeneralizedGraphFull.EM m) (r : ℝ) ↦
      {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R ∧ p.2 ∈ Set.Ioo ‖p.1‖ R}.indicator
      (fun p ↦ f (WithLp.toLp 2 (p.1, Real.sqrt (p.2^2 - ‖p.1‖^2))) * ENNReal.ofReal (p.2 / Real.sqrt (p.2^2 - ‖p.1‖^2)))
      (z, r)) =
    {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R ∧ p.2 ∈ Set.Ioo ‖p.1‖ R}.indicator
      (fun p ↦ f (WithLp.toLp 2 (p.1, Real.sqrt (p.2^2 - ‖p.1‖^2))) * ENNReal.ofReal (p.2 / Real.sqrt (p.2^2 - ‖p.1‖^2))) := by
    ext ⟨z, r⟩
    rfl

  rw [h_eq]

  apply Measurable.aemeasurable

  have h_set : MeasurableSet {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R ∧ p.2 ∈ Set.Ioo ‖p.1‖ R} := by
    have h1 : MeasurableSet {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R} :=
      measurable_fst Metric.isOpen_ball.measurableSet
    have h2 : MeasurableSet {p : GeneralizedGraphFull.EM m × ℝ | ‖p.1‖ < p.2} :=
      isOpen_lt (continuous_norm.comp continuous_fst) continuous_snd |>.measurableSet
    have h3 : MeasurableSet {p : GeneralizedGraphFull.EM m × ℝ | p.2 < R} :=
      isOpen_lt continuous_snd continuous_const |>.measurableSet
    have h_Ioo : {p : GeneralizedGraphFull.EM m × ℝ | p.2 ∈ Set.Ioo ‖p.1‖ R} = {p | ‖p.1‖ < p.2} ∩ {p | p.2 < R} := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_Ioo]; exact Iff.rfl
    have h_snd_cond : MeasurableSet {p : GeneralizedGraphFull.EM m × ℝ | p.2 ∈ Set.Ioo ‖p.1‖ R} := by
      rw [h_Ioo]
      exact h2.inter h3
    exact h1.inter h_snd_cond

  apply Measurable.indicator _ h_set

  apply Measurable.mul
  · have h_sub : Continuous (fun p : GeneralizedGraphFull.EM m × ℝ ↦ p.2^2 - ‖p.1‖^2) :=
      (continuous_snd.pow 2).sub ((continuous_norm.comp continuous_fst).pow 2)
    have h_prod : Continuous (fun p : GeneralizedGraphFull.EM m × ℝ ↦ (p.1, Real.sqrt (p.2^2 - ‖p.1‖^2))) :=
      Continuous.prodMk continuous_fst (Real.continuous_sqrt.comp h_sub)
    have h_toLp : Continuous (WithLp.toLp 2 : GeneralizedGraphFull.EM m × ℝ → WithLp 2 (GeneralizedGraphFull.EM m × ℝ)) :=
      WithLp.prod_continuous_toLp 2 (GeneralizedGraphFull.EM m) ℝ
    have h_inner : Continuous (fun p : GeneralizedGraphFull.EM m × ℝ ↦ WithLp.toLp 2 (p.1, Real.sqrt (p.2^2 - ‖p.1‖^2))) :=
      h_toLp.comp h_prod
    exact hf.comp h_inner.measurable
  · apply ENNReal.continuous_ofReal.measurable.comp
    have h_sub : Continuous (fun p : GeneralizedGraphFull.EM m × ℝ ↦ p.2^2 - ‖p.1‖^2) :=
      (continuous_snd.pow 2).sub ((continuous_norm.comp continuous_fst).pow 2)
    exact continuous_snd.measurable.div (Real.continuous_sqrt.comp h_sub).measurable

lemma integral_upperHalfBall_fubini_swap (m : ℕ) (R : ℝ)
    {f : GeneralizedGraphFull.EN m → ENNReal} (hf : Measurable f) :
    ∫⁻ z in baseBall m R, ∫⁻ r in Set.Ioo ‖z‖ R, f (WithLp.toLp 2 (z, Real.sqrt (r^2 - ‖z‖^2))) * ENNReal.ofReal (r / Real.sqrt (r^2 - ‖z‖^2)) ∂volume ∂volume =
    ∫⁻ r in Set.Ioo 0 R, ∫⁻ z in baseBall m r, f (WithLp.toLp 2 (z, Real.sqrt (r^2 - ‖z‖^2))) * ENNReal.ofReal (r / Real.sqrt (r^2 - ‖z‖^2)) ∂volume ∂volume := by
  let G := fun (p : GeneralizedGraphFull.EM m × ℝ) ↦
    f (WithLp.toLp 2 (p.1, Real.sqrt (p.2^2 - ‖p.1‖^2))) * ENNReal.ofReal (p.2 / Real.sqrt (p.2^2 - ‖p.1‖^2))

  have h_LHS : ∫⁻ z in baseBall m R, ∫⁻ r in Set.Ioo ‖z‖ R, G (z, r) ∂volume ∂volume =
    ∫⁻ z, ∫⁻ r, {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R ∧ p.2 ∈ Set.Ioo ‖p.1‖ R}.indicator G (z, r) ∂volume ∂volume := by
    have h_meas_base : MeasurableSet (baseBall m R) := Metric.isOpen_ball.measurableSet
    rw [← lintegral_indicator h_meas_base]
    apply lintegral_congr; intro z
    by_cases hz : z ∈ baseBall m R
    · rw [Set.indicator_of_mem hz]
      have h_meas_Ioo : MeasurableSet (Set.Ioo ‖z‖ R) := measurableSet_Ioo
      rw [← lintegral_indicator h_meas_Ioo]
      apply lintegral_congr; intro r
      by_cases hr : r ∈ Set.Ioo ‖z‖ R
      · have h_in : (z, r) ∈ {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R ∧ p.2 ∈ Set.Ioo ‖p.1‖ R} := ⟨hz, hr⟩
        rw [Set.indicator_of_mem hr, Set.indicator_of_mem h_in]
      · have h_not_in : (z, r) ∉ {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R ∧ p.2 ∈ Set.Ioo ‖p.1‖ R} := fun h_mem ↦ hr h_mem.2
        rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem h_not_in]
    · rw [Set.indicator_of_notMem hz]
      have h_zero_int : ∫⁻ r, {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R ∧ p.2 ∈ Set.Ioo ‖p.1‖ R}.indicator G (z, r) ∂volume = 0 := by
        have h_zero_fun : (fun r ↦ {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R ∧ p.2 ∈ Set.Ioo ‖p.1‖ R}.indicator G (z, r)) = 0 := by
          ext r
          refine Set.indicator_of_notMem (s := {p | _ ∧ _}) ?_ _
          exact fun h_mem ↦ hz h_mem.1
        rw [h_zero_fun]
        exact lintegral_zero
      exact h_zero_int.symm

  have h_RHS : ∫⁻ r in Set.Ioo 0 R, ∫⁻ z in baseBall m r, G (z, r) ∂volume ∂volume =
    ∫⁻ r, ∫⁻ z, {p : GeneralizedGraphFull.EM m × ℝ | p.2 ∈ Set.Ioo 0 R ∧ p.1 ∈ baseBall m p.2}.indicator G (z, r) ∂volume ∂volume := by
    have h_meas_Ioo : MeasurableSet (Set.Ioo 0 R) := measurableSet_Ioo
    rw [← lintegral_indicator h_meas_Ioo]
    apply lintegral_congr; intro r
    by_cases hr : r ∈ Set.Ioo 0 R
    · rw [Set.indicator_of_mem hr]
      have h_meas_base : MeasurableSet (baseBall m r) := Metric.isOpen_ball.measurableSet
      rw [← lintegral_indicator h_meas_base]
      apply lintegral_congr; intro z
      by_cases hz : z ∈ baseBall m r
      · have h_in : (z, r) ∈ {p : GeneralizedGraphFull.EM m × ℝ | p.2 ∈ Set.Ioo 0 R ∧ p.1 ∈ baseBall m p.2} := ⟨hr, hz⟩
        rw [Set.indicator_of_mem hz, Set.indicator_of_mem h_in]
      · have h_not_in : (z, r) ∉ {p : GeneralizedGraphFull.EM m × ℝ | p.2 ∈ Set.Ioo 0 R ∧ p.1 ∈ baseBall m p.2} := fun h_mem ↦ hz h_mem.2
        rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem h_not_in]
    · rw [Set.indicator_of_notMem hr]
      have h_zero_int : ∫⁻ z, {p : GeneralizedGraphFull.EM m × ℝ | p.2 ∈ Set.Ioo 0 R ∧ p.1 ∈ baseBall m p.2}.indicator G (z, r) ∂volume = 0 := by
        have h_zero_fun : (fun z ↦ {p : GeneralizedGraphFull.EM m × ℝ | p.2 ∈ Set.Ioo 0 R ∧ p.1 ∈ baseBall m p.2}.indicator G (z, r)) = 0 := by
          ext z
          refine Set.indicator_of_notMem (s := {p | _ ∧ _}) ?_ _
          exact fun h_mem ↦ hr h_mem.1
        rw [h_zero_fun]
        exact lintegral_zero
      exact h_zero_int.symm

  rw [h_LHS, h_RHS]

  have h_swap_eq := lintegral_lintegral_swap (f := fun z r ↦ {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R ∧ p.2 ∈ Set.Ioo ‖p.1‖ R}.indicator G (z, r)) (integral_upperHalfBall_fubini_swap_aemeas m R hf)

  rw [h_swap_eq]
  apply lintegral_congr; intro r
  apply lintegral_congr; intro z

  have h_set_eq : z ∈ baseBall m R ∧ r ∈ Set.Ioo ‖z‖ R ↔ r ∈ Set.Ioo 0 R ∧ z ∈ baseBall m r := by
    simp only [Metric.mem_ball, dist_zero_right, baseBall, Set.mem_Ioo]
    constructor
    · rintro ⟨hz, hr1, hr2⟩
      exact ⟨⟨lt_of_le_of_lt (norm_nonneg z) hr1, hr2⟩, hr1⟩
    · rintro ⟨⟨hr1, hr2⟩, hz⟩
      exact ⟨lt_trans hz hr2, hz, hr2⟩

  by_cases h_mem : z ∈ baseBall m R ∧ r ∈ Set.Ioo ‖z‖ R
  · have h_mem' := h_set_eq.mp h_mem
    have h_in_LHS : (z, r) ∈ {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R ∧ p.2 ∈ Set.Ioo ‖p.1‖ R} := h_mem
    have h_in_RHS : (z, r) ∈ {p : GeneralizedGraphFull.EM m × ℝ | p.2 ∈ Set.Ioo 0 R ∧ p.1 ∈ baseBall m p.2} := h_mem'
    rw [Set.indicator_of_mem h_in_LHS, Set.indicator_of_mem h_in_RHS]
  · have h_mem' := mt h_set_eq.mpr h_mem
    have h_not_in_LHS : (z, r) ∉ {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m R ∧ p.2 ∈ Set.Ioo ‖p.1‖ R} := h_mem
    have h_not_in_RHS : (z, r) ∉ {p : GeneralizedGraphFull.EM m × ℝ | p.2 ∈ Set.Ioo 0 R ∧ p.1 ∈ baseBall m p.2} := h_mem'
    rw [Set.indicator_of_notMem h_not_in_LHS, Set.indicator_of_notMem h_not_in_RHS]


lemma integral_upperHalfBall_fubini (m : ℕ) (R : ℝ) (hR : 0 < R)
    {f : GeneralizedGraphFull.EN m → ENNReal} (hf : Measurable f) :
    ∫⁻ x in (Metric.ball (0 : GeneralizedGraphFull.EN m) R) ∩ {x | 0 < (WithLp.ofLp x).2}, f x ∂volume =
    ∫⁻ r in Set.Ioo 0 R, ∫⁻ z in baseBall m r, f (GeneralizedGraphFull.graphMap (upperHemisphereGraph m r) z) * ENNReal.ofReal (r / Real.sqrt (r^2 - ‖z‖^2)) ∂volume ∂volume := by

  have h_cov : ∀ z ∈ baseBall m R,
    ∫⁻ h in Set.Ioo 0 (Real.sqrt (R^2 - ‖z‖^2)), f (WithLp.toLp 2 (z, h)) ∂volume =
    ∫⁻ r in Set.Ioo ‖z‖ R, f (WithLp.toLp 2 (z, Real.sqrt (r^2 - ‖z‖^2))) * ENNReal.ofReal (r / Real.sqrt (r^2 - ‖z‖^2)) ∂volume := by
    intro z hz
    exact integral_height_change_variables m R hR z hz (fun h ↦ f (WithLp.toLp 2 (z, h)))

  have h_graph_map : ∀ r ∈ Set.Ioo 0 R, ∀ z ∈ baseBall m r,
    WithLp.toLp 2 (z, Real.sqrt (r^2 - ‖z‖^2)) = GeneralizedGraphFull.graphMap (upperHemisphereGraph m r) z := by
    intro _ _ _ _
    rfl

  calc
    ∫⁻ x in (Metric.ball (0 : GeneralizedGraphFull.EN m) R) ∩ {x | 0 < (WithLp.ofLp x).2}, f x ∂volume =
      ∫⁻ z in baseBall m R, ∫⁻ h in Set.Ioo 0 (Real.sqrt (R^2 - ‖z‖^2)), f (WithLp.toLp 2 (z, h)) ∂volume ∂volume := integral_upperHalfBall_fubini_1 m R hR hf
    _ = ∫⁻ z in baseBall m R, ∫⁻ r in Set.Ioo ‖z‖ R, f (WithLp.toLp 2 (z, Real.sqrt (r^2 - ‖z‖^2))) * ENNReal.ofReal (r / Real.sqrt (r^2 - ‖z‖^2)) ∂volume ∂volume := by
      apply setLIntegral_congr_fun Metric.isOpen_ball.measurableSet
      intro z hz
      exact h_cov z hz
    _ = ∫⁻ r in Set.Ioo 0 R, ∫⁻ z in baseBall m r, f (WithLp.toLp 2 (z, Real.sqrt (r^2 - ‖z‖^2))) * ENNReal.ofReal (r / Real.sqrt (r^2 - ‖z‖^2)) ∂volume ∂volume := integral_upperHalfBall_fubini_swap m R hf
    _ = ∫⁻ r in Set.Ioo 0 R, ∫⁻ z in baseBall m r, f (GeneralizedGraphFull.graphMap (upperHemisphereGraph m r) z) * ENNReal.ofReal (r / Real.sqrt (r^2 - ‖z‖^2)) ∂volume ∂volume := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro r hr
      apply setLIntegral_congr_fun Metric.isOpen_ball.measurableSet
      intro z hz
      simp_rw [h_graph_map r hr z hz]

lemma lintegral_upperHalfBall_polar (m : ℕ) (R : ℝ) (hR : 0 < R) (hm : 0 < m)
    {f : GeneralizedGraphFull.EN m → ENNReal} (hf : Measurable f) :
    ∫⁻ x in (Metric.ball (0 : GeneralizedGraphFull.EN m) R) ∩ {x | 0 < (WithLp.ofLp x).2}, f x ∂volume =
    ∫⁻ r in Set.Ioo 0 R, ∫⁻ x in GeneralizedGraphFull.graph (upperHemisphereGraph m r) (baseBall m r), f x ∂μHE[m] ∂volume := by
  rw [integral_upperHalfBall_fubini m R hR hf]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro r hr
  simp_rw [surface_integral_upperHemisphere m r hr.1 hm hf]

noncomputable def lowerHemisphereGraph (m : ℕ) (r : ℝ) : GeneralizedGraphFull.EM m → ℝ :=
  fun z ↦ - Real.sqrt (r^2 - ‖z‖^2)

lemma contDiffOn_lowerHemisphereGraph (m : ℕ) (r : ℝ) (hr : 0 < r) :
    ContDiffOn ℝ 1 (lowerHemisphereGraph m r) (baseBall m r) := by
  unfold lowerHemisphereGraph baseBall
  apply ContDiffOn.neg
  apply ContDiffOn.sqrt
  · exact (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn
  · intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have : ‖x‖^2 < r^2 := sq_lt_sq.mpr (by rw [abs_norm, abs_of_pos hr]; exact hx)
    linarith

lemma jac_lowerHemisphereGraph (m : ℕ) (r : ℝ) (z : GeneralizedGraphFull.EM m) (hz : z ∈ baseBall m r) :
    GeneralizedGraphFull.jac (lowerHemisphereGraph m r) z = r / Real.sqrt (r^2 - ‖z‖^2) := by
  unfold GeneralizedGraphFull.jac lowerHemisphereGraph
  have hz_norm : ‖z‖ < r := by
    rw [baseBall, Metric.mem_ball, dist_zero_right] at hz
    exact hz
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hz_norm

  have hz_sq_lt : ‖z‖^2 < r^2 := by
    have hz_nonneg : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith

  have hz_sub_pos : 0 < r^2 - ‖z‖^2 := sub_pos.mpr hz_sq_lt

  have h_fderiv_inner : fderiv ℝ (fun w ↦ r^2 - ‖w‖^2) z = -2 • (innerSL ℝ z) := by
    have h1 : DifferentiableAt ℝ (fun w ↦ r^2) z := differentiableAt_const _
    have h2 : DifferentiableAt ℝ (fun w ↦ ‖w‖^2) z := (hasStrictFDerivAt_norm_sq z).differentiableAt
    erw [fderiv_sub h1 h2, fderiv_const, (hasStrictFDerivAt_norm_sq z).hasFDerivAt.fderiv]
    ext v
    simp

  have h_fderiv_comp : fderiv ℝ (fun w ↦ -Real.sqrt (r^2 - ‖w‖^2)) z = (-1 / (2 * Real.sqrt (r^2 - ‖z‖^2))) • fderiv ℝ (fun w ↦ r^2 - ‖w‖^2) z := by
    have h1 : DifferentiableAt ℝ (fun w ↦ r^2) z := differentiableAt_const _
    have h2 : DifferentiableAt ℝ (fun w ↦ ‖w‖^2) z := (hasStrictFDerivAt_norm_sq z).differentiableAt
    have h_diff : DifferentiableAt ℝ (fun w ↦ r^2 - ‖w‖^2) z := DifferentiableAt.sub h1 h2
    have h_diff_sqrt : DifferentiableAt ℝ (fun w ↦ Real.sqrt (r^2 - ‖w‖^2)) z := DifferentiableAt.sqrt h_diff (ne_of_gt hz_sub_pos)
    have h_eq : (fun (w : GeneralizedGraphFull.EM m) ↦ -Real.sqrt (r^2 - ‖w‖^2)) = - (fun w ↦ Real.sqrt (r^2 - ‖w‖^2)) := rfl
    rw [h_eq, fderiv_neg]
    rw [fderiv_sqrt h_diff (ne_of_gt hz_sub_pos)]
    ext v
    simp [smul_eq_mul]
    ring

  have h_fderiv_eval : fderiv ℝ (fun w ↦ -Real.sqrt (r^2 - ‖w‖^2)) z = (1 / Real.sqrt (r^2 - ‖z‖^2)) • (innerSL ℝ z) := by
    rw [h_fderiv_comp, h_fderiv_inner]
    ext v
    simp [smul_eq_mul]
    ring

  have h_fderiv_norm : ‖fderiv ℝ (fun w ↦ -Real.sqrt (r^2 - ‖w‖^2)) z‖ = ‖z‖ / Real.sqrt (r^2 - ‖z‖^2) := by
    rw [h_fderiv_eval, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hz_sub_pos))]
    have h_inner_norm : ‖innerSL ℝ z‖ = ‖z‖ := by
      exact innerSL_apply_norm ℝ z
    rw [h_inner_norm]
    ring

  have h_fderiv : ‖fderiv ℝ (fun w ↦ -Real.sqrt (r^2 - ‖w‖^2)) z‖^2 = ‖z‖^2 / (r^2 - ‖z‖^2) := by
    rw [h_fderiv_norm, div_pow, Real.sq_sqrt hz_sub_pos.le]

  rw [h_fderiv]

  have h_algebra : 1 + ‖z‖^2 / (r^2 - ‖z‖^2) = r^2 / (r^2 - ‖z‖^2) := by
    calc
      1 + ‖z‖^2 / (r^2 - ‖z‖^2) = (r^2 - ‖z‖^2) / (r^2 - ‖z‖^2) + ‖z‖^2 / (r^2 - ‖z‖^2) := by
        rw [div_self (ne_of_gt hz_sub_pos)]
      _ = (r^2 - ‖z‖^2 + ‖z‖^2) / (r^2 - ‖z‖^2) := by
        rw [add_div]
      _ = r^2 / (r^2 - ‖z‖^2) := by
        congr 1
        ring

  rw [h_algebra, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr_pos.le]

lemma surface_integral_lowerHemisphere (m : ℕ) (r : ℝ) (hr : 0 < r) (hm : 0 < m)
    {g : GeneralizedGraphFull.EN m → ENNReal} (hg : Measurable g) :
    ∫⁻ x in GeneralizedGraphFull.graph (lowerHemisphereGraph m r) (baseBall m r), g x ∂μHE[m] =
    ∫⁻ z in baseBall m r, g (GeneralizedGraphFull.graphMap (lowerHemisphereGraph m r) z) * ENNReal.ofReal (r / Real.sqrt (r^2 - ‖z‖^2)) ∂volume := by
  erw [GeneralizedGraph.surface_lintegral hm Metric.isOpen_ball (contDiffOn_lowerHemisphereGraph m r hr) hg]
  apply setLIntegral_congr_fun Metric.isOpen_ball.measurableSet
  intro z hz
  simp_rw [jac_lowerHemisphereGraph m r z hz]

lemma integral_lowerHalfBall_fubini (m : ℕ) (R : ℝ) (hR : 0 < R)
    {f : GeneralizedGraphFull.EN m → ENNReal} (hf : Measurable f) :
    ∫⁻ x in (Metric.ball (0 : GeneralizedGraphFull.EN m) R) ∩ {x | (WithLp.ofLp x).2 < 0}, f x ∂volume =
    ∫⁻ r in Set.Ioo 0 R, ∫⁻ z in baseBall m r, f (GeneralizedGraphFull.graphMap (lowerHemisphereGraph m r) z) * ENNReal.ofReal (r / Real.sqrt (r^2 - ‖z‖^2)) ∂volume ∂volume := by
  let e : GeneralizedGraphFull.EN m ≃ᵐ GeneralizedGraphFull.EN m :=
    { toFun       := Neg.neg
      invFun      := Neg.neg
      left_inv    := neg_neg
      right_inv   := neg_neg
      measurable_toFun  := measurable_neg
      measurable_invFun := measurable_neg }

  have h_sub : ∫⁻ x in Metric.ball (0 : GeneralizedGraphFull.EN m) R ∩ {x | (WithLp.ofLp x).2 < 0}, f x ∂volume =
               ∫⁻ y in Metric.ball (0 : GeneralizedGraphFull.EN m) R ∩ {y | 0 < (WithLp.ofLp y).2}, f (e y) ∂volume := by
    let s := Metric.ball (0 : GeneralizedGraphFull.EN m) R ∩ {x | (WithLp.ofLp x).2 < 0}
    let s' := Metric.ball (0 : GeneralizedGraphFull.EN m) R ∩ {y | 0 < (WithLp.ofLp y).2}
    have h_s_eq : s = e ⁻¹' s' := by
      ext x
      simp only [s, s', Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx1, hx2⟩
        constructor
        · exact (norm_neg x).symm ▸ hx1
        · show 0 < - (WithLp.ofLp x).2
          exact neg_pos.mpr hx2
      · rintro ⟨hx1, hx2⟩
        constructor
        · exact (norm_neg x) ▸ hx1
        · have h_pos : 0 < - (WithLp.ofLp x).2 := hx2
          exact neg_pos.mp h_pos
    have h_map_restrict : Measure.map e (volume.restrict s) = volume.restrict s' := by
      ext t ht
      change Measure.map Neg.neg (volume.restrict s) t = (volume.restrict s') t
      rw [Measure.map_apply measurable_neg ht, Measure.restrict_apply ht, Measure.restrict_apply (measurable_neg ht)]
      have : Neg.neg ⁻¹' (t ∩ s') = Neg.neg ⁻¹' t ∩ s := by
        change e ⁻¹' (t ∩ s') = e ⁻¹' t ∩ s
        rw [Set.preimage_inter, ← h_s_eq]
      rw [← this]
      have h_vol_inv : ∀ (X : Set (GeneralizedGraphFull.EN m)), MeasurableSet X → volume (Neg.neg ⁻¹' X) = volume X := by
        intro X hX
        have := MeasureTheory.Measure.map_neg_eq_self (volume : Measure (GeneralizedGraphFull.EN m))
        have h_eval := Measure.ext_iff.mp this X hX
        change Measure.map Neg.neg volume X = volume X at h_eval
        rw [Measure.map_apply measurable_neg hX] at h_eval
        exact h_eval
      have h_meas_s' : MeasurableSet s' := Metric.isOpen_ball.measurableSet.inter (measurableSet_lt measurable_const (Measurable.snd (WithLp.measurable_ofLp 2 _)))
      exact h_vol_inv (t ∩ s') (ht.inter h_meas_s')
    calc ∫⁻ x, f x ∂(volume.restrict s)
      _ = ∫⁻ x, f (e (e x)) ∂(volume.restrict s) := by
        congr; ext x; exact congrArg f (neg_neg x).symm
      _ = ∫⁻ y, f (e y) ∂(Measure.map e (volume.restrict s)) := (lintegral_map_equiv (fun y ↦ f (e y)) e).symm
      _ = ∫⁻ y, f (e y) ∂(volume.restrict s') := by rw [h_map_restrict]

  rw [h_sub]

  have hf_neg : Measurable (fun x ↦ f (e x)) := hf.comp measurable_neg
  have h_upper := integral_upperHalfBall_fubini m R hR hf_neg
  rw [h_upper]

  apply setLIntegral_congr_fun measurableSet_Ioo
  intro r _
  let e_base : GeneralizedGraphFull.EM m ≃ᵐ GeneralizedGraphFull.EM m := MeasurableEquiv.neg (GeneralizedGraphFull.EM m)
  have h_base_sub : ∫⁻ z in baseBall m r, f (e (GeneralizedGraphFull.graphMap (upperHemisphereGraph m r) z)) * ENNReal.ofReal (r / Real.sqrt (r^2 - ‖z‖^2)) ∂volume =
                    ∫⁻ w in baseBall m r, f (e (GeneralizedGraphFull.graphMap (upperHemisphereGraph m r) (e_base w))) * ENNReal.ofReal (r / Real.sqrt (r^2 - ‖e_base w‖^2)) ∂volume := by
    let G := fun z ↦ f (e (GeneralizedGraphFull.graphMap (upperHemisphereGraph m r) z)) * ENNReal.ofReal (r / Real.sqrt (r^2 - ‖z‖^2))
    have h_base_s_eq : baseBall m r = e_base ⁻¹' (baseBall m r) := by
      ext z
      simp only [Set.mem_preimage, baseBall, Metric.mem_ball, dist_zero_right, e_base, MeasurableEquiv.neg_apply]
      constructor
      · intro hz; exact (norm_neg z).symm ▸ hz
      · intro hz; exact (norm_neg z) ▸ hz
    have h_map_restrict_base : Measure.map e_base (volume.restrict (baseBall m r)) = volume.restrict (baseBall m r) := by
      ext t ht
      change Measure.map Neg.neg (volume.restrict (baseBall m r)) t = (volume.restrict (baseBall m r)) t
      rw [Measure.map_apply measurable_neg ht, Measure.restrict_apply ht, Measure.restrict_apply (measurable_neg ht)]
      have : Neg.neg ⁻¹' (t ∩ baseBall m r) = Neg.neg ⁻¹' t ∩ baseBall m r := by
        change e_base ⁻¹' (t ∩ baseBall m r) = e_base ⁻¹' t ∩ baseBall m r
        rw [Set.preimage_inter, ← h_base_s_eq]
      rw [← this]
      have h_vol_inv : ∀ (X : Set (GeneralizedGraphFull.EM m)), MeasurableSet X → volume (Neg.neg ⁻¹' X) = volume X := by
        intro X hX
        have := MeasureTheory.Measure.map_neg_eq_self (volume : Measure (GeneralizedGraphFull.EM m))
        have h_eval := Measure.ext_iff.mp this X hX
        change Measure.map Neg.neg volume X = volume X at h_eval
        rw [Measure.map_apply measurable_neg hX] at h_eval
        exact h_eval
      exact h_vol_inv (t ∩ baseBall m r) (ht.inter Metric.isOpen_ball.measurableSet)
    calc ∫⁻ z, G z ∂(volume.restrict (baseBall m r))
      _ = ∫⁻ z, G (e_base (e_base z)) ∂(volume.restrict (baseBall m r)) := by
        congr; ext z; exact congrArg G (neg_neg z).symm
      _ = ∫⁻ w, G (e_base w) ∂(Measure.map e_base (volume.restrict (baseBall m r))) := (lintegral_map_equiv (fun w ↦ G (e_base w)) e_base).symm
      _ = ∫⁻ w, G (e_base w) ∂(volume.restrict (baseBall m r)) := by rw [h_map_restrict_base]

  change ∫⁻ z in baseBall m r, f (e (GeneralizedGraphFull.graphMap (upperHemisphereGraph m r) z)) * ENNReal.ofReal (r / Real.sqrt (r^2 - ‖z‖^2)) =
         ∫⁻ z in baseBall m r, f (GeneralizedGraphFull.graphMap (lowerHemisphereGraph m r) z) * ENNReal.ofReal (r / Real.sqrt (r^2 - ‖z‖^2))
  rw [h_base_sub]
  apply setLIntegral_congr_fun Metric.isOpen_ball.measurableSet
  intro w _
  have h_norm : ‖e_base w‖ = ‖w‖ := norm_neg w
  simp_rw [h_norm]
  congr 1
  have h_eq_map : e (GeneralizedGraphFull.graphMap (upperHemisphereGraph m r) (e_base w)) =
                  GeneralizedGraphFull.graphMap (lowerHemisphereGraph m r) w := by
    change WithLp.toLp 2 (- -w, - Real.sqrt (r^2 - ‖-w‖^2)) = WithLp.toLp 2 (w, - Real.sqrt (r^2 - ‖w‖^2))
    rw [neg_neg, norm_neg]
  rw [h_eq_map]

lemma lintegral_lowerHalfBall_polar (m : ℕ) (R : ℝ) (hR : 0 < R) (hm : 0 < m)
    {f : GeneralizedGraphFull.EN m → ENNReal} (hf : Measurable f) :
    ∫⁻ x in (Metric.ball (0 : GeneralizedGraphFull.EN m) R) ∩ {x | (WithLp.ofLp x).2 < 0}, f x ∂volume =
    ∫⁻ r in Set.Ioo 0 R, ∫⁻ x in GeneralizedGraphFull.graph (lowerHemisphereGraph m r) (baseBall m r), f x ∂μHE[m] ∂volume := by
  rw [integral_lowerHalfBall_fubini m R hR hf]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro r hr
  simp_rw [surface_integral_lowerHemisphere m r hr.1 hm hf]

lemma volume_equator_zero (m : ℕ) (R : ℝ) :
    volume ((Metric.ball (0 : GeneralizedGraphFull.EN m) R) ∩ {x | (WithLp.ofLp x).2 = 0}) = 0 := by
  refine measure_mono_null (Set.inter_subset_right) ?_
  let L : GeneralizedGraphFull.EN m →ₗ[ℝ] ℝ :=
    (LinearMap.snd ℝ (GeneralizedGraphFull.EM m) ℝ).comp
      (WithLp.linearEquiv 2 ℝ (GeneralizedGraphFull.EM m × ℝ)).toLinearMap
  have h_ker : {x : GeneralizedGraphFull.EN m | (WithLp.ofLp x).2 = 0} = (LinearMap.ker L : Set (GeneralizedGraphFull.EN m)) := rfl
  rw [h_ker]
  apply Measure.addHaar_submodule
  rw [Ne, LinearMap.ker_eq_top]
  intro h
  have h_eval := LinearMap.congr_fun h (WithLp.toLp 2 (0, 1))
  change (1 : ℝ) = 0 at h_eval
  exact one_ne_zero h_eval

lemma hausdorffMeasure_sphere_equator_zero (m : ℕ) (r : ℝ) (hr : 0 < r) :
    μHE[m] ((Metric.sphere (0 : GeneralizedGraphFull.EN m) r) ∩ {x | (WithLp.ofLp x).2 = 0}) = 0 := by
  have h_eq : (Metric.sphere (0 : GeneralizedGraphFull.EN m) r) ∩ {x | (WithLp.ofLp x).2 = 0} =
      GeneralizedGraphFull.affGraphMap (0 : GeneralizedGraphFull.EM m) 0 '' Metric.sphere 0 r := by
    ext x
    simp only [Set.mem_inter_iff, Metric.mem_sphere, dist_zero_right, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hx
      refine ⟨(WithLp.ofLp x).1, ?_, ?_⟩
      · have h_norm : ‖x‖^2 = ‖(WithLp.ofLp x).1‖^2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2 x]
          change ‖(WithLp.ofLp x).1‖^2 + ‖(WithLp.ofLp x).2‖^2 = ‖(WithLp.ofLp x).1‖^2
          rw [hx.2, norm_zero]
          simp
        have h1 : 0 ≤ ‖(WithLp.ofLp x).1‖ := norm_nonneg _
        have h2 : 0 ≤ ‖x‖ := norm_nonneg _
        have h_norm_eq : ‖(WithLp.ofLp x).1‖ = ‖x‖ := (sq_eq_sq₀ h1 h2).mp h_norm.symm
        rw [h_norm_eq]
        exact hx.1
      · have h_aff : GeneralizedGraphFull.affGraphMap (0 : GeneralizedGraphFull.EM m) 0 (WithLp.ofLp x).1 = WithLp.toLp 2 ((WithLp.ofLp x).1, 0) := by
          unfold GeneralizedGraphFull.affGraphMap
          simp
        rw [h_aff]
        have h_prod : ((WithLp.ofLp x).1, (0:ℝ)) = WithLp.ofLp x := by
          ext
          · rfl
          · exact hx.2.symm
        rw [h_prod, WithLp.toLp_ofLp]
    · rintro ⟨z, hz, rfl⟩
      constructor
      · have h_aff : GeneralizedGraphFull.affGraphMap (0 : GeneralizedGraphFull.EM m) 0 z = WithLp.toLp 2 (z, 0) := by
          unfold GeneralizedGraphFull.affGraphMap
          simp
        rw [h_aff]
        have h_norm_sq : ‖(WithLp.toLp 2 (z, (0 : ℝ)) : GeneralizedGraphFull.EN m)‖^2 = ‖z‖^2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          change ‖z‖^2 + ‖(0:ℝ)‖^2 = ‖z‖^2
          simp
        have h1 : 0 ≤ ‖(WithLp.toLp 2 (z, (0 : ℝ)) : GeneralizedGraphFull.EN m)‖ := norm_nonneg _
        have h2 : 0 ≤ ‖z‖ := norm_nonneg _
        have h_norm_eq : ‖(WithLp.toLp 2 (z, (0 : ℝ)) : GeneralizedGraphFull.EN m)‖ = ‖z‖ := (sq_eq_sq₀ h1 h2).mp h_norm_sq
        rw [h_norm_eq]
        exact hz
      · unfold GeneralizedGraphFull.affGraphMap
        simp
  rw [h_eq]
  rw [GeneralizedGraphFull.area_affine_graph]
  have h_vol : volume (Metric.sphere (0 : GeneralizedGraphFull.EM m) r) = 0 := MeasureTheory.Measure.addHaar_sphere_of_ne_zero volume 0 (ne_of_gt hr)
  rw [h_vol, mul_zero]

lemma upperHemisphereGraph_eq_inter (m : ℕ) (r : ℝ) (hr : 0 < r) :
    GeneralizedGraphFull.graph (upperHemisphereGraph m r) (baseBall m r) =
    Metric.sphere (0 : GeneralizedGraphFull.EN m) r ∩ {x | 0 < (WithLp.ofLp x).2} := by
  ext x
  simp only [GeneralizedGraphFull.graph, Set.mem_inter_iff, Metric.mem_sphere, dist_zero_right, Set.mem_ofPred_eq, Set.mem_image]
  have h_norm' : ‖x‖^2 = ‖(WithLp.ofLp x).1‖^2 + ((WithLp.ofLp x).2)^2 := by
    have eq1 : ‖x.fst‖ = ‖(WithLp.ofLp x).1‖ := rfl
    have eq2 : ‖x.snd‖^2 = ((WithLp.ofLp x).2)^2 := by
      have h_snd : ‖x.snd‖ = ‖(WithLp.ofLp x).2‖ := rfl
      rw [h_snd]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [WithLp.prod_norm_sq_eq_of_L2 x, eq1, eq2]
  constructor
  · rintro ⟨y, hy_mem, hy_eq⟩
    have hy_fst : y = (WithLp.ofLp x).1 := congr_arg (fun z ↦ (WithLp.ofLp z).1) hy_eq
    have hy_snd : upperHemisphereGraph m r y = (WithLp.ofLp x).2 := congr_arg (fun z ↦ (WithLp.ofLp z).2) hy_eq

    have h_dist : dist y 0 < r := hy_mem
    rw [dist_zero_right] at h_dist
    have H_pos : 0 < r^2 - ‖y‖^2 := by nlinarith [norm_nonneg y]

    have H_sqrt_pos : 0 < upperHemisphereGraph m r y := by
      change 0 < Real.sqrt (r^2 - ‖y‖^2)
      exact Real.sqrt_pos.mpr H_pos

    refine ⟨?_, hy_snd ▸ H_sqrt_pos⟩

    have h_sq : ‖x‖^2 = r^2 := by
      rw [h_norm', ← hy_snd, ← hy_fst]
      unfold upperHemisphereGraph
      have H_nonneg : 0 ≤ r^2 - ‖y‖^2 := H_pos.le
      rw [Real.sq_sqrt H_nonneg]
      ring
    apply_fun Real.sqrt at h_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hr.le] at h_sq
    exact h_sq
  · rintro ⟨hx1, hx2⟩
    have hx_sq : ‖x‖^2 = r^2 := by rw [hx1]
    rw [h_norm'] at hx_sq
    have H_eq : ((WithLp.ofLp x).2)^2 = r^2 - ‖(WithLp.ofLp x).1‖^2 := by linarith
    refine ⟨(WithLp.ofLp x).1, ?_, ?_⟩
    · change dist (WithLp.ofLp x).1 0 < r
      rw [dist_zero_right]
      have H1 : 0 ≤ ‖(WithLp.ofLp x).1‖ := norm_nonneg _
      have H2 : 0 < ((WithLp.ofLp x).2)^2 := sq_pos_of_pos hx2
      have H3 : ‖(WithLp.ofLp x).1‖^2 < r^2 := by linarith
      have H4 : Real.sqrt (‖(WithLp.ofLp x).1‖^2) < Real.sqrt (r^2) := Real.sqrt_lt_sqrt (sq_nonneg _) H3
      rw [Real.sqrt_sq H1, Real.sqrt_sq hr.le] at H4
      exact H4
    · have h_snd : upperHemisphereGraph m r (WithLp.ofLp x).1 = (WithLp.ofLp x).2 := by
        unfold upperHemisphereGraph
        apply_fun Real.sqrt at H_eq
        rw [Real.sqrt_sq_eq_abs] at H_eq
        rw [abs_of_pos hx2] at H_eq
        exact H_eq.symm
      have H_prod : ((WithLp.ofLp x).1, upperHemisphereGraph m r (WithLp.ofLp x).1) = WithLp.ofLp x := by
        ext
        · rfl
        · exact h_snd
      exact congr_arg (WithLp.toLp 2) H_prod

lemma lowerHemisphereGraph_eq_inter (m : ℕ) (r : ℝ) (hr : 0 < r) :
    GeneralizedGraphFull.graph (lowerHemisphereGraph m r) (baseBall m r) =
    Metric.sphere (0 : GeneralizedGraphFull.EN m) r ∩ {x | (WithLp.ofLp x).2 < 0} := by
  ext x
  simp only [GeneralizedGraphFull.graph, Set.mem_inter_iff, Metric.mem_sphere, dist_zero_right, Set.mem_ofPred_eq, Set.mem_image]
  have h_norm' : ‖x‖^2 = ‖(WithLp.ofLp x).1‖^2 + ((WithLp.ofLp x).2)^2 := by
    have eq1 : ‖x.fst‖ = ‖(WithLp.ofLp x).1‖ := rfl
    have eq2 : ‖x.snd‖^2 = ((WithLp.ofLp x).2)^2 := by
      have h_snd : ‖x.snd‖ = ‖(WithLp.ofLp x).2‖ := rfl
      rw [h_snd]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [WithLp.prod_norm_sq_eq_of_L2 x, eq1, eq2]
  constructor
  · rintro ⟨y, hy_mem, hy_eq⟩
    have hy_fst : y = (WithLp.ofLp x).1 := congr_arg (fun z ↦ (WithLp.ofLp z).1) hy_eq
    have hy_snd : lowerHemisphereGraph m r y = (WithLp.ofLp x).2 := congr_arg (fun z ↦ (WithLp.ofLp z).2) hy_eq

    have h_dist : dist y 0 < r := hy_mem
    rw [dist_zero_right] at h_dist
    have H_pos : 0 < r^2 - ‖y‖^2 := by nlinarith [norm_nonneg y]

    have H_sqrt_pos : lowerHemisphereGraph m r y < 0 := by
      change -Real.sqrt (r^2 - ‖y‖^2) < 0
      rw [neg_lt_zero]
      exact Real.sqrt_pos.mpr H_pos

    refine ⟨?_, hy_snd ▸ H_sqrt_pos⟩

    have h_sq : ‖x‖^2 = r^2 := by
      rw [h_norm', ← hy_snd, ← hy_fst]
      unfold lowerHemisphereGraph
      have H_nonneg : 0 ≤ r^2 - ‖y‖^2 := H_pos.le
      rw [neg_sq, Real.sq_sqrt H_nonneg]
      ring
    apply_fun Real.sqrt at h_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hr.le] at h_sq
    exact h_sq
  · rintro ⟨hx1, hx2⟩
    have hx_sq : ‖x‖^2 = r^2 := by rw [hx1]
    rw [h_norm'] at hx_sq
    have H_eq : ((WithLp.ofLp x).2)^2 = r^2 - ‖(WithLp.ofLp x).1‖^2 := by linarith
    refine ⟨(WithLp.ofLp x).1, ?_, ?_⟩
    · change dist (WithLp.ofLp x).1 0 < r
      rw [dist_zero_right]
      have H1 : 0 ≤ ‖(WithLp.ofLp x).1‖ := norm_nonneg _
      have H2 : 0 < ((WithLp.ofLp x).2)^2 := sq_pos_of_neg hx2
      have H3 : ‖(WithLp.ofLp x).1‖^2 < r^2 := by linarith
      have H4 : Real.sqrt (‖(WithLp.ofLp x).1‖^2) < Real.sqrt (r^2) := Real.sqrt_lt_sqrt (sq_nonneg _) H3
      rw [Real.sqrt_sq H1, Real.sqrt_sq hr.le] at H4
      exact H4
    · have h_snd : lowerHemisphereGraph m r (WithLp.ofLp x).1 = (WithLp.ofLp x).2 := by
        unfold lowerHemisphereGraph
        apply_fun Real.sqrt at H_eq
        rw [Real.sqrt_sq_eq_abs] at H_eq
        rw [abs_of_neg hx2] at H_eq
        linarith
      have H_prod : ((WithLp.ofLp x).1, lowerHemisphereGraph m r (WithLp.ofLp x).1) = WithLp.ofLp x := by
        ext
        · rfl
        · exact h_snd
      exact congr_arg (WithLp.toLp 2) H_prod

lemma sphere_eq_union_graphs (m : ℕ) (r : ℝ) (hr : 0 < r) :
    Metric.sphere (0 : GeneralizedGraphFull.EN m) r =
      GeneralizedGraphFull.graph (upperHemisphereGraph m r) (baseBall m r) ∪
      GeneralizedGraphFull.graph (lowerHemisphereGraph m r) (baseBall m r) ∪
      (Metric.sphere (0 : GeneralizedGraphFull.EN m) r ∩ {x | (WithLp.ofLp x).2 = 0}) := by
  rw [upperHemisphereGraph_eq_inter m r hr, lowerHemisphereGraph_eq_inter m r hr]
  ext x
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro hx
    rcases lt_trichotomy ((WithLp.ofLp x).2) 0 with h | h | h
    · exact Or.inl (Or.inr ⟨hx, h⟩)
    · exact Or.inr ⟨hx, h⟩
    · exact Or.inl (Or.inl ⟨hx, h⟩)
  · rintro ((⟨hx, -⟩ | ⟨hx, -⟩) | ⟨hx, -⟩) <;> exact hx

lemma measurable_surface_integral_upperHemisphere (m : ℕ) (hm : 0 < m)
    {f : GeneralizedGraphFull.EN m → ENNReal} (hf : Measurable f) :
    Measurable (fun r ↦ ∫⁻ x in GeneralizedGraphFull.graph (upperHemisphereGraph m r) (baseBall m r), f x ∂μHE[m]) := by
  let G : GeneralizedGraphFull.EM m × ℝ → ENNReal := fun p ↦
    {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m p.2 ∧ 0 < p.2}.indicator
      (fun p ↦ f (WithLp.toLp 2 (p.1, Real.sqrt (p.2^2 - ‖p.1‖^2))) * ENNReal.ofReal (p.2 / Real.sqrt (p.2^2 - ‖p.1‖^2))) p

  have h_meas_G : Measurable G := by
    have h_set : MeasurableSet {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m p.2 ∧ 0 < p.2} := by
      have h1 : MeasurableSet {p : GeneralizedGraphFull.EM m × ℝ | ‖p.1‖ < p.2} :=
        isOpen_lt (continuous_norm.comp continuous_fst) continuous_snd |>.measurableSet
      have h2 : MeasurableSet {p : GeneralizedGraphFull.EM m × ℝ | 0 < p.2} :=
        isOpen_lt continuous_const continuous_snd |>.measurableSet
      have h_eq_set : {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m p.2 ∧ 0 < p.2} = {p | ‖p.1‖ < p.2} ∩ {p | 0 < p.2} := by
        ext p; simp only [Set.mem_ofPred_eq, baseBall, Metric.mem_ball, dist_zero_right]; rfl
      rw [h_eq_set]
      exact h1.inter h2
    apply Measurable.indicator _ h_set
    apply Measurable.mul
    · have h_sub : Continuous (fun p : GeneralizedGraphFull.EM m × ℝ ↦ p.2^2 - ‖p.1‖^2) :=
        (continuous_snd.pow 2).sub ((continuous_norm.comp continuous_fst).pow 2)
      have h_prod : Continuous (fun p : GeneralizedGraphFull.EM m × ℝ ↦ (p.1, Real.sqrt (p.2^2 - ‖p.1‖^2))) :=
        Continuous.prodMk continuous_fst (Real.continuous_sqrt.comp h_sub)
      have h_toLp : Continuous (WithLp.toLp 2 : GeneralizedGraphFull.EM m × ℝ → WithLp 2 (GeneralizedGraphFull.EM m × ℝ)) :=
        WithLp.prod_continuous_toLp 2 (GeneralizedGraphFull.EM m) ℝ
      have h_inner : Continuous (fun p : GeneralizedGraphFull.EM m × ℝ ↦ WithLp.toLp 2 (p.1, Real.sqrt (p.2^2 - ‖p.1‖^2))) :=
        h_toLp.comp h_prod
      exact hf.comp h_inner.measurable
    · apply ENNReal.continuous_ofReal.measurable.comp
      have h_sub : Continuous (fun p : GeneralizedGraphFull.EM m × ℝ ↦ p.2^2 - ‖p.1‖^2) :=
        (continuous_snd.pow 2).sub ((continuous_norm.comp continuous_fst).pow 2)
      have h_sqrt : Continuous (fun p : GeneralizedGraphFull.EM m × ℝ ↦ Real.sqrt (p.2^2 - ‖p.1‖^2)) :=
        Real.continuous_sqrt.comp h_sub
      exact Measurable.div measurable_snd h_sqrt.measurable

  have h_meas_int : Measurable (fun r ↦ ∫⁻ z, G (z, r) ∂volume) :=
    Measurable.lintegral_prod_left' h_meas_G

  have h_eq : (fun r ↦ ∫⁻ z, G (z, r) ∂volume) =
              (fun r ↦ ∫⁻ x in GeneralizedGraphFull.graph (upperHemisphereGraph m r) (baseBall m r), f x ∂μHE[m]) := by
    ext r
    by_cases hr : 0 < r
    · have h_ind : (fun z ↦ G (z, r)) = (baseBall m r).indicator (fun z ↦ f (GeneralizedGraphFull.graphMap (upperHemisphereGraph m r) z) * ENNReal.ofReal (r / Real.sqrt (r^2 - ‖z‖^2))) := by
        ext z
        unfold G
        change {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m p.2 ∧ 0 < p.2}.indicator _ (z, r) = (baseBall m r).indicator _ z
        by_cases hz : z ∈ baseBall m r
        · rw [Set.indicator_of_mem (by exact ⟨hz, hr⟩), Set.indicator_of_mem hz]
          rfl
        · rw [Set.indicator_of_notMem hz]
          refine Set.indicator_of_notMem (s := {p | _ ∧ _}) ?_ _
          exact fun h ↦ hz h.1
      have h_meas_base : MeasurableSet (baseBall m r) := Metric.isOpen_ball.measurableSet
      have hG_eq : ∫⁻ z, G (z, r) ∂volume = ∫⁻ z in baseBall m r, f (GeneralizedGraphFull.graphMap (upperHemisphereGraph m r) z) * ENNReal.ofReal (r / Real.sqrt (r^2 - ‖z‖^2)) ∂volume := by
        rw [h_ind]
        exact lintegral_indicator h_meas_base _
      rw [hG_eq]
      exact (surface_integral_upperHemisphere m r hr hm hf).symm
    · have h_base_empty : baseBall m r = ∅ := by
        ext z
        simp only [Set.mem_empty_iff_false, iff_false, baseBall, Metric.mem_ball, dist_zero_right, not_lt]
        have hz_nonneg : 0 ≤ ‖z‖ := norm_nonneg z
        linarith
      have hG_zero : ∫⁻ z, G (z, r) ∂volume = 0 := by
        have h_ind : (fun z ↦ G (z, r)) = 0 := by
          ext z
          unfold G
          change {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m p.2 ∧ 0 < p.2}.indicator _ (z, r) = 0
          rw [Set.indicator_of_notMem]
          rintro ⟨-, h_pos⟩
          exact hr h_pos
        rw [h_ind]
        exact lintegral_zero
      have h_graph_empty : GeneralizedGraphFull.graph (upperHemisphereGraph m r) (baseBall m r) = ∅ := by
        rw [h_base_empty]
        ext x
        simp [GeneralizedGraphFull.graph]
      have hS_zero : ∫⁻ x in GeneralizedGraphFull.graph (upperHemisphereGraph m r) (baseBall m r), f x ∂μHE[m] = 0 := by
        rw [h_graph_empty]
        exact setLIntegral_empty f
      rw [hG_zero, hS_zero]

  rw [← h_eq]
  exact h_meas_int


lemma measurable_surface_integral_lowerHemisphere (m : ℕ) (hm : 0 < m)
    {f : GeneralizedGraphFull.EN m → ENNReal} (hf : Measurable f) :
    Measurable (fun r ↦ ∫⁻ x in GeneralizedGraphFull.graph (lowerHemisphereGraph m r) (baseBall m r), f x ∂μHE[m]) := by
  let G : GeneralizedGraphFull.EM m × ℝ → ENNReal := fun p ↦
    {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m p.2 ∧ 0 < p.2}.indicator
      (fun p ↦ f (WithLp.toLp 2 (p.1, - Real.sqrt (p.2^2 - ‖p.1‖^2))) * ENNReal.ofReal (p.2 / Real.sqrt (p.2^2 - ‖p.1‖^2))) p

  have h_meas_G : Measurable G := by
    have h_set : MeasurableSet {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m p.2 ∧ 0 < p.2} := by
      have h1 : MeasurableSet {p : GeneralizedGraphFull.EM m × ℝ | ‖p.1‖ < p.2} :=
        isOpen_lt (continuous_norm.comp continuous_fst) continuous_snd |>.measurableSet
      have h2 : MeasurableSet {p : GeneralizedGraphFull.EM m × ℝ | 0 < p.2} :=
        isOpen_lt continuous_const continuous_snd |>.measurableSet
      have h_eq_set : {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m p.2 ∧ 0 < p.2} = {p | ‖p.1‖ < p.2} ∩ {p | 0 < p.2} := by
        ext p; simp only [Set.mem_ofPred_eq, baseBall, Metric.mem_ball, dist_zero_right]; rfl
      rw [h_eq_set]
      exact h1.inter h2
    apply Measurable.indicator _ h_set
    apply Measurable.mul
    · have h_sub : Continuous (fun p : GeneralizedGraphFull.EM m × ℝ ↦ p.2^2 - ‖p.1‖^2) :=
        (continuous_snd.pow 2).sub ((continuous_norm.comp continuous_fst).pow 2)
      have h_prod : Continuous (fun p : GeneralizedGraphFull.EM m × ℝ ↦ (p.1, - Real.sqrt (p.2^2 - ‖p.1‖^2))) :=
        Continuous.prodMk continuous_fst ((Real.continuous_sqrt.comp h_sub).neg)
      have h_toLp : Continuous (WithLp.toLp 2 : GeneralizedGraphFull.EM m × ℝ → WithLp 2 (GeneralizedGraphFull.EM m × ℝ)) :=
        WithLp.prod_continuous_toLp 2 (GeneralizedGraphFull.EM m) ℝ
      have h_inner : Continuous (fun p : GeneralizedGraphFull.EM m × ℝ ↦ WithLp.toLp 2 (p.1, - Real.sqrt (p.2^2 - ‖p.1‖^2))) :=
        h_toLp.comp h_prod
      exact hf.comp h_inner.measurable
    · apply ENNReal.continuous_ofReal.measurable.comp
      have h_sub : Continuous (fun p : GeneralizedGraphFull.EM m × ℝ ↦ p.2^2 - ‖p.1‖^2) :=
        (continuous_snd.pow 2).sub ((continuous_norm.comp continuous_fst).pow 2)
      have h_sqrt : Continuous (fun p : GeneralizedGraphFull.EM m × ℝ ↦ Real.sqrt (p.2^2 - ‖p.1‖^2)) :=
        Real.continuous_sqrt.comp h_sub
      exact Measurable.div measurable_snd h_sqrt.measurable

  have h_meas_int : Measurable (fun r ↦ ∫⁻ z, G (z, r) ∂volume) :=
    Measurable.lintegral_prod_left' h_meas_G

  have h_eq : (fun r ↦ ∫⁻ z, G (z, r) ∂volume) =
              (fun r ↦ ∫⁻ x in GeneralizedGraphFull.graph (lowerHemisphereGraph m r) (baseBall m r), f x ∂μHE[m]) := by
    ext r
    by_cases hr : 0 < r
    · have h_ind : (fun z ↦ G (z, r)) = (baseBall m r).indicator (fun z ↦ f (GeneralizedGraphFull.graphMap (lowerHemisphereGraph m r) z) * ENNReal.ofReal (r / Real.sqrt (r^2 - ‖z‖^2))) := by
        ext z
        unfold G
        change {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m p.2 ∧ 0 < p.2}.indicator _ (z, r) = (baseBall m r).indicator _ z
        by_cases hz : z ∈ baseBall m r
        · rw [Set.indicator_of_mem (by exact ⟨hz, hr⟩), Set.indicator_of_mem hz]
          rfl
        · rw [Set.indicator_of_notMem hz]
          refine Set.indicator_of_notMem (s := {p | _ ∧ _}) ?_ _
          exact fun h ↦ hz h.1
      have h_meas_base : MeasurableSet (baseBall m r) := Metric.isOpen_ball.measurableSet
      have hG_eq : ∫⁻ z, G (z, r) ∂volume = ∫⁻ z in baseBall m r, f (GeneralizedGraphFull.graphMap (lowerHemisphereGraph m r) z) * ENNReal.ofReal (r / Real.sqrt (r^2 - ‖z‖^2)) ∂volume := by
        rw [h_ind]
        exact lintegral_indicator h_meas_base _
      rw [hG_eq]
      exact (surface_integral_lowerHemisphere m r hr hm hf).symm
    · have h_base_empty : baseBall m r = ∅ := by
        ext z
        simp only [Set.mem_empty_iff_false, iff_false, baseBall, Metric.mem_ball, dist_zero_right, not_lt]
        have hz_nonneg : 0 ≤ ‖z‖ := norm_nonneg z
        linarith
      have hG_zero : ∫⁻ z, G (z, r) ∂volume = 0 := by
        have h_ind : (fun z ↦ G (z, r)) = 0 := by
          ext z
          unfold G
          change {p : GeneralizedGraphFull.EM m × ℝ | p.1 ∈ baseBall m p.2 ∧ 0 < p.2}.indicator _ (z, r) = 0
          rw [Set.indicator_of_notMem]
          rintro ⟨-, h_pos⟩
          exact hr h_pos
        rw [h_ind]
        exact lintegral_zero
      have h_graph_empty : GeneralizedGraphFull.graph (lowerHemisphereGraph m r) (baseBall m r) = ∅ := by
        rw [h_base_empty]
        ext x
        simp [GeneralizedGraphFull.graph]
      have hS_zero : ∫⁻ x in GeneralizedGraphFull.graph (lowerHemisphereGraph m r) (baseBall m r), f x ∂μHE[m] = 0 := by
        rw [h_graph_empty]
        exact setLIntegral_empty f
      rw [hG_zero, hS_zero]

  rw [← h_eq]
  exact h_meas_int

lemma lintegral_ball_polar_EN (m : ℕ) (R : ℝ) (hR : 0 < R) (hm : 0 < m)
    {f : GeneralizedGraphFull.EN m → ENNReal} (hf : Measurable f) :
    ∫⁻ x in Metric.ball (0 : GeneralizedGraphFull.EN m) R, f x ∂volume =
    ∫⁻ r in Set.Ioo 0 R, ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, f x ∂μHE[m] ∂volume := by
  have h_decomp_ball : Metric.ball (0 : GeneralizedGraphFull.EN m) R =
      ((Metric.ball 0 R) ∩ {x | 0 < (WithLp.ofLp x).2}) ∪
      ((Metric.ball 0 R) ∩ {x | (WithLp.ofLp x).2 < 0}) ∪
      ((Metric.ball 0 R) ∩ {x | (WithLp.ofLp x).2 = 0}) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hx
      rcases lt_trichotomy ((WithLp.ofLp x).2) 0 with h | h | h
      · exact Or.inl (Or.inr ⟨hx, h⟩)
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl (Or.inl ⟨hx, h⟩)
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx

  have h_meas_coord : Measurable (fun x : GeneralizedGraphFull.EN m ↦ (WithLp.ofLp x).2) := by
    let f_equiv := WithLp.prodContinuousLinearEquiv 2 ℝ (GeneralizedGraphFull.EM m) ℝ
    have h_eq : (fun x : GeneralizedGraphFull.EN m ↦ (WithLp.ofLp x).2) = fun x ↦ (f_equiv x).2 := rfl
    rw [h_eq]
    exact (continuous_snd.comp f_equiv.continuous).measurable

  have h_meas1 : MeasurableSet ((Metric.ball (0 : GeneralizedGraphFull.EN m) R) ∩ {x | 0 < (WithLp.ofLp x).2}) :=
    Metric.isOpen_ball.measurableSet.inter (measurableSet_lt measurable_const h_meas_coord)

  have h_meas2 : MeasurableSet ((Metric.ball (0 : GeneralizedGraphFull.EN m) R) ∩ {x | (WithLp.ofLp x).2 < 0}) :=
    Metric.isOpen_ball.measurableSet.inter (measurableSet_lt h_meas_coord measurable_const)

  have h_meas3 : MeasurableSet ((Metric.ball (0 : GeneralizedGraphFull.EN m) R) ∩ {x | (WithLp.ofLp x).2 = 0}) :=
    Metric.isOpen_ball.measurableSet.inter (measurableSet_eq_fun h_meas_coord measurable_const)

  have h_disj1 : Disjoint ((Metric.ball (0 : GeneralizedGraphFull.EN m) R) ∩ {x | 0 < (WithLp.ofLp x).2}) ((Metric.ball (0 : GeneralizedGraphFull.EN m) R) ∩ {x | (WithLp.ofLp x).2 < 0}) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, (hx1 : 0 < (WithLp.ofLp x).2)⟩ ⟨_, (hx2 : (WithLp.ofLp x).2 < 0)⟩
    linarith

  have h_disj2 : Disjoint (((Metric.ball (0 : GeneralizedGraphFull.EN m) R) ∩ {x | 0 < (WithLp.ofLp x).2}) ∪ ((Metric.ball 0 R) ∩ {x | (WithLp.ofLp x).2 < 0})) ((Metric.ball 0 R) ∩ {x | (WithLp.ofLp x).2 = 0}) := by
    rw [Set.disjoint_left]
    rintro x (⟨_, (hx1 : 0 < (WithLp.ofLp x).2)⟩ | ⟨_, (hx2 : (WithLp.ofLp x).2 < 0)⟩) ⟨_, (hx3 : (WithLp.ofLp x).2 = 0)⟩
    · linarith
    · linarith

  have h_int_split : ∫⁻ x in Metric.ball (0 : GeneralizedGraphFull.EN m) R, f x ∂volume =
      (∫⁻ x in (Metric.ball 0 R) ∩ {x | 0 < (WithLp.ofLp x).2}, f x ∂volume) +
      (∫⁻ x in (Metric.ball 0 R) ∩ {x | (WithLp.ofLp x).2 < 0}, f x ∂volume) +
      (∫⁻ x in (Metric.ball 0 R) ∩ {x | (WithLp.ofLp x).2 = 0}, f x ∂volume) := by
    conv_lhs => rw [h_decomp_ball]
    rw [lintegral_union h_meas3 h_disj2, lintegral_union h_meas2 h_disj1]

  have h_zero : ∫⁻ x in Metric.ball 0 R ∩ {x : GeneralizedGraphFull.EN m | (WithLp.ofLp x).2 = 0}, f x ∂volume = 0 :=
    setLIntegral_measure_zero _ _ (volume_equator_zero m R)

  rw [h_int_split, h_zero, add_zero]
  rw [lintegral_upperHalfBall_polar m R hR hm hf, lintegral_lowerHalfBall_polar m R hR hm hf]

  have h_upper_sub : ∀ r > 0, GeneralizedGraphFull.graph (upperHemisphereGraph m r) (baseBall m r) ⊆ {x | 0 < (WithLp.ofLp x).2} := by
    intro r _ x hx
    rcases hx with ⟨z, hz, rfl⟩
    have hz_norm : ‖z‖ < r := by rw [baseBall, Metric.mem_ball, dist_zero_right] at hz; exact hz
    have hz_sq_lt : ‖z‖^2 < r^2 := by nlinarith [norm_nonneg z]
    exact Real.sqrt_pos.mpr (sub_pos.mpr hz_sq_lt)

  have h_lower_sub : ∀ r > 0, GeneralizedGraphFull.graph (lowerHemisphereGraph m r) (baseBall m r) ⊆ {x | (WithLp.ofLp x).2 < 0} := by
    intro r _ x hx
    rcases hx with ⟨z, hz, rfl⟩
    have hz_norm : ‖z‖ < r := by rw [baseBall, Metric.mem_ball, dist_zero_right] at hz; exact hz
    have hz_sq_lt : ‖z‖^2 < r^2 := by nlinarith [norm_nonneg z]
    have h_pos : 0 < Real.sqrt (r^2 - ‖z‖^2) := Real.sqrt_pos.mpr (sub_pos.mpr hz_sq_lt)
    change -Real.sqrt (r^2 - ‖z‖^2) < 0
    linarith

  have h_upper_eq : ∀ r > 0, GeneralizedGraphFull.graph (upperHemisphereGraph m r) (baseBall m r) =
      ((Metric.sphere (0 : GeneralizedGraphFull.EN m) r) ∩ {x | 0 < (WithLp.ofLp x).2}) := by
    intro r hr
    ext x
    simp only [Set.mem_inter_iff, Metric.mem_sphere, dist_zero_right, Set.mem_ofPred_eq]
    constructor
    · intro hx
      have h_sub : 0 < (WithLp.ofLp x).2 := h_upper_sub r hr hx
      have h_union := sphere_eq_union_graphs m r hr
      have h_in_S : x ∈ Metric.sphere (0 : GeneralizedGraphFull.EN m) r := by
        rw [h_union]
        exact Or.inl (Or.inl hx)
      exact ⟨by rw [Metric.mem_sphere, dist_zero_right] at h_in_S; exact h_in_S, h_sub⟩
    · rintro ⟨h_norm, h_pos⟩
      have h_in_S : x ∈ Metric.sphere (0 : GeneralizedGraphFull.EN m) r := by rw [Metric.mem_sphere, dist_zero_right]; exact h_norm
      have h_union := sphere_eq_union_graphs m r hr
      rw [h_union] at h_in_S
      rcases h_in_S with (hxU | hxL) | hxE
      · exact hxU
      · have h_neg : (WithLp.ofLp x).2 < 0 := h_lower_sub r hr hxL
        linarith
      · have h_zero : (WithLp.ofLp x).2 = 0 := hxE.2
        linarith

  have h_lower_eq : ∀ r > 0, GeneralizedGraphFull.graph (lowerHemisphereGraph m r) (baseBall m r) =
      ((Metric.sphere (0 : GeneralizedGraphFull.EN m) r) ∩ {x | (WithLp.ofLp x).2 < 0}) := by
    intro r hr
    ext x
    simp only [Set.mem_inter_iff, Metric.mem_sphere, dist_zero_right, Set.mem_ofPred_eq]
    constructor
    · intro hx
      have h_sub : (WithLp.ofLp x).2 < 0 := h_lower_sub r hr hx
      have h_union := sphere_eq_union_graphs m r hr
      have h_in_S : x ∈ Metric.sphere (0 : GeneralizedGraphFull.EN m) r := by
        rw [h_union]
        exact Or.inl (Or.inr hx)
      exact ⟨by rw [Metric.mem_sphere, dist_zero_right] at h_in_S; exact h_in_S, h_sub⟩
    · rintro ⟨h_norm, h_neg⟩
      have h_in_S : x ∈ Metric.sphere (0 : GeneralizedGraphFull.EN m) r := by rw [Metric.mem_sphere, dist_zero_right]; exact h_norm
      have h_union := sphere_eq_union_graphs m r hr
      rw [h_union] at h_in_S
      rcases h_in_S with (hxU | hxL) | hxE
      · have h_pos : 0 < (WithLp.ofLp x).2 := h_upper_sub r hr hxU
        linarith
      · exact hxL
      · have h_zero : (WithLp.ofLp x).2 = 0 := hxE.2
        linarith

  have h_sph_eq : ∀ r ∈ Set.Ioo 0 R,
      ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, f x ∂μHE[m] =
      (∫⁻ x in GeneralizedGraphFull.graph (upperHemisphereGraph m r) (baseBall m r), f x ∂μHE[m]) +
      (∫⁻ x in GeneralizedGraphFull.graph (lowerHemisphereGraph m r) (baseBall m r), f x ∂μHE[m]) := by
    intro r hr
    have hr_pos : 0 < r := hr.1
    have h_meas1_S : MeasurableSet ((Metric.sphere (0 : GeneralizedGraphFull.EN m) r) ∩ {x | 0 < (WithLp.ofLp x).2}) :=
      isClosed_sphere.measurableSet.inter (measurableSet_lt measurable_const h_meas_coord)
    have h_meas2_S : MeasurableSet ((Metric.sphere (0 : GeneralizedGraphFull.EN m) r) ∩ {x | (WithLp.ofLp x).2 < 0}) :=
      isClosed_sphere.measurableSet.inter (measurableSet_lt h_meas_coord measurable_const)
    have h_meas3_S : MeasurableSet ((Metric.sphere (0 : GeneralizedGraphFull.EN m) r) ∩ {x | (WithLp.ofLp x).2 = 0}) :=
      isClosed_sphere.measurableSet.inter (measurableSet_eq_fun h_meas_coord measurable_const)

    have h_disj1_S : Disjoint ((Metric.sphere (0 : GeneralizedGraphFull.EN m) r) ∩ {x | 0 < (WithLp.ofLp x).2}) ((Metric.sphere (0 : GeneralizedGraphFull.EN m) r) ∩ {x | (WithLp.ofLp x).2 < 0}) := by
      rw [Set.disjoint_left]
      rintro x ⟨_, (hx1 : 0 < (WithLp.ofLp x).2)⟩ ⟨_, (hx2 : (WithLp.ofLp x).2 < 0)⟩
      linarith

    have h_disj2_S : Disjoint (((Metric.sphere (0 : GeneralizedGraphFull.EN m) r) ∩ {x | 0 < (WithLp.ofLp x).2}) ∪ ((Metric.sphere 0 r) ∩ {x | (WithLp.ofLp x).2 < 0})) ((Metric.sphere 0 r) ∩ {x | (WithLp.ofLp x).2 = 0}) := by
      rw [Set.disjoint_left]
      rintro x (⟨_, (hx1 : 0 < (WithLp.ofLp x).2)⟩ | ⟨_, (hx2 : (WithLp.ofLp x).2 < 0)⟩) ⟨_, (hx3 : (WithLp.ofLp x).2 = 0)⟩
      · linarith
      · linarith

    have h_decomp_S : Metric.sphere (0 : GeneralizedGraphFull.EN m) r =
        ((Metric.sphere 0 r) ∩ {x | 0 < (WithLp.ofLp x).2}) ∪
        ((Metric.sphere 0 r) ∩ {x | (WithLp.ofLp x).2 < 0}) ∪
        ((Metric.sphere 0 r) ∩ {x | (WithLp.ofLp x).2 = 0}) := by
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro hx
        rcases lt_trichotomy ((WithLp.ofLp x).2) 0 with h | h | h
        · exact Or.inl (Or.inr ⟨hx, h⟩)
        · exact Or.inr ⟨hx, h⟩
        · exact Or.inl (Or.inl ⟨hx, h⟩)
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx

    have h_int_S : ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, f x ∂μHE[m] =
        (∫⁻ x in (Metric.sphere 0 r) ∩ {x | 0 < (WithLp.ofLp x).2}, f x ∂μHE[m]) +
        (∫⁻ x in (Metric.sphere 0 r) ∩ {x | (WithLp.ofLp x).2 < 0}, f x ∂μHE[m]) +
        (∫⁻ x in (Metric.sphere 0 r) ∩ {x | (WithLp.ofLp x).2 = 0}, f x ∂μHE[m]) := by
      conv_lhs => rw [h_decomp_S]
      rw [lintegral_union h_meas3_S h_disj2_S, lintegral_union h_meas2_S h_disj1_S]

    have h_zero_E : ∫⁻ x in (Metric.sphere (0 : GeneralizedGraphFull.EN m) r) ∩ {x | (WithLp.ofLp x).2 = 0}, f x ∂μHE[m] = 0 := by
      exact setLIntegral_measure_zero _ _ (hausdorffMeasure_sphere_equator_zero m r hr_pos)

    rw [h_zero_E, add_zero] at h_int_S
    rw [← h_upper_eq r hr_pos, ← h_lower_eq r hr_pos] at h_int_S
    exact h_int_S

  have h_meas_U_int : Measurable (fun r ↦ ∫⁻ x in GeneralizedGraphFull.graph (upperHemisphereGraph m r) (baseBall m r), f x ∂μHE[m]) :=
    measurable_surface_integral_upperHemisphere m hm hf
  have h_meas_L_int : Measurable (fun r ↦ ∫⁻ x in GeneralizedGraphFull.graph (lowerHemisphereGraph m r) (baseBall m r), f x ∂μHE[m]) :=
    measurable_surface_integral_lowerHemisphere m hm hf

  rw [← lintegral_add_left h_meas_U_int]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro r hr
  exact (h_sph_eq r hr).symm

lemma disjoint_upper_lower_hemisphere_graphs (m : ℕ) (r : ℝ) (hr : 0 < r) :
    Disjoint (GeneralizedGraphFull.graph (upperHemisphereGraph m r) (baseBall m r))
             (GeneralizedGraphFull.graph (lowerHemisphereGraph m r) (baseBall m r)) := by
  rw [upperHemisphereGraph_eq_inter m r hr, lowerHemisphereGraph_eq_inter m r hr]
  rw [Set.disjoint_left]
  rintro x ⟨-, h1⟩ ⟨-, h2⟩
  simp only [Set.mem_ofPred_eq] at h1 h2
  linarith

lemma disjoint_hemispheres_equator (m : ℕ) (r : ℝ) (hr : 0 < r) :
    Disjoint (GeneralizedGraphFull.graph (upperHemisphereGraph m r) (baseBall m r) ∪
              GeneralizedGraphFull.graph (lowerHemisphereGraph m r) (baseBall m r))
             (Metric.sphere (0 : GeneralizedGraphFull.EN m) r ∩ {x | (WithLp.ofLp x).2 = 0}) := by
  rw [upperHemisphereGraph_eq_inter m r hr, lowerHemisphereGraph_eq_inter m r hr]
  rw [Set.disjoint_left]
  rintro x (⟨-, h1⟩ | ⟨-, h1⟩) ⟨-, h2⟩
  · simp only [Set.mem_ofPred_eq] at h1 h2
    linarith
  · simp only [Set.mem_ofPred_eq] at h1 h2
    linarith

lemma measurableSet_upperHemisphereGraph (m : ℕ) (r : ℝ) (hr : 0 < r) :
    MeasurableSet (GeneralizedGraphFull.graph (upperHemisphereGraph m r) (baseBall m r)) := by
  rw [upperHemisphereGraph_eq_inter m r hr]
  apply MeasurableSet.inter Metric.isClosed_sphere.measurableSet
  have h_eq : {x : GeneralizedGraphFull.EN m | 0 < (WithLp.ofLp x).2} =
      (fun x : GeneralizedGraphFull.EN m ↦ (WithLp.ofLp x).2) ⁻¹' Set.Ioi 0 := rfl
  rw [h_eq]
  apply measurableSet_preimage
  · apply Measurable.snd
    unfold WithLp.ofLp
    exact WithLp.measurable_ofLp 2 (GeneralizedGraphFull.EM m × ℝ)
  · exact measurableSet_Ioi

lemma measurableSet_lowerHemisphereGraph (m : ℕ) (r : ℝ) (hr : 0 < r) :
    MeasurableSet (GeneralizedGraphFull.graph (lowerHemisphereGraph m r) (baseBall m r)) := by
  rw [lowerHemisphereGraph_eq_inter m r hr]
  apply MeasurableSet.inter Metric.isClosed_sphere.measurableSet
  have h_eq : {x : GeneralizedGraphFull.EN m | (WithLp.ofLp x).2 < 0} =
      (fun x : GeneralizedGraphFull.EN m ↦ (WithLp.ofLp x).2) ⁻¹' Set.Iio 0 := rfl
  rw [h_eq]
  apply measurableSet_preimage
  · apply Measurable.snd
    unfold WithLp.ofLp
    exact WithLp.measurable_ofLp 2 (GeneralizedGraphFull.EM m × ℝ)
  · exact measurableSet_Iio

lemma measurableSet_sphere_equator (m : ℕ) (r : ℝ) :
    MeasurableSet (Metric.sphere (0 : GeneralizedGraphFull.EN m) r ∩ {x | (WithLp.ofLp x).2 = 0}) := by
  apply MeasurableSet.inter Metric.isClosed_sphere.measurableSet
  have h_eq : {x : GeneralizedGraphFull.EN m | (WithLp.ofLp x).2 = 0} =
      (fun x : GeneralizedGraphFull.EN m ↦ (WithLp.ofLp x).2) ⁻¹' {0} := rfl
  rw [h_eq]
  apply measurableSet_preimage
  · apply Measurable.snd
    unfold WithLp.ofLp
    exact WithLp.measurable_ofLp 2 (GeneralizedGraphFull.EM m × ℝ)
  · exact measurableSet_singleton 0


lemma lintegral_upperHemisphere_eq_indicator (m : ℕ) (r : ℝ) {φ : GeneralizedGraphFull.EN m → ENNReal} :
    ∫⁻ z in baseBall m r, φ (GeneralizedGraphFull.graphMap (upperHemisphereGraph m r) z) * ENNReal.ofReal (r / Real.sqrt (r ^ 2 - ‖z‖ ^ 2)) ∂volume =
    ∫⁻ z, {p : ℝ × GeneralizedGraphFull.EM m | ‖p.2‖ < p.1}.indicator (fun p ↦ φ (GeneralizedGraphFull.graphMap (upperHemisphereGraph m p.1) p.2) * ENNReal.ofReal (p.1 / Real.sqrt (p.1 ^ 2 - ‖p.2‖ ^ 2))) (r, z) ∂volume := by
  have h_base_meas : MeasurableSet (baseBall m r) := Metric.isOpen_ball.measurableSet
  rw [← lintegral_indicator h_base_meas]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ baseBall m r
  · have hz' : (r, z) ∈ {p : ℝ × GeneralizedGraphFull.EM m | ‖p.2‖ < p.1} := by
      have h_dist : dist z 0 < r := hz
      rw [dist_zero_right] at h_dist
      exact h_dist
    rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
  · have hz' : (r, z) ∉ {p : ℝ × GeneralizedGraphFull.EM m | ‖p.2‖ < p.1} := by
      intro h_contra
      have h_dist : dist z 0 < r := by
        rw [dist_zero_right]
        exact h_contra
      exact hz h_dist
    rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']

lemma lintegral_lowerHemisphere_eq_indicator (m : ℕ) (r : ℝ) {φ : GeneralizedGraphFull.EN m → ENNReal} :
    ∫⁻ z in baseBall m r, φ (GeneralizedGraphFull.graphMap (lowerHemisphereGraph m r) z) * ENNReal.ofReal (r / Real.sqrt (r ^ 2 - ‖z‖ ^ 2)) ∂volume =
    ∫⁻ z, {p : ℝ × GeneralizedGraphFull.EM m | ‖p.2‖ < p.1}.indicator (fun p ↦ φ (GeneralizedGraphFull.graphMap (lowerHemisphereGraph m p.1) p.2) * ENNReal.ofReal (p.1 / Real.sqrt (p.1 ^ 2 - ‖p.2‖ ^ 2))) (r, z) ∂volume := by
  have h_base_meas : MeasurableSet (baseBall m r) := Metric.isOpen_ball.measurableSet
  rw [← lintegral_indicator h_base_meas]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ baseBall m r
  · have hz' : (r, z) ∈ {p : ℝ × GeneralizedGraphFull.EM m | ‖p.2‖ < p.1} := by
      have h_dist : dist z 0 < r := hz
      rw [dist_zero_right] at h_dist
      exact h_dist
    rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
  · have hz' : (r, z) ∉ {p : ℝ × GeneralizedGraphFull.EM m | ‖p.2‖ < p.1} := by
      intro h_contra
      have h_dist : dist z 0 < r := by
        rw [dist_zero_right]
        exact h_contra
      exact hz h_dist
    rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']

lemma measurable_lintegral_upperHemisphere_indicator (m : ℕ) {φ : GeneralizedGraphFull.EN m → ENNReal} (hφ : Measurable φ) :
    Measurable (fun r ↦ ∫⁻ z, {p : ℝ × GeneralizedGraphFull.EM m | ‖p.2‖ < p.1}.indicator
      (fun p ↦ φ (GeneralizedGraphFull.graphMap (upperHemisphereGraph m p.1) p.2) *
        ENNReal.ofReal (p.1 / Real.sqrt (p.1^2 - ‖p.2‖^2))) (r, z) ∂volume) := by
  apply Measurable.lintegral_prod_right
  have h_set : MeasurableSet {p : ℝ × GeneralizedGraphFull.EM m | ‖p.2‖ < p.1} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_fst |>.measurableSet
  apply Measurable.indicator _ h_set
  apply Measurable.mul
  · have h_inner : Measurable (fun p : ℝ × GeneralizedGraphFull.EM m ↦
        WithLp.toLp 2 (p.2, Real.sqrt (p.1^2 - ‖p.2‖^2))) := by
      apply Continuous.measurable
      apply Continuous.comp (WithLp.prod_continuous_toLp 2 _ _)
      apply Continuous.prodMk continuous_snd
      apply Real.continuous_sqrt.comp
      apply Continuous.sub (continuous_fst.pow 2) ((continuous_norm.comp continuous_snd).pow 2)
    exact hφ.comp h_inner
  · apply ENNReal.continuous_ofReal.measurable.comp
    apply Measurable.div measurable_fst
    apply Real.continuous_sqrt.measurable.comp
    apply Measurable.sub (measurable_fst.pow_const 2) ((continuous_norm.measurable.comp measurable_snd).pow_const 2)

lemma measurable_lintegral_lowerHemisphere_indicator (m : ℕ) {φ : GeneralizedGraphFull.EN m → ENNReal} (hφ : Measurable φ) :
    Measurable (fun r ↦ ∫⁻ z, {p : ℝ × GeneralizedGraphFull.EM m | ‖p.2‖ < p.1}.indicator
      (fun p ↦ φ (GeneralizedGraphFull.graphMap (lowerHemisphereGraph m p.1) p.2) *
        ENNReal.ofReal (p.1 / Real.sqrt (p.1^2 - ‖p.2‖^2))) (r, z) ∂volume) := by
  apply Measurable.lintegral_prod_right
  have h_set : MeasurableSet {p : ℝ × GeneralizedGraphFull.EM m | ‖p.2‖ < p.1} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_fst |>.measurableSet
  apply Measurable.indicator _ h_set
  apply Measurable.mul
  · have h_inner : Measurable (fun p : ℝ × GeneralizedGraphFull.EM m ↦
        WithLp.toLp 2 (p.2, -Real.sqrt (p.1^2 - ‖p.2‖^2))) := by
      apply Continuous.measurable
      apply Continuous.comp (WithLp.prod_continuous_toLp 2 _ _)
      apply Continuous.prodMk continuous_snd
      apply Continuous.neg
      apply Real.continuous_sqrt.comp
      apply Continuous.sub (continuous_fst.pow 2) ((continuous_norm.comp continuous_snd).pow 2)
    exact hφ.comp h_inner
  · apply ENNReal.continuous_ofReal.measurable.comp
    apply Measurable.div measurable_fst
    apply Real.continuous_sqrt.measurable.comp
    apply Measurable.sub (measurable_fst.pow_const 2) ((continuous_norm.measurable.comp measurable_snd).pow_const 2)

lemma measurable_lintegral_sphere (m : ℕ) (hm : 0 < m) {φ : GeneralizedGraphFull.EN m → ENNReal}
    (hφ : Measurable φ) :
    Measurable (fun r ↦ ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, φ x ∂μHE[m]) := by
  have h_up_meas := measurable_lintegral_upperHemisphere_indicator m hφ
  have h_low_meas := measurable_lintegral_lowerHemisphere_indicator m hφ
  have h_eq : (fun r ↦ ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, φ x ∂μHE[m]) =
      (fun r ↦ ({0} : Set ℝ).indicator (fun _ ↦ ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) 0, φ x ∂μHE[m]) r +
        ({0}ᶜ : Set ℝ).indicator (fun r ↦ (∫⁻ z, {p : ℝ × GeneralizedGraphFull.EM m | ‖p.2‖ < p.1}.indicator
          (fun p ↦ φ (GeneralizedGraphFull.graphMap (upperHemisphereGraph m p.1) p.2) *
            ENNReal.ofReal (p.1 / Real.sqrt (p.1^2 - ‖p.2‖^2))) (r, z) ∂volume) +
        (∫⁻ z, {p : ℝ × GeneralizedGraphFull.EM m | ‖p.2‖ < p.1}.indicator
          (fun p ↦ φ (GeneralizedGraphFull.graphMap (lowerHemisphereGraph m p.1) p.2) *
            ENNReal.ofReal (p.1 / Real.sqrt (p.1^2 - ‖p.2‖^2))) (r, z) ∂volume)) r) := by
    ext r
    by_cases hr_eq : r = 0
    · rw [hr_eq]
      have h_zero_mem : (0 : ℝ) ∈ ({0} : Set ℝ) := Set.mem_singleton 0
      have h_zero_not_mem : (0 : ℝ) ∉ ({0}ᶜ : Set ℝ) := by
        exact notMem_compl_iff.mpr h_zero_mem
      rw [Set.indicator_of_mem h_zero_mem]
      rw [Set.indicator_of_notMem h_zero_not_mem]
      rw [add_zero]
    · have h_r_not_mem : r ∉ ({0} : Set ℝ) := hr_eq
      have h_r_mem : r ∈ ({0}ᶜ : Set ℝ) := h_r_not_mem
      rw [Set.indicator_of_notMem h_r_not_mem]
      rw [Set.indicator_of_mem h_r_mem]
      rw [zero_add]
      rcases lt_or_gt_of_ne hr_eq with hr_lt | hr
      · have h_empty : Metric.sphere (0 : GeneralizedGraphFull.EN m) r = ∅ := by
          ext x
          simp only [Metric.mem_sphere, dist_zero_right, Set.mem_empty_iff_false, iff_false]
          intro hx
          have h_norm : 0 ≤ ‖x‖ := norm_nonneg x
          linarith
        have h_lhs : ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, φ x ∂μHE[m] = 0 := by
          rw [h_empty, setLIntegral_empty]
        have h_rhs_up : ∫⁻ z, {p : ℝ × GeneralizedGraphFull.EM m | ‖p.2‖ < p.1}.indicator (fun p ↦ φ (GeneralizedGraphFull.graphMap (upperHemisphereGraph m p.1) p.2) * ENNReal.ofReal (p.1 / Real.sqrt (p.1 ^ 2 - ‖p.2‖ ^ 2))) (r, z) ∂volume = 0 := by
          have h_fun_zero : (fun z ↦ {p : ℝ × GeneralizedGraphFull.EM m | ‖p.2‖ < p.1}.indicator (fun p ↦ φ (GeneralizedGraphFull.graphMap (upperHemisphereGraph m p.1) p.2) * ENNReal.ofReal (p.1 / Real.sqrt (p.1 ^ 2 - ‖p.2‖ ^ 2))) (r, z)) = 0 := by
            ext z
            have hz : (r, z) ∉ {p : ℝ × GeneralizedGraphFull.EM m | ‖p.2‖ < p.1} := by
              intro h_contra
              simp only [Set.mem_ofPred_eq] at h_contra
              have h_norm : 0 ≤ ‖z‖ := norm_nonneg z
              linarith
            change {p : ℝ × GeneralizedGraphFull.EM m | ‖p.2‖ < p.1}.indicator _ (r, z) = 0
            rw [Set.indicator_of_notMem hz]
          erw [h_fun_zero, lintegral_zero]
        have h_rhs_low : ∫⁻ z, {p : ℝ × GeneralizedGraphFull.EM m | ‖p.2‖ < p.1}.indicator (fun p ↦ φ (GeneralizedGraphFull.graphMap (lowerHemisphereGraph m p.1) p.2) * ENNReal.ofReal (p.1 / Real.sqrt (p.1 ^ 2 - ‖p.2‖ ^ 2))) (r, z) ∂volume = 0 := by
          have h_fun_zero : (fun z ↦ {p : ℝ × GeneralizedGraphFull.EM m | ‖p.2‖ < p.1}.indicator (fun p ↦ φ (GeneralizedGraphFull.graphMap (lowerHemisphereGraph m p.1) p.2) * ENNReal.ofReal (p.1 / Real.sqrt (p.1 ^ 2 - ‖p.2‖ ^ 2))) (r, z)) = 0 := by
            ext z
            have hz : (r, z) ∉ {p : ℝ × GeneralizedGraphFull.EM m | ‖p.2‖ < p.1} := by
              intro h_contra
              simp only [Set.mem_ofPred_eq] at h_contra
              have h_norm : 0 ≤ ‖z‖ := norm_nonneg z
              linarith
            change {p : ℝ × GeneralizedGraphFull.EM m | ‖p.2‖ < p.1}.indicator _ (r, z) = 0
            rw [Set.indicator_of_notMem hz]
          erw [h_fun_zero, lintegral_zero]
        rw [h_lhs, h_rhs_up, h_rhs_low, add_zero]
      · have h_eq_zero : ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r ∩ {x | (WithLp.ofLp x).2 = 0}, φ x ∂μHE[m] = 0 := by
          have h_meas_zero : μHE[m] (Metric.sphere (0 : GeneralizedGraphFull.EN m) r ∩ {x | (WithLp.ofLp x).2 = 0}) = 0 :=
            hausdorffMeasure_sphere_equator_zero m r hr
          exact setLIntegral_measure_zero _ _ h_meas_zero
        rw [sphere_eq_union_graphs m r hr]
        rw [lintegral_union (measurableSet_sphere_equator m r) (disjoint_hemispheres_equator m r hr)]
        rw [lintegral_union (measurableSet_lowerHemisphereGraph m r hr) (disjoint_upper_lower_hemisphere_graphs m r hr)]
        rw [surface_integral_upperHemisphere m r hr hm hφ, surface_integral_lowerHemisphere m r hr hm hφ]
        rw [lintegral_upperHemisphere_eq_indicator m r, lintegral_lowerHemisphere_eq_indicator m r]
        rw [h_eq_zero, add_zero]
  rw [h_eq]
  apply Measurable.add
  · exact Measurable.indicator measurable_const (measurableSet_singleton 0)
  · exact Measurable.indicator (Measurable.add h_up_meas h_low_meas) (measurableSet_singleton 0).compl

lemma integral_ball_polar_EN (m : ℕ) (R : ℝ) (hR : 0 < R) (hm : 0 < m)
    (f : GeneralizedGraphFull.EN m → ℝ) (hf_int : IntegrableOn f (Metric.ball 0 R)) :
    ∫ x in Metric.ball (0 : GeneralizedGraphFull.EN m) R, f x ∂volume =
    ∫ r in Set.Ioo 0 R, ∫ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, f x ∂μHE[m] := by
  have h_meas : AEStronglyMeasurable f (volume.restrict (Metric.ball 0 R)) := hf_int.1
  let g := h_meas.mk f
  have hg_smeas : StronglyMeasurable g := h_meas.stronglyMeasurable_mk
  have hg_meas : Measurable g := hg_smeas.measurable
  have hfg : f =ᵐ[volume.restrict (Metric.ball 0 R)] g := h_meas.ae_eq_mk
  have h_LHS : ∫ x in Metric.ball (0 : GeneralizedGraphFull.EN m) R, f x ∂volume =
               ∫ x in Metric.ball (0 : GeneralizedGraphFull.EN m) R, g x ∂volume :=
    integral_congr_ae hfg
  rw [h_LHS]
  have hg_int : IntegrableOn g (Metric.ball 0 R) := Integrable.congr hf_int hfg
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg_int]
  have hg_pos_meas : Measurable (fun x ↦ ENNReal.ofReal (g x)) :=
    ENNReal.measurable_ofReal.comp hg_meas
  have hg_neg_meas : Measurable (fun x ↦ ENNReal.ofReal (-g x)) :=
    ENNReal.measurable_ofReal.comp hg_meas.neg
  have hg_norm_meas : Measurable (fun x ↦ ‖g x‖ₑ) := hg_meas.enorm
  rw [lintegral_ball_polar_EN m R hR hm hg_pos_meas,
      lintegral_ball_polar_EN m R hR hm hg_neg_meas]
  have h_norm_fin : ∫⁻ x in Metric.ball (0 : GeneralizedGraphFull.EN m) R, ‖g x‖ₑ ∂volume < ⊤ :=
    hg_int.2
  rw [lintegral_ball_polar_EN m R hR hm hg_norm_meas] at h_norm_fin
  have hG_pos_meas : Measurable (fun r ↦ ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, ENNReal.ofReal (g x) ∂μHE[m]) :=
    measurable_lintegral_sphere m hm hg_pos_meas
  have hG_neg_meas : Measurable (fun r ↦ ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, ENNReal.ofReal (-g x) ∂μHE[m]) :=
    measurable_lintegral_sphere m hm hg_neg_meas
  have hG_norm_meas : Measurable (fun r ↦ ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, ‖g x‖ₑ ∂μHE[m]) :=
    measurable_lintegral_sphere m hm hg_norm_meas
  have hG_pos_le : ∀ r, ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, ENNReal.ofReal (g x) ∂μHE[m] ≤
      ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, ‖g x‖ₑ ∂μHE[m] := fun r ↦
    lintegral_mono (fun x ↦ Real.ofReal_le_enorm (g x))
  have hG_neg_le : ∀ r, ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, ENNReal.ofReal (-g x) ∂μHE[m] ≤
      ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, ‖g x‖ₑ ∂μHE[m] := fun r ↦
    lintegral_mono (fun x ↦ (Real.ofReal_le_enorm (-g x)).trans (by simp [enorm_neg]))
  have h_pos_fin : ∫⁻ r in Set.Ioo 0 R, ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, ENNReal.ofReal (g x) ∂μHE[m] ∂volume < ⊤ :=
    lt_of_le_of_lt (lintegral_mono hG_pos_le) h_norm_fin
  have h_neg_fin : ∫⁻ r in Set.Ioo 0 R, ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, ENNReal.ofReal (-g x) ∂μHE[m] ∂volume < ⊤ :=
    lt_of_le_of_lt (lintegral_mono hG_neg_le) h_norm_fin
  have h_pos_ae : ∀ᵐ r ∂(volume.restrict (Set.Ioo 0 R)), ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, ENNReal.ofReal (g x) ∂μHE[m] < ⊤ :=
    ae_lt_top hG_pos_meas h_pos_fin.ne
  have h_neg_ae : ∀ᵐ r ∂(volume.restrict (Set.Ioo 0 R)), ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, ENNReal.ofReal (-g x) ∂μHE[m] < ⊤ :=
    ae_lt_top hG_neg_meas h_neg_fin.ne
  rw [show (∫⁻ r in Set.Ioo 0 R, ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, ENNReal.ofReal (g x) ∂μHE[m] ∂volume).toReal =
      ∫ r in Set.Ioo 0 R, (∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, ENNReal.ofReal (g x) ∂μHE[m]).toReal ∂volume
      from (integral_toReal hG_pos_meas.aemeasurable h_pos_ae).symm,
    show (∫⁻ r in Set.Ioo 0 R, ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, ENNReal.ofReal (-g x) ∂μHE[m] ∂volume).toReal =
      ∫ r in Set.Ioo 0 R, (∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, ENNReal.ofReal (-g x) ∂μHE[m]).toReal ∂volume
      from (integral_toReal hG_neg_meas.aemeasurable h_neg_ae).symm]
  have h_pos_int : Integrable (fun r ↦ (∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, ENNReal.ofReal (g x) ∂μHE[m]).toReal) (volume.restrict (Set.Ioo 0 R)) :=
    integrable_toReal_of_lintegral_ne_top hG_pos_meas.aemeasurable h_pos_fin.ne
  have h_neg_int : Integrable (fun r ↦ (∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, ENNReal.ofReal (-g x) ∂μHE[m]).toReal) (volume.restrict (Set.Ioo 0 R)) :=
    integrable_toReal_of_lintegral_ne_top hG_neg_meas.aemeasurable h_neg_fin.ne
  rw [← integral_sub h_pos_int h_neg_int]
  have h_norm_ae : ∀ᵐ r ∂(volume.restrict (Set.Ioo 0 R)), ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, ‖g x‖ₑ ∂μHE[m] < ⊤ :=
    ae_lt_top hG_norm_meas h_norm_fin.ne
  have h_RHS : ∫ r in Set.Ioo 0 R, ∫ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, f x ∂μHE[m] ∂volume =
               ∫ r in Set.Ioo 0 R, ∫ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r, g x ∂μHE[m] ∂volume := by
    apply integral_congr_ae
    obtain ⟨N, hN_sup, hN_meas, hN_null⟩ :=
      exists_measurable_superset_of_null (ae_iff.mp hfg)
    have hN_ind_meas : Measurable (N.indicator (fun _ ↦ (1 : ENNReal))) :=
      Measurable.indicator measurable_const hN_meas
    have hN_int : ∫⁻ r in Set.Ioo 0 R, ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r,
        N.indicator (fun _ ↦ (1 : ENNReal)) x ∂μHE[m] ∂volume = 0 := by
      erw [← lintegral_ball_polar_EN m R hR hm hN_ind_meas, lintegral_indicator_one hN_meas]
      exact hN_null
    have h_meas_inner : Measurable (fun r ↦ ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r,
        N.indicator (fun _ ↦ (1 : ENNReal)) x ∂μHE[m]) :=
      measurable_lintegral_sphere m hm hN_ind_meas
    have h_ae_zero : (fun r ↦ ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r,
        N.indicator (fun _ ↦ (1 : ENNReal)) x ∂μHE[m]) =ᵐ[volume.restrict (Set.Ioo 0 R)] 0 :=
      (lintegral_eq_zero_iff h_meas_inner).mp hN_int
    filter_upwards [h_ae_zero] with r
      (hr : ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN m) r,
        N.indicator (fun _ ↦ (1 : ENNReal)) x ∂μHE[m] = 0)
    apply integral_congr_ae
    erw [lintegral_indicator_one hN_meas] at hr
    exact ae_iff.mpr (measure_mono_null (fun x hx ↦ hN_sup hx) hr)
  rw [h_RHS]
  apply integral_congr_ae
  filter_upwards [h_norm_ae] with r hr
  have hg_int_r : Integrable g (μHE[m].restrict (Metric.sphere (0 : GeneralizedGraphFull.EN m) r)) :=
    ⟨hg_smeas.aestronglyMeasurable, hr⟩
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg_int_r).symm

lemma integral_ball_polar_transfer (R : ℝ) (hR : 0 < R) (f : E → ℝ) (hf_int : IntegrableOn f (Metric.ball 0 R)) :
    ∫ y in Metric.ball (0 : E) R, f y =
    ∫ r in Set.Ioo 0 R, ∫ y in sphere (0 : E) r, f y ∂surfaceArea := by
  let fEN : GeneralizedGraphFull.EN 2 → ℝ := fun y ↦ f (E_to_EN2.symm y)
  have h_ball : E_to_EN2 ⁻¹' Metric.ball (0 : GeneralizedGraphFull.EN 2) R =
      Metric.ball (0 : E) R := by
    ext x
    simp [Metric.mem_ball, dist_eq_norm]
  have h_embed : MeasurableEmbedding E_to_EN2 := E_to_EN2.toHomeomorph.measurableEmbedding
  have hfEN_int : IntegrableOn fEN (Metric.ball (0 : GeneralizedGraphFull.EN 2) R) := by
    rw [← E_to_EN2.measurePreserving.integrableOn_comp_preimage h_embed]
    rw [h_ball]
    have hfun : fEN ∘ E_to_EN2 = f := by
      funext x
      simp [fEN]
    rw [hfun]
    exact hf_int
  have h_volume_integral :
      ∫ y in Metric.ball (0 : E) R, f y =
        ∫ y in Metric.ball (0 : GeneralizedGraphFull.EN 2) R, fEN y := by
    have h := E_to_EN2.measurePreserving.setIntegral_preimage_emb h_embed fEN
      (Metric.ball (0 : GeneralizedGraphFull.EN 2) R)
    simpa [fEN, h_ball] using h
  have h_surface_preserving :
      MeasurePreserving E_to_EN2 surfaceArea
        (μHE[2] : Measure (GeneralizedGraphFull.EN 2)) := by
    refine ⟨E_to_EN2.continuous.measurable, ?_⟩
    unfold surfaceArea
    have h := E_to_EN2.isometry.map_euclideanHausdorffMeasure (d := 2)
    rw [Set.range_eq_univ.mpr E_to_EN2.surjective, Measure.restrict_univ] at h
    exact h
  have h_sphere_integral (r : ℝ) :
      ∫ y in sphere (0 : E) r, f y ∂surfaceArea =
        ∫ y in sphere (0 : GeneralizedGraphFull.EN 2) r, fEN y ∂μHE[2] := by
    have h_sphere : E_to_EN2 ⁻¹' sphere (0 : GeneralizedGraphFull.EN 2) r =
        sphere (0 : E) r := by
      ext x
      simp [Metric.mem_sphere, dist_eq_norm]
    have h := h_surface_preserving.setIntegral_preimage_emb h_embed fEN
      (sphere (0 : GeneralizedGraphFull.EN 2) r)
    simpa [fEN, h_sphere] using h
  calc
    ∫ y in Metric.ball (0 : E) R, f y =
        ∫ y in Metric.ball (0 : GeneralizedGraphFull.EN 2) R, fEN y := h_volume_integral
    _ = ∫ r in Set.Ioo 0 R,
        ∫ y in sphere (0 : GeneralizedGraphFull.EN 2) r, fEN y ∂μHE[2] :=
      integral_ball_polar_EN 2 R hR (by decide) fEN hfEN_int
    _ = ∫ r in Set.Ioo 0 R, ∫ y in sphere (0 : E) r, f y ∂surfaceArea := by
      exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ (h_sphere_integral r).symm

lemma integral_ball_polar (R : ℝ) (f : E → ℝ) (hf_int : IntegrableOn f (Metric.ball 0 R)) :
    ∫ y in Metric.ball (0 : E) R, f y =
    ∫ r in Set.Ioo 0 R, ∫ y in sphere (0 : E) r, f y ∂surfaceArea := by
  by_cases hR : 0 < R
  · exact integral_ball_polar_transfer R hR f hf_int
  · have h_ball : Metric.ball (0 : E) R = ∅ := Metric.ball_eq_empty.mpr (not_lt.mp hR)
    have h_Ioo : Set.Ioo 0 R = ∅ := Set.Ioo_eq_empty (by exact Not.imp hR fun a ↦ a)
    rw [h_ball, h_Ioo, setIntegral_empty, setIntegral_empty]
----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------

/-! ### Sphere-to-disk integral collapse

For a continuous function that depends only on the horizontal coordinates (the `EM 2`
component), the sphere integral collapses to twice a weighted disk integral.  This is the
key geometric ingredient for the method of descent (Kirchhoff 3D → Poisson 2D). -/

/-- **Lintegral sphere decomposition.** The lintegral of a measurable function over
`sphere 0 r` in `EN 2` equals the sum of the upper and lower hemisphere lintegrals. -/
lemma lintegral_sphere_eq_upper_add_lower (r : ℝ) (hr : 0 < r)
    {g : GeneralizedGraphFull.EN 2 → ENNReal} (hg : Measurable g) :
    ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN 2) r, g x ∂μHE[2] =
    (∫⁻ z in baseBall 2 r,
      g (GeneralizedGraphFull.graphMap (upperHemisphereGraph 2 r) z) *
        ENNReal.ofReal (r / Real.sqrt (r ^ 2 - ‖z‖ ^ 2)) ∂volume) +
    (∫⁻ z in baseBall 2 r,
      g (GeneralizedGraphFull.graphMap (lowerHemisphereGraph 2 r) z) *
        ENNReal.ofReal (r / Real.sqrt (r ^ 2 - ‖z‖ ^ 2)) ∂volume) := by
  have hm : (0 : ℕ) < 2 := by decide
  rw [sphere_eq_union_graphs 2 r hr]
  rw [lintegral_union (measurableSet_sphere_equator 2 r) (disjoint_hemispheres_equator 2 r hr)]
  rw [lintegral_union (measurableSet_lowerHemisphereGraph 2 r hr)
    (disjoint_upper_lower_hemisphere_graphs 2 r hr)]
  rw [surface_integral_upperHemisphere 2 r hr hm hg,
    surface_integral_lowerHemisphere 2 r hr hm hg]
  have h_eq_zero : ∫⁻ x in (Metric.sphere (0 : GeneralizedGraphFull.EN 2) r) ∩
      {x | (WithLp.ofLp x).2 = 0}, g x ∂μHE[2] = 0 :=
    setLIntegral_measure_zero _ _ (hausdorffMeasure_sphere_equator_zero 2 r hr)
  rw [h_eq_zero, add_zero]

/-- For the upper hemisphere, the first component of `graphMap` is the base point `z`. -/
lemma graphMap_upper_fst (r : ℝ) (z : GeneralizedGraphFull.EM 2) :
    (WithLp.ofLp (GeneralizedGraphFull.graphMap (upperHemisphereGraph 2 r) z)).1 = z := rfl

/-- For the lower hemisphere, the first component of `graphMap` is the base point `z`. -/
lemma graphMap_lower_fst (r : ℝ) (z : GeneralizedGraphFull.EM 2) :
    (WithLp.ofLp (GeneralizedGraphFull.graphMap (lowerHemisphereGraph 2 r) z)).1 = z := rfl

/-- **Lintegral sphere-to-disk collapse for horizontal functions.**
When `g` depends only on the horizontal coordinate, the sphere lintegral equals
twice the weighted disk lintegral. -/
lemma lintegral_sphere_horizontal_collapse (r : ℝ) (hr : 0 < r)
    {h : GeneralizedGraphFull.EM 2 → ENNReal} (hh : Measurable h) :
    ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN 2) r,
      h ((WithLp.ofLp x).1) ∂μHE[2] =
    2 * ∫⁻ z in baseBall 2 r,
      h z * ENNReal.ofReal (r / Real.sqrt (r ^ 2 - ‖z‖ ^ 2)) ∂volume := by
  have hg : Measurable (fun x : GeneralizedGraphFull.EN 2 ↦ h ((WithLp.ofLp x).1)) := by
    exact hh.comp ((continuous_fst.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GeneralizedGraphFull.EM 2) ℝ).continuous).measurable)
  rw [lintegral_sphere_eq_upper_add_lower r hr hg]
  have h_up : ∀ z : GeneralizedGraphFull.EM 2,
      h ((WithLp.ofLp (GeneralizedGraphFull.graphMap (upperHemisphereGraph 2 r) z)).1) = h z :=
    fun z ↦ by rw [graphMap_upper_fst]
  have h_lo : ∀ z : GeneralizedGraphFull.EM 2,
      h ((WithLp.ofLp (GeneralizedGraphFull.graphMap (lowerHemisphereGraph 2 r) z)).1) = h z :=
    fun z ↦ by rw [graphMap_lower_fst]
  simp_rw [h_up, h_lo, two_mul]

/-- The measure of `sphere 0 r` in `EN 2` under `μHE[2]` is finite for `r > 0`. -/
lemma muHE_sphere_lt_top_EN2 (r : ℝ) (hr : 0 < r) :
    μHE[2] (Metric.sphere (0 : GeneralizedGraphFull.EN 2) r) < ⊤ := by
  -- Transport via the isometry E_to_EN2
  have h_map : Measure.map E_to_EN2 surfaceArea =
      (μHE[2] : Measure (GeneralizedGraphFull.EN 2)) := by
    unfold surfaceArea
    have h := E_to_EN2.isometry.map_euclideanHausdorffMeasure (d := 2)
    rwa [Set.range_eq_univ.mpr E_to_EN2.surjective, Measure.restrict_univ] at h
  have h_pre : E_to_EN2 ⁻¹' Metric.sphere (0 : GeneralizedGraphFull.EN 2) r =
      Metric.sphere (0 : E) r := by
    ext x; simp [Metric.mem_sphere, dist_eq_norm]
  calc μHE[2] (Metric.sphere (0 : GeneralizedGraphFull.EN 2) r)
      = Measure.map E_to_EN2 surfaceArea (Metric.sphere 0 r) := by rw [h_map]
    _ = surfaceArea (E_to_EN2 ⁻¹' Metric.sphere 0 r) :=
        Measure.map_apply E_to_EN2.continuous.measurable isClosed_sphere.measurableSet
    _ = surfaceArea (Metric.sphere (0 : E) r) := by rw [h_pre]
    _ < ⊤ := surfaceArea_sphere_lt_top 0 hr

/-- Auxiliary: product `ENNReal.ofReal(a) * ENNReal.ofReal(b) = ENNReal.ofReal(a * b)`
when `b ≥ 0`. -/
private lemma ofReal_mul_ofReal_of_nonneg_right (a b : ℝ) (hb : 0 ≤ b) :
    ENNReal.ofReal a * ENNReal.ofReal b = ENNReal.ofReal (a * b) := by
  by_cases ha : 0 ≤ a
  · rw [← ENNReal.ofReal_mul ha]
  · push_neg at ha
    have : ENNReal.ofReal a = 0 := ENNReal.ofReal_eq_zero.mpr ha.le
    rw [this, zero_mul, ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg ha.le hb)]

/-- Auxiliary: `ENNReal.ofReal(-a) * ENNReal.ofReal(b) = ENNReal.ofReal(-(a * b))` when `b ≥ 0`. -/
private lemma ofReal_neg_mul_ofReal_of_nonneg_right (a b : ℝ) (hb : 0 ≤ b) :
    ENNReal.ofReal (-a) * ENNReal.ofReal b = ENNReal.ofReal (-(a * b)) := by
  rw [ofReal_mul_ofReal_of_nonneg_right (-a) b hb, neg_mul]

set_option maxHeartbeats 3200000 in
/-- Bochner sphere-to-disk collapse for continuous horizontal functions on EN 2. -/
lemma integral_sphere_horizontal_collapse_EN2 (r : ℝ) (hr : 0 < r)
    {G : GeneralizedGraphFull.EM 2 → ℝ} (hG : Continuous G) :
    ∫ x in Metric.sphere (0 : GeneralizedGraphFull.EN 2) r,
      G ((WithLp.ofLp x).1) ∂μHE[2] =
    2 * ∫ z in baseBall 2 r,
      G z * (r / Real.sqrt (r ^ 2 - ‖z‖ ^ 2)) := by
  -- Abbreviations (use `let` to keep them transparent)
  let g : GeneralizedGraphFull.EN 2 → ℝ := fun x ↦ G ((WithLp.ofLp x).1)
  let w : GeneralizedGraphFull.EM 2 → ℝ := fun z ↦ r / Real.sqrt (r ^ 2 - ‖z‖ ^ 2)
  let F : GeneralizedGraphFull.EM 2 → ℝ := fun z ↦ G z * w z
  -- Continuity / measurability
  have hg_cont : Continuous g := hG.comp (continuous_fst.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GeneralizedGraphFull.EM 2) ℝ).continuous)
  have hG_meas : Measurable G := hG.measurable
  have hw_meas : Measurable w :=
    measurable_const.div (continuous_sqrt.measurable.comp
      (measurable_const.sub (measurable_norm.pow_const 2)))
  have hF_meas : Measurable F := hG_meas.mul hw_meas
  have hw_nonneg : ∀ z : GeneralizedGraphFull.EM 2, 0 ≤ w z :=
    fun _ ↦ div_nonneg hr.le (Real.sqrt_nonneg _)
  -- Integrability on sphere (continuous on compact with finite measure)
  have h_meas_sphere : MeasurableSet (Metric.sphere (0 : GeneralizedGraphFull.EN 2) r) :=
    isClosed_sphere.measurableSet
  have hg_int : IntegrableOn g (Metric.sphere (0 : GeneralizedGraphFull.EN 2) r) μHE[2] := by
    obtain ⟨C, hC⟩ := (isCompact_sphere (0 : GeneralizedGraphFull.EN 2) r).exists_bound_of_continuousOn
      hg_cont.continuousOn
    exact IntegrableOn.of_bound (muHE_sphere_lt_top_EN2 r hr)
      (hg_cont.continuousOn.aestronglyMeasurable h_meas_sphere) C
      (by filter_upwards [ae_restrict_mem h_meas_sphere] with x hx using hC x hx)
  -- lintegral identities via horizontal collapse
  have hG_pos_meas : Measurable (fun z : GeneralizedGraphFull.EM 2 ↦
      ENNReal.ofReal (G z)) := ENNReal.measurable_ofReal.comp hG_meas
  have hG_neg_meas : Measurable (fun z : GeneralizedGraphFull.EM 2 ↦
      ENNReal.ofReal (-G z)) := ENNReal.measurable_ofReal.comp hG_meas.neg
  -- Show: sphere pos lintegral = 2 * ball pos lintegral (for F)
  have h_pos_lint : ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN 2) r,
      ENNReal.ofReal (g x) ∂μHE[2] =
    2 * ∫⁻ z in baseBall 2 r, ENNReal.ofReal (F z) ∂volume := by
    have h1 := lintegral_sphere_horizontal_collapse r hr hG_pos_meas
    -- h1 : ∫⁻ in sphere, (ofReal ∘ G)(fst x) = 2 * ∫⁻ in ball, (ofReal ∘ G)(z) * ofReal(w z)
    -- LHS of h1 = our LHS since ofReal(G(fst x)) = ofReal(g x) by def
    -- RHS: rewrite ofReal(G z) * ofReal(w z) = ofReal(G z * w z) = ofReal(F z)
    rw [show (fun x : GeneralizedGraphFull.EN 2 ↦ ENNReal.ofReal (g x)) =
      (fun x ↦ (fun z : GeneralizedGraphFull.EM 2 ↦ ENNReal.ofReal (G z)) ((WithLp.ofLp x).1))
      from rfl] at h1 ⊢
    rw [h1]; congr 1
    exact lintegral_congr_ae (Eventually.of_forall fun z ↦
      ofReal_mul_ofReal_of_nonneg_right (G z) (w z) (hw_nonneg z))
  -- Same for neg part
  have h_neg_lint : ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN 2) r,
      ENNReal.ofReal (-g x) ∂μHE[2] =
    2 * ∫⁻ z in baseBall 2 r, ENNReal.ofReal (-F z) ∂volume := by
    have h1 := lintegral_sphere_horizontal_collapse r hr hG_neg_meas
    rw [show (fun x : GeneralizedGraphFull.EN 2 ↦ ENNReal.ofReal (-g x)) =
      (fun x ↦ (fun z : GeneralizedGraphFull.EM 2 ↦ ENNReal.ofReal (-G z)) ((WithLp.ofLp x).1))
      from rfl] at h1 ⊢
    rw [h1]; congr 1
    exact lintegral_congr_ae (Eventually.of_forall fun z ↦
      ofReal_neg_mul_ofReal_of_nonneg_right (G z) (w z) (hw_nonneg z))
  -- Finiteness: sphere enorm < ⊤ → pos/neg < ⊤ → ball pos/neg < ⊤
  have h_enorm_fin := hg_int.2
  have h_pos_fin : ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN 2) r,
      ENNReal.ofReal (g x) ∂μHE[2] < ⊤ :=
    (lintegral_mono fun x ↦ Real.ofReal_le_enorm (g x)).trans_lt h_enorm_fin
  have h_neg_fin : ∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN 2) r,
      ENNReal.ofReal (-g x) ∂μHE[2] < ⊤ :=
    (lintegral_mono fun x ↦ (Real.ofReal_le_enorm (-g x)).trans
      (by simp [enorm_neg])).trans_lt h_enorm_fin
  have h_ball_pos_fin : ∫⁻ z in baseBall 2 r, ENNReal.ofReal (F z) ∂volume < ⊤ := by
    have h2 : 2 * ∫⁻ z in baseBall 2 r, ENNReal.ofReal (F z) ∂volume < ⊤ :=
      h_pos_lint ▸ h_pos_fin
    rcases (ENNReal.mul_lt_top_iff.mp h2) with ⟨_, hb⟩ | h0 | h0
    · exact hb
    · simp at h0
    · rw [h0]; exact ENNReal.zero_lt_top
  have h_ball_neg_fin : ∫⁻ z in baseBall 2 r, ENNReal.ofReal (-F z) ∂volume < ⊤ := by
    have h2 : 2 * ∫⁻ z in baseBall 2 r, ENNReal.ofReal (-F z) ∂volume < ⊤ :=
      h_neg_lint ▸ h_neg_fin
    rcases (ENNReal.mul_lt_top_iff.mp h2) with ⟨_, hb⟩ | h0 | h0
    · exact hb
    · simp at h0
    · rw [h0]; exact ENNReal.zero_lt_top
  -- Integrability of F on ball
  have hF_int : IntegrableOn F (baseBall 2 r) volume := by
    refine ⟨hF_meas.aestronglyMeasurable.restrict, ?_⟩
    -- HasFiniteIntegral: ∫⁻ ‖F z‖ₑ < ⊤
    -- Use: ‖a‖ₑ = ofReal|a| ≤ ofReal(a) + ofReal(-a) for any a : ℝ
    have h_enorm_bound : ∀ a : ℝ, ‖a‖ₑ ≤ ENNReal.ofReal a + ENNReal.ofReal (-a) := by
      intro a
      rw [Real.enorm_eq_ofReal_abs]
      by_cases ha : 0 ≤ a
      · rw [abs_of_nonneg ha]; exact le_add_right le_rfl
      · push_neg at ha; rw [abs_of_neg ha]; exact le_add_left le_rfl
    calc ∫⁻ z in baseBall 2 r, ‖F z‖ₑ ∂volume
        ≤ ∫⁻ z in baseBall 2 r, (ENNReal.ofReal (F z) + ENNReal.ofReal (-F z)) ∂volume :=
          lintegral_mono fun z ↦ h_enorm_bound (F z)
      _ = ∫⁻ z in baseBall 2 r, ENNReal.ofReal (F z) ∂volume +
          ∫⁻ z in baseBall 2 r, ENNReal.ofReal (-F z) ∂volume :=
          lintegral_add_left (ENNReal.measurable_ofReal.comp hF_meas) _
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨h_ball_pos_fin, h_ball_neg_fin⟩
  -- Assemble via pos/neg decomposition
  -- Step 1: Decompose sphere integral (g = fun x ↦ G((ofLp x).1))
  have h_sphere_decomp := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg_int
  -- h_sphere_decomp : ∫ a, g a ∂μ.restrict S = toReal(∫⁻ a, ofReal(g a) ∂μ.restrict S) - ...
  -- Step 2: Decompose ball integral (F = fun z ↦ G z * w z)
  have h_ball_decomp := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hF_int
  -- Step 3: Substitute lintegral identities and simplify
  -- LHS = sphere integral of g = toReal(sphere_pos) - toReal(sphere_neg)
  --      = toReal(2*ball_pos) - toReal(2*ball_neg)
  -- RHS = 2 * (ball integral of F) = 2 * (toReal(ball_pos) - toReal(ball_neg))
  calc ∫ x in Metric.sphere (0 : GeneralizedGraphFull.EN 2) r,
        G ((WithLp.ofLp x).1) ∂μHE[2]
      = (∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN 2) r,
          ENNReal.ofReal (g x) ∂μHE[2]).toReal -
        (∫⁻ x in Metric.sphere (0 : GeneralizedGraphFull.EN 2) r,
          ENNReal.ofReal (-g x) ∂μHE[2]).toReal := h_sphere_decomp
    _ = (2 * ∫⁻ z in baseBall 2 r, ENNReal.ofReal (F z) ∂volume).toReal -
        (2 * ∫⁻ z in baseBall 2 r, ENNReal.ofReal (-F z) ∂volume).toReal := by
          rw [h_pos_lint, h_neg_lint]
    _ = 2 * (∫⁻ z in baseBall 2 r, ENNReal.ofReal (F z) ∂volume).toReal -
        2 * (∫⁻ z in baseBall 2 r, ENNReal.ofReal (-F z) ∂volume).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_mul]; simp [ENNReal.toReal_ofNat]
    _ = 2 * ((∫⁻ z in baseBall 2 r, ENNReal.ofReal (F z) ∂volume).toReal -
        (∫⁻ z in baseBall 2 r, ENNReal.ofReal (-F z) ∂volume).toReal) := by ring
    _ = 2 * ∫ z in baseBall 2 r, G z * (r / Real.sqrt (r ^ 2 - ‖z‖ ^ 2)) := by
          rw [h_ball_decomp]
