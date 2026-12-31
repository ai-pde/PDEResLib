import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderBound

/-!
# Averages at a scale

For a kernel `η` with compact support and a bounded Hölder function `φ`, the averages
`∫ φ(x − s y) η(y) dy` are Hölder continuous in the pair of the scale `s` and the point `x`, also at
the scale zero. The derivatives in `x` and `s` for `s > 0` are averages with other kernels, divided
by `s`. Therefore averages with the scale `√t` provide functions in space-time with prescribed
initial velocity and parabolic Hölder bounds.

## Main definitions

* `scaledAverage η φ s x`: the average `∫ φ(x − s y) η(y) dy`.
* `scaleKernel η`: the kernel `−(n η(y) + Dη(y) y)` of the derivative in the scale.

## Main results

* `norm_scaledAverage_sub_le`: the Hölder bound in the scale and the point.
* `hasFDerivAt_scaledAverage`: the differential in the point.
* `hasDerivAt_scaledAverage`: the derivative in the scale.
* `integral_fderiv_eq_zero`, `integral_scaleKernel_eq_zero`: the new kernels have the mass zero.
-/

open Set Filter Metric MeasureTheory Module
open scoped Topology ContDiff

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {η : E → G} {φ : E → ℝ} {α N s r : ℝ} {x : E}

/-- The **average** `∫ φ(x − s y) η(y) dy` at the scale `s`. -/
def scaledAverage (η : E → G) (φ : E → ℝ) (s : ℝ) (x : E) : G := ∫ y, φ (x - s • y) • η y

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Bounded Hölder functions on the space are continuous. -/
theorem continuous_of_holderBound (hφ : HolderBound α N φ univ) (hα : 0 < α) : Continuous φ :=
  continuous_iff_continuousAt.2 fun x ↦
    (hφ.locHolderOn isOpen_univ).continuousAt hα (mem_univ x)

/-- The integrand is integrable. -/
theorem integrable_scaledAverage (hη : Continuous η) (hηc : HasCompactSupport η)
    (hφ : Continuous φ) (s : ℝ) (x : E) : Integrable fun y ↦ φ (x - s • y) • η y :=
  ((hφ.comp (by fun_prop)).smul hη).integrable_of_hasCompactSupport hηc.smul_left

/-- The average at the scale zero. -/
theorem scaledAverage_zero (η : E → G) (φ : E → ℝ) (x : E) :
    scaledAverage η φ 0 x = φ x • ∫ y, η y := by
  simp [scaledAverage, integral_smul]

/-- **The Hölder bound of the averages** in the scale and the point. -/
theorem norm_scaledAverage_sub_le (hη : Continuous η) (hηc : HasCompactSupport η)
    (hφ : HolderBound α N φ univ) (hα : 0 < α) (hα1 : α ≤ 1) {q : ℝ} {x' : E} {s' : ℝ}
    (hs : |s - s'| ≤ q) (hx : dist x x' ≤ q) :
    ‖scaledAverage η φ s x - scaledAverage η φ s' x'‖ ≤
      (∫ y, (1 + ‖y‖) * ‖η y‖) * N * q ^ α := by
  have hφc := continuous_of_holderBound hφ hα
  have hN := hφ.nonneg
  have hq : 0 ≤ q := dist_nonneg.trans hx
  rw [scaledAverage, scaledAverage, ← integral_sub (integrable_scaledAverage hη hηc hφc s x)
    (integrable_scaledAverage hη hηc hφc s' x'), mul_assoc, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (((by fun_prop : Continuous fun y ↦ (1 + ‖y‖) * ‖η y‖)
    |>.integrable_of_hasCompactSupport hηc.norm.mul_left).mul_const _) (.of_forall fun y ↦ ?_)
  rw [← sub_smul, norm_smul]
  have h1 : dist (x - s • y) (x' - s' • y) ≤ q * (1 + ‖y‖) := by
    rw [dist_eq_norm] at hx ⊢
    calc ‖x - s • y - (x' - s' • y)‖ = ‖x - x' - (s - s') • y‖ := by
          congr 1
          module
      _ ≤ ‖x - x'‖ + |s - s'| * ‖y‖ := by
          refine (norm_sub_le _ _).trans_eq ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ q + q * ‖y‖ := by gcongr
      _ = _ := by ring
  have h2 : ‖φ (x - s • y) - φ (x' - s' • y)‖ ≤ N * (q ^ α * (1 + ‖y‖)) := by
    refine (hφ.norm_sub_le _ (mem_univ _) _ (mem_univ _)).trans ?_
    gcongr
    calc _ ≤ (q * (1 + ‖y‖)) ^ α := by gcongr
      _ = q ^ α * (1 + ‖y‖) ^ α := Real.mul_rpow hq (by positivity)
      _ ≤ q ^ α * (1 + ‖y‖) ^ (1 : ℝ) := by
          gcongr
          exact le_add_of_nonneg_right (norm_nonneg y)
      _ = _ := by rw [Real.rpow_one]
  calc _ ≤ N * (q ^ α * (1 + ‖y‖)) * ‖η y‖ := by gcongr
    _ = _ := by ring

/-- The bound of the averages. -/
theorem norm_scaledAverage_le (hη : Continuous η) (hηc : HasCompactSupport η)
    (hφ : HolderBound α N φ univ) (s : ℝ) (x : E) :
    ‖scaledAverage η φ s x‖ ≤ (∫ y, (1 + ‖y‖) * ‖η y‖) * N := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (((by fun_prop : Continuous fun y ↦ (1 + ‖y‖) * ‖η y‖)
    |>.integrable_of_hasCompactSupport hηc.norm.mul_left).mul_const _) (.of_forall fun y ↦ ?_)
  have hN := hφ.nonneg
  rw [norm_smul]
  calc _ ≤ N * ‖η y‖ := by
        gcongr
        exact hφ.norm_le _ (mem_univ _)
    _ = 1 * ‖η y‖ * N := by ring
    _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_right (norm_nonneg y)

/-- The averages as convolutions. -/
theorem scaledAverage_eq_integral (η : E → G) (φ : E → ℝ) (hs : 0 < s) (x : E) :
    scaledAverage η φ s x = ∫ z, φ z • (s ^ finrank ℝ E)⁻¹ • η (s⁻¹ • (x - z)) := by
  have h1 := integral_sub_left_eq_self
    (fun z ↦ φ z • (s ^ finrank ℝ E)⁻¹ • η (s⁻¹ • (x - z))) volume x
  have h2 := Measure.integral_comp_smul (volume : Measure E)
    (fun z ↦ φ (x - z) • η (s⁻¹ • z)) s
  simp only [sub_sub_cancel] at h1
  rw [← h1]
  simp only [smul_comm (φ _), integral_smul]
  rw [abs_of_pos (by positivity)] at h2
  rw [← h2, scaledAverage]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [inv_smul_smul₀ hs.ne']

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The rescaled kernels have compact supports. -/
private theorem hasCompactSupport_rescaled (hηc : HasCompactSupport η) (hs : 0 < s) :
    HasCompactSupport fun w ↦ (s ^ finrank ℝ E)⁻¹ • η (s⁻¹ • w) :=
  (hηc.comp_smul (inv_ne_zero hs.ne')).smul_left

/-- The averages at a positive scale are smooth. -/
theorem contDiff_scaledAverage {n : ℕ∞} (hη : ContDiff ℝ n η) (hηc : HasCompactSupport η)
    (hφ : Continuous φ) (hs : 0 < s) : ContDiff ℝ n (scaledAverage η φ s) := by
  have h1 := (hasCompactSupport_rescaled hηc hs).contDiff_convolution_right
    (μ := (volume : Measure E)) (ContinuousLinearMap.lsmul ℝ ℝ) hφ.locallyIntegrable
    (contDiff_const.smul (hη.comp (contDiff_const_smul s⁻¹)))
  rwa [show scaledAverage η φ s = _ from funext fun x ↦ scaledAverage_eq_integral η φ hs x]

/-- **The differential of the averages** in the point is the average with the differential of the
kernel, divided by the scale. -/
theorem hasFDerivAt_scaledAverage (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hφ : Continuous φ) (hs : 0 < s) (x : E) :
    HasFDerivAt (scaledAverage η φ s) (s⁻¹ • scaledAverage (fderiv ℝ η) φ s x) x := by
  have h1 := (hasCompactSupport_rescaled hηc hs).hasFDerivAt_convolution_right
    (μ := (volume : Measure E)) (ContinuousLinearMap.lsmul ℝ ℝ) hφ.locallyIntegrable
    (contDiff_const.smul (hη.comp (contDiff_const_smul s⁻¹))) x
  have h2 : ∀ w, fderiv ℝ (fun w ↦ (s ^ finrank ℝ E)⁻¹ • η (s⁻¹ • w)) w =
      s⁻¹ • (s ^ finrank ℝ E)⁻¹ • fderiv ℝ η (s⁻¹ • w) := fun w ↦ by
    have h3 : HasFDerivAt (fun w ↦ η (s⁻¹ • w)) (s⁻¹ • fderiv ℝ η (s⁻¹ • w)) w := by
      have h4 := ((hη.differentiable one_ne_zero) (s⁻¹ • w)).hasFDerivAt.comp w
        ((hasFDerivAt_id w).const_smul s⁻¹)
      refine h4.congr_fderiv ?_
      ext v
      simp
    exact (h3.const_smul (s ^ finrank ℝ E)⁻¹).fderiv.trans (smul_comm _ _ _)
  have h5 : s⁻¹ • scaledAverage (fderiv ℝ η) φ s x = ∫ z, φ z • fderiv ℝ
      (fun w ↦ (s ^ finrank ℝ E)⁻¹ • η (s⁻¹ • w)) (x - z) := by
    rw [scaledAverage_eq_integral _ φ hs, ← integral_smul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    beta_reduce
    rw [h2, smul_comm (φ z) s⁻¹]
  rw [h5, funext fun x ↦ scaledAverage_eq_integral η φ hs x]
  refine h1.congr_fderiv (integral_congr_ae (.of_forall fun z ↦ ?_))
  ext v
  simp [ContinuousLinearMap.precompR_apply]

/-- The **kernel of the derivative in the scale**, `−(n η(y) + Dη(y) y)`. -/
def scaleKernel (η : E → G) (y : E) : G := -((finrank ℝ E : ℝ) • η y + fderiv ℝ η y y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The kernel of the derivative in the scale is continuous. -/
theorem continuous_scaleKernel (hη : ContDiff ℝ 1 η) : Continuous (scaleKernel η) :=
  ((hη.continuous.const_smul _).add
    ((hη.continuous_fderiv one_ne_zero).clm_apply continuous_id)).neg

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The kernel of the derivative in the scale has a compact support. -/
theorem hasCompactSupport_scaleKernel (hηc : HasCompactSupport η) :
    HasCompactSupport (scaleKernel η) := by
  have h1 : HasCompactSupport fun y ↦ fderiv ℝ η y y :=
    (hηc.fderiv (𝕜 := ℝ)).mono' fun y hy ↦ subset_tsupport _ fun h ↦ hy (by simp [h])
  exact ((hηc.smul_left (f := fun _ ↦ (finrank ℝ E : ℝ))).add h1).neg

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of the rescaled kernels in the scale. -/
theorem hasDerivAt_rescaled (hη : ContDiff ℝ 1 η) (hs : 0 < s) (w : E) :
    HasDerivAt (fun s ↦ (s ^ finrank ℝ E)⁻¹ • η (s⁻¹ • w))
      (s⁻¹ • (s ^ finrank ℝ E)⁻¹ • scaleKernel η (s⁻¹ • w)) s := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s ^ finrank ℝ E)⁻¹)
      (-((finrank ℝ E : ℝ) * (s⁻¹ * (s ^ finrank ℝ E)⁻¹))) s := by
    refine ((hasDerivAt_pow (finrank ℝ E) s).inv (by positivity)).congr_deriv ?_
    rcases finrank ℝ E with _ | n
    · simp
    · rw [Nat.add_sub_cancel]
      field_simp
      ring
  have h2 : HasDerivAt (fun s ↦ η (s⁻¹ • w)) (-(s⁻¹ • fderiv ℝ η (s⁻¹ • w) (s⁻¹ • w))) s := by
    have h3 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ s⁻¹ • w) s
      ((hη.differentiable one_ne_zero) (s⁻¹ • w)).hasFDerivAt
      ((hasDerivAt_inv hs.ne').smul_const w)
    refine h3.congr_deriv ?_
    simp only [map_smul, map_neg, smul_smul, neg_smul, ← sq, inv_pow]
  refine (h1.smul h2).congr_deriv ?_
  rw [scaleKernel]
  module

/-- **The derivative of the averages in the scale.** -/
theorem hasDerivAt_scaledAverage (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hφ : HolderBound α N φ univ) (hα : 0 < α) (hs : 0 < s) (x : E) :
    HasDerivAt (fun s ↦ scaledAverage η φ s x) (s⁻¹ • scaledAverage (scaleKernel η) φ s x) s := by
  have hφc := continuous_of_holderBound hφ hα
  have hN := hφ.nonneg
  have hζ := continuous_scaleKernel hη
  have hζc := hasCompactSupport_scaleKernel hηc
  obtain ⟨C, hC⟩ := hζc.exists_bound_of_continuous hζ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨R, hR⟩ := hζc.isBounded.subset_closedBall 0
  have hI : Ioo (s / 2) (2 * s) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  set c₀ := (s / 2)⁻¹ * (N * (((s / 2) ^ finrank ℝ E)⁻¹ * C)) with hc₀
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure E))
    (F := fun r z ↦ φ z • (r ^ finrank ℝ E)⁻¹ • η (r⁻¹ • (x - z)))
    (F' := fun r z ↦ r⁻¹ • φ z • (r ^ finrank ℝ E)⁻¹ • scaleKernel η (r⁻¹ • (x - z)))
    (bound := (closedBall x (2 * s * R)).indicator fun _ ↦ c₀) hI
    (.of_forall fun r ↦ (hφc.smul (continuous_const.smul (hη.continuous.comp
      (by fun_prop)))).aestronglyMeasurable) ?_ (hφc.smul (continuous_const.smul (hζ.comp
      (by fun_prop)))|>.const_smul s⁻¹).aestronglyMeasurable
    (.of_forall fun z r hr ↦ ?_) ?_ (.of_forall fun z r hr ↦ ?_)
  · have h1 : s⁻¹ • scaledAverage (scaleKernel η) φ s x = ∫ z, s⁻¹ • φ z •
        (s ^ finrank ℝ E)⁻¹ • scaleKernel η (s⁻¹ • (x - z)) := by
      rw [scaledAverage_eq_integral _ φ hs, integral_smul]
    rw [h1]
    refine key.2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact scaledAverage_eq_integral η φ hr x
  · refine (hφc.smul (continuous_const.smul (hη.continuous.comp (by fun_prop))))
      |>.integrable_of_hasCompactSupport ?_
    have h1 := (hasCompactSupport_rescaled hηc hs).comp_homeomorph (Homeomorph.subLeft x)
    exact h1.smul_left
  · have hr0 : 0 < r := (half_pos hs).trans hr.1
    by_cases hz : z ∈ closedBall x (2 * s * R)
    · rw [indicator_of_mem hz, norm_smul, norm_smul, norm_smul, norm_inv, norm_inv,
        Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg (pow_nonneg hr0.le _), hc₀]
      have h1 := hφ.norm_le z (mem_univ z)
      have h2 := hC (r⁻¹ • (x - z))
      have h3 := hr.1.le
      gcongr
    · have h1 : scaleKernel η (r⁻¹ • (x - z)) = 0 := by
        by_contra h
        refine hz ?_
        have h2 := hR (subset_tsupport _ h)
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le,
          inv_mul_le_iff₀ hr0] at h2
        have hR0 : 0 ≤ R := by
          by_contra hR0
          nlinarith [norm_nonneg (x - z)]
        rw [mem_closedBall, dist_comm, dist_eq_norm]
        refine h2.trans ?_
        gcongr
        exact hr.2.le
      rw [indicator_of_notMem hz, h1]
      simp
  · exact (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top.ne))
  · have hr0 : 0 < r := (half_pos hs).trans hr.1
    refine ((hasDerivAt_rescaled hη hr0 (x - z)).const_smul (φ z)).congr_deriv ?_
    rw [smul_comm (φ z) r⁻¹]

/-- The averages of the function `1`. -/
private theorem scaledAverage_one (η : E → G) (s : ℝ) (x : E) :
    scaledAverage η (fun _ ↦ 1) s x = ∫ y, η y := by
  simp [scaledAverage]

/-- **The integral of the differential** of a kernel is zero. -/
theorem integral_fderiv_eq_zero (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    ∫ y, fderiv ℝ η y = 0 := by
  have h1 := hasFDerivAt_scaledAverage hη hηc (continuous_const (y := (1 : ℝ))) one_pos (0 : E)
  rw [funext (scaledAverage_one η 1), scaledAverage_one, inv_one, one_smul] at h1
  exact h1.unique (hasFDerivAt_const _ _)

/-- **The integral of the kernel of the derivative in the scale** is zero. -/
theorem integral_scaleKernel_eq_zero (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    ∫ y, scaleKernel η y = 0 := by
  have h1 := hasDerivAt_scaledAverage hη hηc (α := 1) (holderBound_const (1 : ℝ)) one_pos one_pos
    (0 : E)
  rw [funext fun s ↦ scaledAverage_one η s 0, scaledAverage_one, inv_one, one_smul] at h1
  exact h1.unique (hasDerivAt_const _ _)

end EllipticRegularity
