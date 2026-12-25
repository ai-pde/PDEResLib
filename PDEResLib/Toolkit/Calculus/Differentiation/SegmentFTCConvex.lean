import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The fundamental theorem of calculus along segments for `C¹` functions on open convex sets

For `v ∈ C¹(U)` on an open set `U` of a real normed space and a segment `[x, y] ⊆ U`,

  `v(y) − v(x) = ∫₀¹ Dv(x + t(y − x)) (y − x) dt`

(`SegmentFTC.integral_segment_eq_sub`), hence the **segment estimates**

  `|v(y) − v(x)| ≤ ∫₀¹ |Dv(x + t(y − x)) (y − x)| dt ≤ ‖y − x‖ ∫₀¹ ‖Dv(x + t(y − x))‖ dt`

(`abs_sub_le_integral_segment_apply`, `abs_sub_le_integral_segment_opNorm`), also in the
lower-integral form `‖v(y) − v(x)‖ₑ ≤ ∫⁻_{(0,1]} ‖Dv(x + t(y − x)) (y − x)‖ₑ dt`
(`enorm_sub_le_lintegral_segment_apply`), convenient for Tonelli arguments. On a convex open set
the segment condition holds for all `x, y ∈ U` (`*_of_convex`).

This is the first step of the Riesz-potential / Morrey-type estimates
`|u(x) − u_B| ≤ C ∫_B |Du(y)| |x − y|^{1−n} dy` (Evans §5.6.2, Kentucky June 2004 Problem 1); the
global-`C¹` version at the centre of a ball is `Morrey.abs_sub_le_integral_segment`.
-/

open Set MeasureTheory intervalIntegral

namespace SegmentFTC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The segment `t ↦ x + t • (y − x)` is continuous. -/
theorem continuous_segment (x y : E) : Continuous fun t : ℝ => x + t • (y - x) := by
  fun_prop

/-- Derivative of `v` along the segment: `d/dt v(x + t(y − x)) = Dv(x + t(y − x)) (y − x)`. -/
theorem hasDerivAt_comp_segment {U : Set E} (hU : IsOpen U) {v : E → ℝ}
    (hv : ContDiffOn ℝ 1 v U) {x y : E} {t : ℝ} (ht : x + t • (y - x) ∈ U) :
    HasDerivAt (fun s : ℝ => v (x + s • (y - x))) (fderiv ℝ v (x + t • (y - x)) (y - x)) t := by
  have hd : DifferentiableAt ℝ v (x + t • (y - x)) :=
    (hv.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds ht)
  have hφ : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
    have h1 : HasDerivAt (fun s : ℝ => s • (y - x)) ((1 : ℝ) • (y - x)) t :=
      HasDerivAt.smul_const (c := fun s : ℝ => s) (hasDerivAt_id t) (y - x)
    rw [one_smul] at h1
    exact h1.const_add x
  exact hd.hasFDerivAt.comp_hasDerivAt t hφ

/-- Continuity of `t ↦ Dv(x + t(y − x)) (y − x)` on `[0, 1]` when the segment lies in `U`. -/
theorem continuousOn_fderiv_segment_apply {U : Set E} (hU : IsOpen U) {v : E → ℝ}
    (hv : ContDiffOn ℝ 1 v U) {x y : E} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ U) :
    ContinuousOn (fun t : ℝ => fderiv ℝ v (x + t • (y - x)) (y - x)) (Icc 0 1) := by
  have h1 : ContinuousOn (fderiv ℝ v) U := hv.continuousOn_fderiv_of_isOpen hU le_rfl
  have h2 : ContinuousOn (fun t : ℝ => fderiv ℝ v (x + t • (y - x))) (Icc 0 1) :=
    h1.comp (continuous_segment x y).continuousOn (fun t ht => hseg t ht)
  exact h2.clm_apply continuousOn_const

/-- Continuity of `t ↦ ‖Dv(x + t(y − x))‖` on `[0, 1]` when the segment lies in `U`. -/
theorem continuousOn_norm_fderiv_segment {U : Set E} (hU : IsOpen U) {v : E → ℝ}
    (hv : ContDiffOn ℝ 1 v U) {x y : E} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ U) :
    ContinuousOn (fun t : ℝ => ‖fderiv ℝ v (x + t • (y - x))‖) (Icc 0 1) := by
  have h1 : ContinuousOn (fderiv ℝ v) U := hv.continuousOn_fderiv_of_isOpen hU le_rfl
  exact (h1.comp (continuous_segment x y).continuousOn (fun t ht => hseg t ht)).norm

/-- **Fundamental theorem of calculus along a segment**:
`∫₀¹ Dv(x + t(y − x)) (y − x) dt = v(y) − v(x)` for `v ∈ C¹(U)` and `[x, y] ⊆ U`. -/
theorem integral_segment_eq_sub {U : Set E} (hU : IsOpen U) {v : E → ℝ}
    (hv : ContDiffOn ℝ 1 v U) {x y : E} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ U) :
    ∫ t in (0 : ℝ)..1, fderiv ℝ v (x + t • (y - x)) (y - x) = v y - v x := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => v (x + s • (y - x)))
    (f' := fun t => fderiv ℝ v (x + t • (y - x)) (y - x))
    (fun t ht => hasDerivAt_comp_segment hU hv (hseg t (by rwa [uIcc_of_le zero_le_one] at ht)))
    ((continuousOn_fderiv_segment_apply hU hv hseg).intervalIntegrable_of_Icc zero_le_one)
  rw [hFTC]
  simp

/-- **Segment estimate**: `|v(y) − v(x)| ≤ ∫₀¹ |Dv(x + t(y − x)) (y − x)| dt`. -/
theorem abs_sub_le_integral_segment_apply {U : Set E} (hU : IsOpen U) {v : E → ℝ}
    (hv : ContDiffOn ℝ 1 v U) {x y : E} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ U) :
    |v y - v x| ≤ ∫ t in (0 : ℝ)..1, |fderiv ℝ v (x + t • (y - x)) (y - x)| := by
  rw [← integral_segment_eq_sub hU hv hseg, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (le_of_eq ?_)
  simp [Real.norm_eq_abs]

/-- **Segment estimate, operator-norm form**:
`|v(y) − v(x)| ≤ ‖y − x‖ ∫₀¹ ‖Dv(x + t(y − x))‖ dt`. -/
theorem abs_sub_le_integral_segment_opNorm {U : Set E} (hU : IsOpen U) {v : E → ℝ}
    (hv : ContDiffOn ℝ 1 v U) {x y : E} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ U) :
    |v y - v x| ≤ ‖y - x‖ * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ v (x + t • (y - x))‖ := by
  refine (abs_sub_le_integral_segment_apply hU hv hseg).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuousOn_fderiv_segment_apply hU hv hseg).abs.intervalIntegrable_of_Icc zero_le_one)
    (((continuousOn_norm_fderiv_segment hU hv hseg).const_smul ‖y - x‖).intervalIntegrable_of_Icc
      zero_le_one) (fun t _ => ?_)
  rw [← Real.norm_eq_abs, mul_comm]
  exact (fderiv ℝ v (x + t • (y - x))).le_opNorm (y - x)

/-- **Segment estimate, lower-integral form**:
`‖v(y) − v(x)‖ₑ ≤ ∫⁻_{(0,1]} ‖Dv(x + t(y − x)) (y − x)‖ₑ dt`. -/
theorem enorm_sub_le_lintegral_segment_apply {U : Set E} (hU : IsOpen U) {v : E → ℝ}
    (hv : ContDiffOn ℝ 1 v U) {x y : E} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ U) :
    ‖v y - v x‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ v (x + t • (y - x)) (y - x)‖ₑ := by
  have hint : IntegrableOn (fun t : ℝ => |fderiv ℝ v (x + t • (y - x)) (y - x)|) (Ioc 0 1) :=
    ((continuousOn_fderiv_segment_apply hU hv hseg).abs.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  calc ‖v y - v x‖ₑ = ENNReal.ofReal |v y - v x| := by
        rw [Real.enorm_eq_ofReal_abs]
    _ ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..1, |fderiv ℝ v (x + t • (y - x)) (y - x)|) :=
        ENNReal.ofReal_le_ofReal (abs_sub_le_integral_segment_apply hU hv hseg)
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal |fderiv ℝ v (x + t • (y - x)) (y - x)| := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        exact ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => abs_nonneg _)
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ v (x + t • (y - x)) (y - x)‖ₑ := by
        simp_rw [Real.enorm_eq_ofReal_abs]

/-! ### Convex sets: every segment is admissible -/

/-- On a convex set the segment `[x, y]` lies in `U` for all `x, y ∈ U`. -/
theorem segment_mem_of_convex {U : Set E} (hconv : Convex ℝ U) {x y : E} (hx : x ∈ U)
    (hy : y ∈ U) : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ U :=
  fun _ ht => hconv.add_smul_sub_mem hx hy ht

/-- Segment estimate on an open convex set. -/
theorem abs_sub_le_integral_segment_apply_of_convex {U : Set E} (hU : IsOpen U)
    (hconv : Convex ℝ U) {v : E → ℝ} (hv : ContDiffOn ℝ 1 v U) {x y : E} (hx : x ∈ U)
    (hy : y ∈ U) :
    |v y - v x| ≤ ∫ t in (0 : ℝ)..1, |fderiv ℝ v (x + t • (y - x)) (y - x)| :=
  abs_sub_le_integral_segment_apply hU hv (segment_mem_of_convex hconv hx hy)

/-- Segment estimate (operator-norm form) on an open convex set. -/
theorem abs_sub_le_integral_segment_opNorm_of_convex {U : Set E} (hU : IsOpen U)
    (hconv : Convex ℝ U) {v : E → ℝ} (hv : ContDiffOn ℝ 1 v U) {x y : E} (hx : x ∈ U)
    (hy : y ∈ U) :
    |v y - v x| ≤ ‖y - x‖ * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ v (x + t • (y - x))‖ :=
  abs_sub_le_integral_segment_opNorm hU hv (segment_mem_of_convex hconv hx hy)

/-- Segment estimate (lower-integral form) on an open convex set. -/
theorem enorm_sub_le_lintegral_segment_apply_of_convex {U : Set E} (hU : IsOpen U)
    (hconv : Convex ℝ U) {v : E → ℝ} (hv : ContDiffOn ℝ 1 v U) {x y : E} (hx : x ∈ U)
    (hy : y ∈ U) :
    ‖v y - v x‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ v (x + t • (y - x)) (y - x)‖ₑ :=
  enorm_sub_le_lintegral_segment_apply hU hv (segment_mem_of_convex hconv hx hy)

end SegmentFTC
