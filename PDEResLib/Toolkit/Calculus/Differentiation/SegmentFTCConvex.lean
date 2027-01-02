import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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

The chain rule along a line (`HasFDerivAt.comp_add_smul`) and the first two facts also hold for
vector-valued functions (`integral_fderiv_add_smul_eq_sub`, `enorm_add_sub_le_lintegral_fderiv`).

This is the first step of the Riesz-potential / Morrey-type estimates
`|u(x) − u_B| ≤ C ∫_B |Du(y)| |x − y|^{1−n} dy` (Evans §5.6.2, Kentucky June 2004 Problem 1).
-/

open Set MeasureTheory intervalIntegral

namespace SegmentFTC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Vector-valued functions -/

section VectorValued

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x v : E}

/-- **Chain rule along a line**: if `f` has the derivative `f'` at `x + t v`, then
`s ↦ f (x + s v)` has the derivative `f' v` at `t`. -/
theorem _root_.HasFDerivAt.comp_add_smul {f' : E →L[ℝ] F} {t : ℝ}
    (hf : HasFDerivAt f f' (x + t • v)) : HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (f' v) t :=
  hf.comp_hasDerivAt t (by simpa using ((hasDerivAt_id t).smul_const v).const_add x)

/-- **Fundamental theorem of calculus along a segment**, vector-valued:
`∫₀¹ Df(x + t v) v dt = f(x + v) − f(x)` for `f ∈ C¹(U)` and `[x, x + v] ⊆ U`. -/
theorem integral_fderiv_add_smul_eq_sub [CompleteSpace F] {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ U) :
    ∫ t in (0 : ℝ)..1, fderiv ℝ f (x + t • v) v = f (x + v) - f x := by
  rw [← uIcc_of_le zero_le_one] at hseg
  have hc : ContinuousOn (fun t : ℝ ↦ fderiv ℝ f (x + t • v) v) (uIcc 0 1) :=
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).comp (by fun_prop) hseg).clm_apply
      continuousOn_const
  simpa using integral_eq_sub_of_hasDerivAt (fun t ht ↦ ((hf.differentiableOn
    one_ne_zero).differentiableAt (hU.mem_nhds (hseg t ht))).hasFDerivAt.comp_add_smul)
    hc.intervalIntegrable

/-- `‖f(x + v) − f(x)‖ ≤ ∫₀¹ ‖Df(x + t v)‖ ‖v‖ dt` as a lower integral. -/
theorem enorm_add_sub_le_lintegral_fderiv [CompleteSpace F] {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ U) :
    ‖f (x + v) - f x‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x + t • v)‖ₑ * ‖v‖ₑ := by
  rw [← integral_fderiv_add_smul_eq_sub hU hf hseg, integral_of_le zero_le_one]
  exact (eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_mono fun t ↦ ContinuousLinearMap.le_opENorm _ _)

end VectorValued

/-! ### Real-valued functions -/

/-- The segment `t ↦ x + t • (y − x)` is continuous. -/
theorem continuous_segment (x y : E) : Continuous fun t : ℝ ↦ x + t • (y - x) := by
  fun_prop

/-- Derivative of `v` along the segment: `d/dt v(x + t(y − x)) = Dv(x + t(y − x)) (y − x)`. -/
theorem hasDerivAt_comp_segment {U : Set E} (hU : IsOpen U) {v : E → ℝ}
    (hv : ContDiffOn ℝ 1 v U) {x y : E} {t : ℝ} (ht : x + t • (y - x) ∈ U) :
    HasDerivAt (fun s : ℝ ↦ v (x + s • (y - x))) (fderiv ℝ v (x + t • (y - x)) (y - x)) t :=
  ((hv.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds ht)).hasFDerivAt.comp_add_smul

/-- Continuity of `t ↦ Dv(x + t(y − x)) (y − x)` on `[0, 1]` when the segment lies in `U`. -/
theorem continuousOn_fderiv_segment_apply {U : Set E} (hU : IsOpen U) {v : E → ℝ}
    (hv : ContDiffOn ℝ 1 v U) {x y : E} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ U) :
    ContinuousOn (fun t : ℝ ↦ fderiv ℝ v (x + t • (y - x)) (y - x)) (Icc 0 1) := by
  have h1 : ContinuousOn (fderiv ℝ v) U := hv.continuousOn_fderiv_of_isOpen hU le_rfl
  have h2 : ContinuousOn (fun t : ℝ ↦ fderiv ℝ v (x + t • (y - x))) (Icc 0 1) :=
    h1.comp (continuous_segment x y).continuousOn (fun t ht ↦ hseg t ht)
  exact h2.clm_apply continuousOn_const

/-- Continuity of `t ↦ ‖Dv(x + t(y − x))‖` on `[0, 1]` when the segment lies in `U`. -/
theorem continuousOn_norm_fderiv_segment {U : Set E} (hU : IsOpen U) {v : E → ℝ}
    (hv : ContDiffOn ℝ 1 v U) {x y : E} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ U) :
    ContinuousOn (fun t : ℝ ↦ ‖fderiv ℝ v (x + t • (y - x))‖) (Icc 0 1) := by
  have h1 : ContinuousOn (fderiv ℝ v) U := hv.continuousOn_fderiv_of_isOpen hU le_rfl
  exact (h1.comp (continuous_segment x y).continuousOn (fun t ht ↦ hseg t ht)).norm

/-- **Fundamental theorem of calculus along a segment**:
`∫₀¹ Dv(x + t(y − x)) (y − x) dt = v(y) − v(x)` for `v ∈ C¹(U)` and `[x, y] ⊆ U`. -/
theorem integral_segment_eq_sub {U : Set E} (hU : IsOpen U) {v : E → ℝ}
    (hv : ContDiffOn ℝ 1 v U) {x y : E} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ U) :
    ∫ t in (0 : ℝ)..1, fderiv ℝ v (x + t • (y - x)) (y - x) = v y - v x := by
  rw [integral_fderiv_add_smul_eq_sub hU hv hseg, add_sub_cancel]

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
      zero_le_one) (fun t _ ↦ ?_)
  simpa [mul_comm] using (fderiv ℝ v (x + t • (y - x))).le_opNorm (y - x)

/-- **Segment estimate, lower-integral form**:
`‖v(y) − v(x)‖ₑ ≤ ∫⁻_{(0,1]} ‖Dv(x + t(y − x)) (y − x)‖ₑ dt`. -/
theorem enorm_sub_le_lintegral_segment_apply {U : Set E} (hU : IsOpen U) {v : E → ℝ}
    (hv : ContDiffOn ℝ 1 v U) {x y : E} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ U) :
    ‖v y - v x‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ v (x + t • (y - x)) (y - x)‖ₑ := by
  have hint : IntegrableOn (fun t : ℝ ↦ |fderiv ℝ v (x + t • (y - x)) (y - x)|) (Ioc 0 1) :=
    ((continuousOn_fderiv_segment_apply hU hv hseg).abs.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  simp_rw [Real.eNorm_eq_ofReal_abs]
  refine (ENNReal.ofReal_le_ofReal (abs_sub_le_integral_segment_apply hU hv hseg)).trans_eq ?_
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t ↦ abs_nonneg _)

/-! ### Convex sets: every segment is admissible -/

/-- Segment estimate on an open convex set. -/
theorem abs_sub_le_integral_segment_apply_of_convex {U : Set E} (hU : IsOpen U)
    (hconv : Convex ℝ U) {v : E → ℝ} (hv : ContDiffOn ℝ 1 v U) {x y : E} (hx : x ∈ U)
    (hy : y ∈ U) :
    |v y - v x| ≤ ∫ t in (0 : ℝ)..1, |fderiv ℝ v (x + t • (y - x)) (y - x)| :=
  abs_sub_le_integral_segment_apply hU hv
    fun _ ht ↦ hconv.add_smul_sub_mem hx hy ht

/-- Segment estimate (operator-norm form) on an open convex set. -/
theorem abs_sub_le_integral_segment_opNorm_of_convex {U : Set E} (hU : IsOpen U)
    (hconv : Convex ℝ U) {v : E → ℝ} (hv : ContDiffOn ℝ 1 v U) {x y : E} (hx : x ∈ U)
    (hy : y ∈ U) :
    |v y - v x| ≤ ‖y - x‖ * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ v (x + t • (y - x))‖ :=
  abs_sub_le_integral_segment_opNorm hU hv
    fun _ ht ↦ hconv.add_smul_sub_mem hx hy ht

/-- Segment estimate (lower-integral form) on an open convex set. -/
theorem enorm_sub_le_lintegral_segment_apply_of_convex {U : Set E} (hU : IsOpen U)
    (hconv : Convex ℝ U) {v : E → ℝ} (hv : ContDiffOn ℝ 1 v U) {x y : E} (hx : x ∈ U)
    (hy : y ∈ U) :
    ‖v y - v x‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ v (x + t • (y - x)) (y - x)‖ₑ :=
  enorm_sub_le_lintegral_segment_apply hU hv
    fun _ ht ↦ hconv.add_smul_sub_mem hx hy ht

end SegmentFTC
