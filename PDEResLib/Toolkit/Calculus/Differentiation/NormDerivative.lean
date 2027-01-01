import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The derivative of the norm

Mathlib differentiates `‖·‖²` (`hasStrictFDerivAt_norm_sq`); away from the origin the norm itself
of a real inner product space is strictly differentiable with derivative `h ↦ ⟪x, h⟫/|x|`:

* `PDEResLib.hasStrictFDerivAt_norm`; the non-strict form is
  `(hasStrictFDerivAt_norm hx).hasFDerivAt`.

For `r ≥ 2` the field `x ↦ ‖x‖^{r-2} x` (the gradient of `‖x‖^r/r`) is differentiable
everywhere:

* `PDEResLib.hasFDerivAt_norm_rpow_smul`: its derivative;
* `PDEResLib.norm_fderiv_norm_rpow_smul_le`: the bound `(r-1) ‖x‖^{r-2}` for its norm;
* `PDEResLib.abs_sum_inner_fderiv_norm_rpow_smul_le`: the trace bound
  `|tr (D(‖x‖^{r-2} x) ∘ T)| ≤ (n + r - 2) ‖x‖^{r-2} ‖T‖`.
-/

open Asymptotics Filter Topology
open scoped RealInnerProductSpace

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative of the norm at `x ≠ 0` is `h ↦ ⟪x, h⟫/|x|`. -/
theorem hasStrictFDerivAt_norm {x : E} (hx : x ≠ 0) :
    HasStrictFDerivAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h := (hasStrictFDerivAt_norm_sq x).sqrt (by positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  refine h.congr_fderiv ?_
  ext y
  simp
  field_simp

/-! ### The field `‖x‖^{r-2} x` -/

/-- For `r ≥ 2` the field `x ↦ ‖x‖^{r-2} x` is differentiable everywhere, also at the origin, with
derivative `v ↦ ‖x‖^{r-2} v + (r-2) ‖x‖^{r-4} ⟪x, v⟫ x`. -/
theorem hasFDerivAt_norm_rpow_smul {r : ℝ} (hr : 2 ≤ r) (x : E) :
    HasFDerivAt (fun x : E ↦ ‖x‖ ^ (r - 2) • x) (‖x‖ ^ (r - 2) • ContinuousLinearMap.id ℝ E +
      ((r - 2) * ‖x‖ ^ (r - 4)) • (innerSL ℝ x).smulRight x) x := by
  rcases hr.eq_or_lt with rfl | hr
  · simpa [Function.id_def] using hasFDerivAt_id (𝕜 := ℝ) x
  rcases eq_or_ne x 0 with rfl | hx
  · have h : (fun x : E ↦ ‖x‖ ^ (r - 2) • x) =o[𝓝 0] fun x ↦ x := by
      have h0 : Tendsto (fun x : E ↦ ‖x‖ ^ (r - 2)) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow (sub_pos.2 hr).ne'] using
          (continuous_norm.rpow_const fun _ ↦ .inr (sub_pos.2 hr).le).tendsto (0 : E)
      simpa using ((isLittleO_one_iff ℝ).2 h0).smul_isBigO (isBigO_refl (fun x : E ↦ x) (𝓝 0))
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simpa [Real.zero_rpow (sub_pos.2 hr).ne'] using h
  · have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const (p := (r - 2) / 2)
      (.inl (by positivity))).smul (hasFDerivAt_id x)).congr_of_eventuallyEq
      (f₁ := fun x : E ↦ ‖x‖ ^ (r - 2) • x) (.of_forall fun y ↦ by
        simp only [id, Pi.smul_apply']
        rw [← Real.rpow_natCast_mul (norm_nonneg y)]; norm_num [mul_div_cancel₀])
    refine h.congr_fderiv ?_
    rw [← Real.rpow_natCast_mul hx0.le, ← Real.rpow_natCast_mul hx0.le]
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      ContinuousLinearMap.id_apply, smul_smul, smul_eq_mul, id]
    congr 2
    · congr 1; push_cast; ring
    · rw [show ((2 : ℕ) : ℝ) * ((r - 2) / 2 - 1) = r - 4 by push_cast; ring]; simp; ring

/-- `t^{r-4} t² ≤ t^{r-2}` for `t ≥ 0`, with equality for `t > 0`. -/
private theorem rpow_sub_four_mul_sq_le {t r : ℝ} (ht : 0 ≤ t) :
    t ^ (r - 4) * t ^ 2 ≤ t ^ (r - 2) := by
  rcases ht.eq_or_lt with rfl | h
  · simpa using Real.rpow_nonneg le_rfl _
  · rw [← Real.rpow_add_natCast h.ne']; norm_num; ring_nf; rfl

/-- The derivative of `x ↦ ‖x‖^{r-2} x`, `r ≥ 2`, has norm at most `(r-1) ‖x‖^{r-2}`. -/
theorem norm_fderiv_norm_rpow_smul_le {r : ℝ} (hr : 2 ≤ r) (x : E) :
    ‖fderiv ℝ (fun x : E ↦ ‖x‖ ^ (r - 2) • x) x‖ ≤ (r - 1) * ‖x‖ ^ (r - 2) := by
  have hr2 : 0 ≤ r - 2 := by linarith
  rw [(hasFDerivAt_norm_rpow_smul hr x).fderiv]
  calc _ ≤ ‖x‖ ^ (r - 2) * 1 + (r - 2) * ‖x‖ ^ (r - 4) * (‖x‖ * ‖x‖) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, norm_mul, Real.norm_of_nonneg hr2,
          Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ (r - 2)),
          Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ (r - 4)),
          ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
        gcongr
        exact ContinuousLinearMap.norm_id_le
    _ = ‖x‖ ^ (r - 2) + (r - 2) * (‖x‖ ^ (r - 4) * ‖x‖ ^ 2) := by ring
    _ ≤ ‖x‖ ^ (r - 2) + (r - 2) * ‖x‖ ^ (r - 2) := by
        gcongr; exact rpow_sub_four_mul_sq_le (norm_nonneg x)
    _ = _ := by ring

/-- The trace of `D(‖x‖^{r-2} x) ∘ T` in an orthonormal basis of `n` vectors is at most
`(n + r - 2) ‖x‖^{r-2} ‖T‖`, `r ≥ 2`. -/
theorem abs_sum_inner_fderiv_norm_rpow_smul_le {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {r : ℝ} (hr : 2 ≤ r) (x : E) (T : E →L[ℝ] E) :
    |∑ i, ⟪b i, fderiv ℝ (fun x : E ↦ ‖x‖ ^ (r - 2) • x) x (T (b i))⟫| ≤
      (Fintype.card ι + r - 2) * (‖x‖ ^ (r - 2) * ‖T‖) := by
  have hr2 : 0 ≤ r - 2 := by linarith
  have h5 : 0 ≤ ‖x‖ ^ (r - 2) := by positivity
  have h6 : 0 ≤ ‖x‖ ^ (r - 4) := by positivity
  have h1 : |∑ i, ⟪b i, T (b i)⟫| ≤ Fintype.card ι * ‖T‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
      (abs_real_inner_le_norm _ _).trans ?_).trans_eq (by simp : ∑ _i : ι, ‖T‖ = _))
    simpa using T.le_opNorm (b i)
  have h2 : |⟪x, T x⟫| ≤ ‖x‖ ^ 2 * ‖T‖ := (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)).trans_eq (by ring))
  have h3 : ∑ i, ⟪b i, fderiv ℝ (fun x : E ↦ ‖x‖ ^ (r - 2) • x) x (T (b i))⟫ =
      ‖x‖ ^ (r - 2) * ∑ i, ⟪b i, T (b i)⟫ + (r - 2) * ‖x‖ ^ (r - 4) * ⟪x, T x⟫ := by
    have h4 : ⟪x, T x⟫ = ∑ i, ⟪b i, x⟫ * ⟪x, T (b i)⟫ := by
      simp_rw [← inner_smul_right, ← inner_sum, ← map_smul, ← map_sum, b.sum_repr']
    rw [(hasFDerivAt_norm_rpow_smul hr x).fderiv, h4, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      ContinuousLinearMap.id_apply, inner_add_right, inner_smul_right]
    ring
  rw [h3]
  calc _ ≤ ‖x‖ ^ (r - 2) * (Fintype.card ι * ‖T‖) +
        (r - 2) * ‖x‖ ^ (r - 4) * (‖x‖ ^ 2 * ‖T‖) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg h5, abs_of_nonneg (mul_nonneg hr2 h6)]
        gcongr
    _ = Fintype.card ι * (‖x‖ ^ (r - 2) * ‖T‖) +
        (r - 2) * (‖x‖ ^ (r - 4) * ‖x‖ ^ 2 * ‖T‖) := by ring
    _ ≤ Fintype.card ι * (‖x‖ ^ (r - 2) * ‖T‖) + (r - 2) * (‖x‖ ^ (r - 2) * ‖T‖) := by
        gcongr; exact rpow_sub_four_mul_sq_le (norm_nonneg x)
    _ = _ := by ring

end PDEResLib
