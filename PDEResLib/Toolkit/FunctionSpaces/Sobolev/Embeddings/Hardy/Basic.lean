import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Holder.Basic
import PDEResLib.Toolkit.MeasureTheory.Integrals.Fatou
import PDEResLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Hardy's inequality

Let `E` be a finite-dimensional real inner-product space of dimension `n ≥ 3` with an additive
Haar measure `μ`. Hardy's inequality with the sharp constant:

  `∫ u² / ‖x‖² ≤ (2 / (n - 2))² ∫ ‖Du‖²`,

for `u ∈ C¹_c(E)` and for `u ∈ W^{1,2}(E) = H¹(E)` (Evans §5.8.4, Theorem 7), together with
`u / ‖x‖ ∈ L²(E)`. Here `Du` is measured pointwise in the operator norm, which is the Euclidean
norm of the gradient. Both sides scale in the same way under a change of Haar measure.

## Main results

* `LipschitzWith.integral_fderiv_apply_self_eq`: `∫ Dw(x) x = -n ∫ w` for `w` Lipschitz with compact
  support (`div x = n`).
* `PDEResLib.integral_mul_div_norm_sq_add_sq_eq`: integration by parts of `w ∈ C¹_c(E)` against
  the regularized radial field `x / (‖x‖² + ε)`, whose divergence is
  `((n - 2) ‖x‖² + n ε) / (‖x‖² + ε)²`.
* `PDEResLib.setIntegral_identity_ball`: the same on `B = B(0, r)` for `u²`, `u ∈ C¹(E)`, with the
  field `x (1 / (‖x‖² + ε) - 1 / (r² + ε))`, which vanishes on `∂B`.
* `PDEResLib.setIntegral_sq_div_norm_sq_le_ball_add`: for `u ∈ C¹(E)`, Hardy's inequality on `B`
  with the sharp constant and an additional multiple of `∫_B u² / r²`.
* `PDEResLib.integral_sq_div_norm_sq_le`: Hardy's inequality for `u ∈ C¹_c(E)`;
  `PDEResLib.eLpNorm_div_norm_le`: the same in `L²` form, `‖u / ‖x‖‖₂ ≤ 2 / (n - 2) ‖Du‖₂`.
* `PDEResLib.setIntegral_sq_div_norm_sq_le_of_tsupport_subset`: for `u ∈ C¹` supported in the
  ball `B(0, r)`, `∫_{B(0, r)} u² / ‖x‖² ≤ 4 / (n - 2)² ∫_{B(0, r)} (‖Du‖² + u² / r²)`.
* `PDEResLib.MemWkp.eLpNorm_div_norm_le`, `PDEResLib.MemWkp.integral_sq_div_norm_sq_le`: Hardy's
  inequality on `W^{1,2}(E)`.

## Implementation notes

* Everything follows from `∫ Dw(x) x = -n ∫ w`. For `h ∈ C¹(E)` vanishing on `∂B` the extension of
  `h` by zero outside `B` is Lipschitz with compact support, so the identity holds on `B`
  (`PDEResLib.setIntegral_ball_fderiv_apply_self_eq`) without a divergence theorem on `B`.
* The field `x / ‖x‖²` is singular at `0`; it is replaced by `x / (‖x‖² + ε)`, and `ε ↓ 0` by
  Fatou's lemma (`PDEResLib.integrable_sq_div_norm_sq_of_forall_le`).
* The sharp inequality on `E` is the limit `r → ∞` of the inequality on `B(0, r)`.
* `W^{1,2}(E)` follows by density of `C¹_c(E)` (`PDEResLib.MemWkp.exists_contDiff_tendsto`) and
  `PDEResLib.integrable_sq_div_norm_sq_of_tendsto`.
-/

open MeasureTheory Set Filter Topology Metric Module
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The regularized radial field `x / (‖x‖² + ε)` -/

/-- The derivative of the component `y ↦ ⟪v, y⟫ / (‖y‖² + ε)` of the regularized radial field. -/
theorem hasFDerivAt_inner_div_norm_sq_add {ε : ℝ} (hε : 0 < ε) (v x : E) :
    HasFDerivAt (fun y : E ↦ ⟪v, y⟫ / (‖y‖ ^ 2 + ε))
      ((‖x‖ ^ 2 + ε)⁻¹ • innerSL ℝ v -
        (⟪v, x⟫ * ((‖x‖ ^ 2 + ε) ^ 2)⁻¹) • (2 • innerSL ℝ x)) x := by
  have h1 := (innerSL ℝ v).hasFDerivAt (x := x)
  have h2 := (hasDerivAt_inv (by positivity : ‖x‖ ^ 2 + ε ≠ 0)).comp_hasFDerivAt x
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const ε)
  have e : (fun y : E ↦ ⟪v, y⟫ / (‖y‖ ^ 2 + ε)) =
      ⇑(innerSL ℝ v) * (fun y : ℝ ↦ y⁻¹) ∘ fun x : E ↦ ‖x‖ ^ 2 + ε := by
    funext y; simp [div_eq_mul_inv]
  rw [e]
  refine (h1.mul h2).congr_fderiv ?_
  ext y
  simp [smul_eq_mul]
  ring

/-- `∂_v [⟪v, y⟫ / (‖y‖² + ε)] = ‖v‖² / (‖x‖² + ε) - 2 ⟪v, x⟫² / (‖x‖² + ε)²`. -/
theorem fderiv_inner_div_norm_sq_add_apply {ε : ℝ} (hε : 0 < ε) (v x : E) :
    fderiv ℝ (fun y : E ↦ ⟪v, y⟫ / (‖y‖ ^ 2 + ε)) x v =
      ‖v‖ ^ 2 / (‖x‖ ^ 2 + ε) - 2 * ⟪v, x⟫ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2 := by
  rw [(hasFDerivAt_inner_div_norm_sq_add hε v x).fderiv]
  simp [real_inner_comm x v]
  ring

/-- The derivative of `y ↦ (‖y‖² + ε)⁻¹`. -/
theorem hasFDerivAt_inv_norm_sq_add {ε : ℝ} (hε : 0 < ε) (x : E) :
    HasFDerivAt (fun y : E ↦ (‖y‖ ^ 2 + ε)⁻¹)
      (-((‖x‖ ^ 2 + ε) ^ 2)⁻¹ • 2 • innerSL ℝ x) x :=
  (hasDerivAt_inv (by positivity : ‖x‖ ^ 2 + ε ≠ 0)).comp_hasFDerivAt x
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const ε)

/-- The function `y ↦ (‖y‖² + ε)⁻¹` is smooth. -/
theorem contDiff_inv_norm_sq_add {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ fun y : E ↦ (‖y‖ ^ 2 + ε)⁻¹ :=
  ((contDiff_norm_sq ℝ).add contDiff_const).inv fun y ↦ by positivity

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-! ### Integration by parts against the field `x` -/

/-- **`div x = n`**: `∫ Dw(x) x = -n ∫ w` for Lipschitz `w` with compact support. -/
theorem _root_.LipschitzWith.integral_fderiv_apply_self_eq {w : E → ℝ} {C : ℝ≥0}
    (hw : LipschitzWith C w) (hwc : HasCompactSupport w) :
    ∫ x, fderiv ℝ w x x ∂μ = -(finrank ℝ E : ℝ) * ∫ x, w x ∂μ := by
  set b := stdOrthonormalBasis ℝ E
  have hd := hw.ae_differentiableAt (μ := μ)
  have hi (i) : Integrable (fun x ↦ ⟪b i, x⟫ * fderiv ℝ w x (b i)) μ := by
    rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport w) fun x hx ↦
      tsupport_fderiv_subset ℝ (subset_tsupport _ fun h ↦ hx (by simp [h]))]
    exact ((by fun_prop : Continuous fun x ↦ ⟪b i, x⟫).continuousOn.integrableOn_compact
      hwc).mul_bdd (c := C * ‖b i‖) (measurable_fderiv_apply_const ℝ w _).aestronglyMeasurable
        (.of_forall fun x ↦ (fderiv ℝ w x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hw) _)
  have hibp (i) : ∫ x, ⟪b i, x⟫ * fderiv ℝ w x (b i) ∂μ = -∫ x, w x ∂μ := by
    have h := (innerSL ℝ (b i)).lipschitzWith.integral_lineDeriv_mul_eq (μ := μ) hw hwc (b i)
    simp only [(innerSL ℝ (b i)).differentiableAt.lineDeriv_eq_fderiv, ContinuousLinearMap.fderiv,
      innerSL_apply_apply, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, one_mul] at h
    rw [h, ← integral_neg]
    exact integral_congr_ae (hd.mono fun x hx ↦ by simp [hx.lineDeriv_eq_fderiv, mul_comm])
  have hs (x : E) : fderiv ℝ w x x = ∑ i, ⟪b i, x⟫ * fderiv ℝ w x (b i) := by
    have := congrArg (fderiv ℝ w x) (b.sum_repr' x)
    simpa using this.symm
  simp [hs, integral_finsetSum _ fun i _ ↦ hi i, hibp]

/-- **`div x = n`**: `∫ Dw(x) x = -n ∫ w` for `w ∈ C¹_c(E)`. -/
theorem integral_fderiv_apply_self_eq {w : E → ℝ} (hw : ContDiff ℝ 1 w)
    (hwc : HasCompactSupport w) :
    ∫ x, fderiv ℝ w x x ∂μ = -(finrank ℝ E : ℝ) * ∫ x, w x ∂μ :=
  (ContDiff.lipschitzWith_of_hasCompactSupport hwc hw one_ne_zero).choose_spec
    |>.integral_fderiv_apply_self_eq hwc

/-- **`div x = n` on a ball**: `∫_B Dh(x) x = -n ∫_B h`, `B = B(0, r)`, for `h ∈ C¹_c(E)` with `h ≥
0` in `B` and `h ≤ 0` outside `B` (so that `h = 0` on `∂B`): the positive part of `h` is Lipschitz
and vanishes outside `B`. -/
theorem setIntegral_ball_fderiv_apply_self_eq {h : E → ℝ} (hh : ContDiff ℝ 1 h)
    (hc : HasCompactSupport h) {r : ℝ} (hr : 0 < r) (hin : ∀ x, ‖x‖ < r → 0 ≤ h x)
    (hout : ∀ x, r ≤ ‖x‖ → h x ≤ 0) :
    ∫ x in ball 0 r, fderiv ℝ h x x ∂μ = -(finrank ℝ E : ℝ) * ∫ x in ball 0 r, h x ∂μ := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (f := h) hc hh one_ne_zero
  have key := (hC.max_const 0).integral_fderiv_apply_self_eq (μ := μ)
    (hc.mono fun x hx h0 ↦ hx (by simp [h0]))
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  refine (integral_congr_ae ?_).trans (key.trans (congrArg _ (integral_congr_ae ?_)))
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 
      (Measure.addHaar_sphere_of_ne_zero μ (0 : E) hr.ne')] with x hx
    rcases lt_or_gt_of_ne (mem_sphere_zero_iff_norm.not.1 hx) with h1 | h1
    · rw [indicator_of_mem (mem_ball_zero_iff.2 h1)]
      rw [EventuallyEq.fderiv_eq (f₁ := h)]
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h1)] with y hy
      exact (max_eq_left (hin y hy)).symm
    · rw [indicator_of_notMem (mem_ball_zero_iff.not.2 h1.not_gt), EventuallyEq.fderiv_eq
        (f := fun _ ↦ (0 : ℝ))]
      · simp
      · filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h1)] with y hy
        exact max_eq_right (hout y hy.le)
  · refine .of_forall fun x ↦ ?_
    by_cases hx : ‖x‖ < r
    · simp [hx, hin x hx]
    · simp [hx, hout x (not_lt.1 hx)]

/-- **Integration by parts against the regularized radial field** `V x = x / (‖x‖² + ε)`, whose
divergence is `((n - 2) ‖x‖² + n ε) / (‖x‖² + ε)²`: for `w ∈ C¹_c(E)`,
`∫ w ((n - 2) ‖x‖² + n ε) / (‖x‖² + ε)² = -∫ Dw(x) x / (‖x‖² + ε)`. -/
theorem integral_mul_div_norm_sq_add_sq_eq {w : E → ℝ} (hw : ContDiff ℝ 1 w)
    (hwc : HasCompactSupport w) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, w x * (((finrank ℝ E : ℝ) - 2) * ‖x‖ ^ 2 + finrank ℝ E * ε) / (‖x‖ ^ 2 + ε) ^ 2 ∂μ =
      -∫ x, fderiv ℝ w x x / (‖x‖ ^ 2 + ε) ∂μ := by
  have hq := (contDiff_inv_norm_sq_add (E := E) hε).of_le (m := 1) (by simp)
  have hc := hw.continuous
  have hD := hw.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (hwc.mul_right)
    (hw.mul hq) one_ne_zero
  have key := hC.integral_fderiv_apply_self_eq (μ := μ) hwc.mul_right
  have hi₁ : Integrable (fun x ↦ w x * (((finrank ℝ E : ℝ) - 2) * ‖x‖ ^ 2 + finrank ℝ E * ε) /
      (‖x‖ ^ 2 + ε) ^ 2) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ 
      (hwc.mono fun x hx h ↦ hx (by simp [h]))
    fun_prop (disch := intros; positivity)
  have hi₂ : Integrable (fun x ↦ fderiv ℝ w x x / (‖x‖ ^ 2 + ε)) μ := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop (disch := intros; positivity))
      ((hwc.fderiv ℝ).mono fun x hx h ↦ hx (by simp [h]))
  rw [eq_neg_iff_add_eq_zero, ← integral_add hi₁ hi₂, ← sub_eq_zero.2 key, neg_mul,
    sub_neg_eq_add, ← integral_const_mul, ← integral_add]
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have := ((hw.differentiable one_ne_zero x).hasFDerivAt.mul
      (hasFDerivAt_inv_norm_sq_add hε x)).fderiv
    simp only [Pi.mul_def] at this ⊢
    rw [this]
    simp
    field_simp
    ring
  · have := (hw.mul hq).continuous_fderiv one_ne_zero
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) ((hwc.mul_right.fderiv ℝ).mono
      fun x hx h ↦ hx ((congrArg (· x) h).trans (zero_apply x)))
  · exact ((hc.mul hq.continuous).integrable_of_hasCompactSupport hwc.mul_right).const_mul _

/-- **The regularized identity on `E` for compactly supported weights**: for `w ∈ C¹_c(E)`,
`ε, r > 0` and `ψ(x) = 1/(‖x‖² + ε) - 1/(r² + ε)`,
`∫ w ((n-2)‖x‖² + nε)/(‖x‖² + ε)² - n/(r² + ε) ∫ w = -∫ Dw(x)(x) ψ(x)`. -/
theorem integral_mul_div_sub_eq {w : E → ℝ} (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w)
    {ε : ℝ} (hε : 0 < ε) (r : ℝ) (hr : 0 < r) :
    ∫ x, w x * (((finrank ℝ E : ℝ) - 2) * ‖x‖ ^ 2 + finrank ℝ E * ε) / (‖x‖ ^ 2 + ε) ^ 2 ∂μ -
        finrank ℝ E / (r ^ 2 + ε) * ∫ x, w x ∂μ =
      -∫ x, fderiv ℝ w x x * (1 / (‖x‖ ^ 2 + ε) - 1 / (r ^ 2 + ε)) ∂μ := by
  have h1 := integral_mul_div_norm_sq_add_sq_eq (μ := μ) hw hwc hε
  have h2 := integral_fderiv_apply_self_eq (μ := μ) hw hwc
  have hDw : Continuous fun x ↦ fderiv ℝ w x x :=
    (hw.continuous_fderiv one_ne_zero).clm_apply continuous_id
  have hsupp : HasCompactSupport fun x ↦ fderiv ℝ w x x :=
    (hwc.fderiv ℝ).mono fun x hx h ↦ hx (by simp [h])
  have hpos : ∀ x : E, 0 < ‖x‖ ^ 2 + ε := fun x ↦ by positivity
  have hi1 : Integrable (fun x ↦ fderiv ℝ w x x / (‖x‖ ^ 2 + ε)) μ :=
    (hDw.div ((continuous_norm.pow 2).add continuous_const) fun x ↦ (hpos x).ne')
      |>.integrable_of_hasCompactSupport (hsupp.mono fun x hx h ↦ hx (by simp [h]))
  have hi2 : Integrable (fun x ↦ fderiv ℝ w x x) μ := hDw.integrable_of_hasCompactSupport hsupp
  have hr2 : r ^ 2 + ε ≠ 0 := by positivity
  rw [h1]
  have e : ∫ x, fderiv ℝ w x x * (1 / (‖x‖ ^ 2 + ε) - 1 / (r ^ 2 + ε)) ∂μ =
      ∫ x, fderiv ℝ w x x / (‖x‖ ^ 2 + ε) ∂μ - (r ^ 2 + ε)⁻¹ * ∫ x, fderiv ℝ w x x ∂μ := by
    rw [← integral_const_mul, ← integral_sub hi1 (hi2.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only
    field_simp
  rw [e, h2]
  field_simp
  ring

/-! ### The regularized identity and estimate on a ball -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A continuous function is integrable on every ball around `0`. -/
theorem _root_.Continuous.integrableOn_ball [ProperSpace E] [IsFiniteMeasureOnCompacts μ]
    {h : E → ℝ} (hh : Continuous h) (r : ℝ) : IntegrableOn h (ball 0 r) μ :=
  (hh.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall

/-- **The regularized identity on the ball**: for `u ∈ C¹(E)`, `r, ε > 0`, `B = B(0, r)`,
`∫_B u² ((n-2)‖x‖² + nε)/(‖x‖² + ε)² - n/(r² + ε) ∫_B u²
  = -∫_B 2u Du(x)(x) (1/(‖x‖² + ε) - 1/(r² + ε))`. -/
theorem setIntegral_identity_ball {r : ℝ} (hr : 0 < r) {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x in ball 0 r, u x ^ 2 * (((finrank ℝ E : ℝ) - 2) * ‖x‖ ^ 2 + finrank ℝ E * ε) /
        (‖x‖ ^ 2 + ε) ^ 2 ∂μ - finrank ℝ E / (r ^ 2 + ε) * ∫ x in ball 0 r, u x ^ 2 ∂μ =
      -∫ x in ball 0 r, 2 * u x * fderiv ℝ u x x * (1 / (‖x‖ ^ 2 + ε) - 1 / (r ^ 2 + ε)) ∂μ := by
  have hq := (contDiff_inv_norm_sq_add (E := E) hε).of_le (m := 1) (by simp)
  have hc := hu.continuous
  have hD := hu.continuous_fderiv one_ne_zero
  set g : E → ℝ := fun y ↦ u y ^ 2 * ((‖y‖ ^ 2 + ε)⁻¹ - (r ^ 2 + ε)⁻¹)
  have hg : ContDiff ℝ 1 g := (hu.pow 2).mul (hq.sub contDiff_const)
  have key : ∫ x in ball 0 r, fderiv ℝ g x x ∂μ =
      -(finrank ℝ E : ℝ) * ∫ x in ball 0 r, g x ∂μ := by
    let χ : ContDiffBump (0 : E) := ⟨r, r + 1, hr, by linarith⟩
    have h := setIntegral_ball_fderiv_apply_self_eq (μ := μ) (χ.contDiff.mul hg)
      χ.hasCompactSupport.mul_right hr
      (fun x hx ↦ mul_nonneg χ.nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.2 (by gcongr))))
      fun x hx ↦ mul_nonpos_of_nonneg_of_nonpos χ.nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.2 (by gcongr)))
    have e : ∀ x ∈ ball (0 : E) r, (fun y ↦ χ y * g y) =ᶠ[𝓝 x] g := fun x hx ↦ by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
    rwa [setIntegral_congr_fun measurableSet_ball fun x hx ↦ by rw [(e x hx).fderiv_eq],
      setIntegral_congr_fun measurableSet_ball fun x hx ↦ (e x hx).eq_of_nhds] at h
  have hDg := hg.continuous_fderiv one_ne_zero
  rw [eq_neg_iff_add_eq_zero, ← integral_const_mul, ← integral_sub, ← integral_add,
    ← sub_eq_zero.2 key, neg_mul, sub_neg_eq_add, ← integral_const_mul, ← integral_add]
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have := (((hu.differentiable one_ne_zero x).hasFDerivAt.pow 2).mul
      ((hasFDerivAt_inv_norm_sq_add hε x).sub_const (r ^ 2 + ε)⁻¹)).fderiv
    simp only [g, Pi.mul_def] at this ⊢
    rw [this]
    simp
    field_simp
    ring
  all_goals
    exact Continuous.integrableOn_ball (by fun_prop (disch := intros; positivity)) r

/-- `2ab ≤ t a² + b² / t` for `t > 0`. -/
private theorem two_mul_le_mul_sq_add_div {a b t : ℝ} (ht : 0 < t) :
    2 * a * b ≤ t * a ^ 2 + b ^ 2 / t := by
  have h : t * a ^ 2 + b ^ 2 / t - 2 * a * b = (t * a - b) ^ 2 / t := by
    field_simp; ring
  have : 0 ≤ (t * a - b) ^ 2 / t := by positivity
  linarith
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **The regularized Hardy estimate on a ball**: for `u ∈ C¹(E)`, `n ≥ 3`, `r, ε > 0`, `B = B(0,
r)`, `∫_B u² ‖x‖² / (‖x‖² + ε)² ≤ (2 / (n - 2))² ∫_B ‖Du‖² + 2n / (n - 2) r⁻² ∫_B u²`. -/
theorem setIntegral_sq_mul_div_le_ball_add (hn : 3 ≤ finrank ℝ E) {r : ℝ} (hr : 0 < r)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) {ε : ℝ} (hε : 0 < ε) :
    ∫ x in ball 0 r, u x ^ 2 * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2) ∂μ ≤
      (2 / ((finrank ℝ E : ℝ) - 2)) ^ 2 * ∫ x in ball 0 r, ‖fderiv ℝ u x‖ ^ 2 ∂μ +
        2 * finrank ℝ E / ((finrank ℝ E : ℝ) - 2) * ((∫ x in ball 0 r, u x ^ 2 ∂μ) / r ^ 2) := by
  have hid := setIntegral_identity_ball (μ := μ) hr hu hε
  have hu' := hu.continuous
  have hD := hu.continuous_fderiv one_ne_zero
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn3 : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
  obtain ⟨c, hc⟩ : ∃ c, c = n - 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by linarith
  rw [← hc] at hid ⊢
  have key : ∫ x in ball 0 r, (c / 2 * (u x ^ 2 * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2)) -
      2 / c * ‖fderiv ℝ u x‖ ^ 2) ∂μ ≤ ∫ x in ball 0 r,
        (u x ^ 2 * (c * ‖x‖ ^ 2 + n * ε) / (‖x‖ ^ 2 + ε) ^ 2 +
          2 * u x * fderiv ℝ u x x * (1 / (‖x‖ ^ 2 + ε) - 1 / (r ^ 2 + ε))) ∂μ := by
    refine setIntegral_mono_on
      (Continuous.integrableOn_ball (by fun_prop (disch := intros; positivity)) r)
      (Continuous.integrableOn_ball (by fun_prop (disch := intros; positivity)) r)
      measurableSet_ball fun x hx ↦ ?_
    have hxr : ‖x‖ < r := by simpa using hx
    have hψ : 0 ≤ 1 / (‖x‖ ^ 2 + ε) - 1 / (r ^ 2 + ε) := sub_nonneg.2 (by gcongr)
    have hψ' : 1 / (‖x‖ ^ 2 + ε) - 1 / (r ^ 2 + ε) ≤ 1 / (‖x‖ ^ 2 + ε) :=
      sub_le_self _ (by positivity)
    set ψ := 1 / (‖x‖ ^ 2 + ε) - 1 / (r ^ 2 + ε)
    have h1 : -(2 * u x * fderiv ℝ u x x * ψ) ≤
        2 * (|u x| * (‖x‖ / (‖x‖ ^ 2 + ε))) * ‖fderiv ℝ u x‖ := calc
      _ ≤ |2 * u x * fderiv ℝ u x x * ψ| := neg_le_abs _
      _ = 2 * |u x| * ‖fderiv ℝ u x x‖ * ψ := by simp [abs_mul, abs_of_nonneg hψ]
      _ ≤ 2 * |u x| * (‖fderiv ℝ u x‖ * ‖x‖) * (1 / (‖x‖ ^ 2 + ε)) := by
        gcongr; exact (fderiv ℝ u x).le_opNorm x
      _ = _ := by ring
    set a := |u x| * (‖x‖ / (‖x‖ ^ 2 + ε)) with ha
    have h2 := two_mul_le_mul_sq_add_div (a := a) (b := ‖fderiv ℝ u x‖) (half_pos hc0)
    rw [show ‖fderiv ℝ u x‖ ^ 2 / (c / 2) = 2 / c * ‖fderiv ℝ u x‖ ^ 2 by field_simp] at h2
    have h3 : a ^ 2 = u x ^ 2 * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2) := by
      rw [ha, mul_pow, sq_abs, div_pow]
    have h4 : c * a ^ 2 ≤ u x ^ 2 * (c * ‖x‖ ^ 2 + n * ε) / (‖x‖ ^ 2 + ε) ^ 2 := calc
      _ = u x ^ 2 * (c * ‖x‖ ^ 2 + 0) / (‖x‖ ^ 2 + ε) ^ 2 := by rw [h3]; ring
      _ ≤ _ := by gcongr; positivity
    rw [← h3]
    linarith
  rw [integral_sub, integral_add, integral_const_mul, integral_const_mul] at key
  · have hS : 0 ≤ ∫ x in ball 0 r, u x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    have h5 : n / (r ^ 2 + ε) * ∫ x in ball 0 r, u x ^ 2 ∂μ ≤
        n / r ^ 2 * ∫ x in ball 0 r, u x ^ 2 ∂μ := by gcongr; linarith
    have h6 := mul_le_mul_of_nonneg_left ((key.trans_eq
      (by linarith)).trans h5) (by positivity : 0 ≤ 2 / c)
    refine le_of_sub_nonneg ((sub_nonneg.2 h6).trans_eq ?_)
    field_simp
    ring
  all_goals exact Continuous.integrableOn_ball (by fun_prop (disch := intros; positivity)) r

/-! ### Hardy's inequality for `C¹` functions -/

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [BorelSpace E] in
/-- **The limit `ε ↓ 0`**: if `u² ‖x‖² / (‖x‖² + ε)²` is integrable with integral at most `C` for
every `ε > 0`, then `u² / ‖x‖²` is integrable with integral at most `C`. -/
theorem integrable_sq_div_norm_sq_of_forall_le {ν : Measure E} {u : E → ℝ}
    (_hu : AEStronglyMeasurable u ν) {C : ℝ}
    (hint : ∀ ε : ℝ, 0 < ε → Integrable (fun x ↦ u x ^ 2 * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2)) ν)
    (hle : ∀ ε : ℝ, 0 < ε → ∫ x, u x ^ 2 * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2) ∂ν ≤ C) :
    Integrable (fun x ↦ u x ^ 2 / ‖x‖ ^ 2) ν ∧ ∫ x, u x ^ 2 / ‖x‖ ^ 2 ∂ν ≤ C := by
  refine integrable_and_integral_le_of_tendsto (fun n : ℕ ↦ hint (1 / (n + 1)) (by positivity))
    (fun n ↦ .of_forall fun x ↦ by positivity) (.of_forall fun x ↦ ?_) tendsto_const_nhds
    fun n ↦ hle _ (by positivity)
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx2 : ‖x‖ ^ 2 ≠ 0 := by positivity
  have h : Tendsto (fun n : ℕ ↦ u x ^ 2 * (‖x‖ ^ 2 / (‖x‖ ^ 2 + 1 / ((n : ℝ) + 1)) ^ 2)) atTop
      (𝓝 (u x ^ 2 * (‖x‖ ^ 2 / (‖x‖ ^ 2 + 0) ^ 2))) :=
    (tendsto_const_nhds.div ((tendsto_one_div_add_atTop_nhds_zero_nat.const_add _).pow 2)
      (pow_ne_zero 2 (by rwa [add_zero]))).const_mul _
  rwa [add_zero, sq (‖x‖ ^ 2), div_mul_cancel_left₀ hx2, ← div_eq_mul_inv] at h

/-- **Hardy's inequality on a ball for `C¹` functions**, `n ≥ 3`, `r > 0`, without support condition
and with separate constants: `u² / ‖x‖²` is integrable on `B = B(0, r)` and
`∫_B u² / ‖x‖² ≤ (2 / (n - 2))² ∫_B ‖Du‖² + 2n / (n - 2) r⁻² ∫_B u²`. -/
theorem setIntegral_sq_div_norm_sq_le_ball_add (hn : 3 ≤ finrank ℝ E) {r : ℝ} (hr : 0 < r)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    IntegrableOn (fun x ↦ u x ^ 2 / ‖x‖ ^ 2) (ball 0 r) μ ∧ ∫ x in ball 0 r, u x ^ 2 / ‖x‖ ^ 2 ∂μ ≤
      (2 / ((finrank ℝ E : ℝ) - 2)) ^ 2 * ∫ x in ball 0 r, ‖fderiv ℝ u x‖ ^ 2 ∂μ +
        2 * finrank ℝ E / ((finrank ℝ E : ℝ) - 2) * ((∫ x in ball 0 r, u x ^ 2 ∂μ) / r ^ 2) := by
  refine integrable_sq_div_norm_sq_of_forall_le
    hu.continuous.aestronglyMeasurable (fun ε hε ↦ ?_)
    fun ε hε ↦ setIntegral_sq_mul_div_le_ball_add hn hr hu hε
  have := hu.continuous
  exact Continuous.integrableOn_ball (by fun_prop (disch := intros; positivity)) r

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `u / ‖x‖ ∈ L²(ν)` if `u² / ‖x‖²` is integrable. -/
theorem memLp_div_norm_of_integrable {ν : Measure E} {u : E → ℝ} (hu : AEStronglyMeasurable u ν)
    (h : Integrable (fun x ↦ u x ^ 2 / ‖x‖ ^ 2) ν) : MemLp (fun x ↦ u x / ‖x‖) 2 ν :=
  (memLp_two_iff_integrable_sq (hu.aemeasurable.div
    continuous_norm.measurable.aemeasurable).aestronglyMeasurable).2
      (by simpa only [Pi.div_apply, div_pow] using h)

/-- **Hardy's inequality for `C¹_c` functions**: for `u ∈ C¹_c(E)`, `n = dim E ≥ 3`,
`u² / ‖x‖²` is integrable and `∫ u² / ‖x‖² ≤ (2 / (n - 2))² ∫ ‖Du‖²` (the sharp constant). -/
theorem integral_sq_div_norm_sq_le (hn : 3 ≤ finrank ℝ E) {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) :
    Integrable (fun x ↦ u x ^ 2 / ‖x‖ ^ 2) μ ∧
      ∫ x, u x ^ 2 / ‖x‖ ^ 2 ∂μ ≤
        (2 / ((finrank ℝ E : ℝ) - 2)) ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  obtain ⟨R, hR, hs⟩ := huc.isBounded.subset_ball_lt 0 0
  have h0 {r : ℝ} (hr : R ≤ r) (x) (hx : x ∉ ball (0 : E) r) : u x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (ball_subset_ball hr (hs h))
  have h0' {r : ℝ} (hr : R ≤ r) (x) (hx : x ∉ ball (0 : E) r) : fderiv ℝ u x = 0 :=
    fderiv_of_notMem_tsupport ℝ fun h ↦ hx (ball_subset_ball hr (hs h))
  have key {r : ℝ} (hr : R ≤ r) := setIntegral_sq_div_norm_sq_le_ball_add (μ := μ) hn
    (hR.trans_le hr) hu
  refine ⟨(integrableOn_iff_integrable_of_support_subset fun x hx ↦ by_contra fun h ↦
    hx (by simp [h0 le_rfl x h])).1 (key le_rfl).1, ?_⟩
  have hlim := (((tendsto_const_nhds (x := ∫ x, u x ^ 2 ∂μ)).div_atTop
    (tendsto_pow_atTop (α := ℝ) two_ne_zero)).const_mul
      (2 * finrank ℝ E / ((finrank ℝ E : ℝ) - 2))).const_add
        ((2 / ((finrank ℝ E : ℝ) - 2)) ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ)
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto hlim ((eventually_ge_atTop R).mono fun r hr ↦ ?_)
  have h := (key hr).2
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [h0 hr x hx],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [h0' hr x hx],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [h0 hr x hx]] at h

/-- **Hardy's inequality on a ball for `C¹` functions supported in the ball**, in the form
`∫_{B(0, r)} u² / ‖x‖² ≤ 4 / (n - 2)² ∫_{B(0, r)} (‖Du‖² + u² / r²)`, `n ≥ 3`, together with
`u / ‖x‖ ∈ L²(B(0, r))`. -/
theorem setIntegral_sq_div_norm_sq_le_of_tsupport_subset (hn : 3 ≤ finrank ℝ E) {r : ℝ}
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    (hsupp : tsupport u ⊆ ball 0 r) :
    MemLp (fun x ↦ u x / ‖x‖) 2 (μ.restrict (ball 0 r)) ∧
      ∫ x in ball 0 r, u x ^ 2 / ‖x‖ ^ 2 ∂μ ≤
        4 / ((finrank ℝ E : ℝ) - 2) ^ 2 *
          ∫ x in ball 0 r, (‖fderiv ℝ u x‖ ^ 2 + u x ^ 2 / r ^ 2) ∂μ := by
  obtain ⟨hint, hle⟩ := integral_sq_div_norm_sq_le (μ := μ) hn hu huc
  have hm : AEStronglyMeasurable (fun x ↦ u x / ‖x‖) (μ.restrict (ball 0 r)) :=
    (hu.continuous.measurable.div continuous_norm.measurable).aestronglyMeasurable
  have hoff : ∀ x ∉ ball (0 : E) r, u x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)
  have hDoff : ∀ x ∉ ball (0 : E) r, fderiv ℝ u x = 0 := fun x hx ↦
    fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hsupp h)
  have hDu : Continuous fun x ↦ ‖fderiv ℝ u x‖ ^ 2 :=
    (hu.continuous_fderiv one_ne_zero).norm.pow 2
  have hDi : Integrable (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) μ :=
    hDu.integrable_of_hasCompactSupport ((huc.fderiv ℝ).mono fun x hx h ↦ hx (by simp [h]))
  have hui : Integrable (fun x ↦ u x ^ 2 / r ^ 2) μ :=
    ((hu.continuous.pow 2).div_const _).integrable_of_hasCompactSupport
      (huc.mono fun x hx h ↦ hx (by simp [h]))
  refine ⟨(memLp_two_iff_integrable_sq hm).2 ((hint.restrict).congr
    (Eventually.of_forall fun x ↦ by simp [div_pow])), ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hoff x hx]]
  calc ∫ x, u x ^ 2 / ‖x‖ ^ 2 ∂μ
      ≤ (2 / ((finrank ℝ E : ℝ) - 2)) ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := hle
    _ = 4 / ((finrank ℝ E : ℝ) - 2) ^ 2 * ∫ x in ball 0 r, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hDoff x hx],
          div_pow]
        norm_num
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono hDi.integrableOn
          (hDi.add hui).integrableOn fun x ↦ ?_) (by positivity)
        have : 0 ≤ u x ^ 2 / r ^ 2 := by positivity
        linarith

/-- **Hardy's inequality for `C¹_c` functions**, in `L²` form:
`‖u / ‖x‖‖_{L²} ≤ 2 / (n - 2) ‖Du‖_{L²}` for `u ∈ C¹_c(E)`, `n ≥ 3`. -/
theorem eLpNorm_div_norm_le (hn : 3 ≤ finrank ℝ E) {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) :
    eLpNorm (fun x ↦ u x / ‖x‖) 2 μ ≤
      ENNReal.ofReal (2 / ((finrank ℝ E : ℝ) - 2)) * eLpNorm (fderiv ℝ u) 2 μ := by
  obtain ⟨hint, hle⟩ := integral_sq_div_norm_sq_le (μ := μ) hn hu huc
  have hc : 0 ≤ 2 / ((finrank ℝ E : ℝ) - 2) :=
    div_nonneg zero_le_two (sub_nonneg.2 (Nat.ofNat_le_cast.2 ((Nat.le_succ 2).trans hn)))
  exact L2Convergence.eLpNorm_two_le_of_integral_norm_sq_le
    (memLp_div_norm_of_integrable hu.continuous.aestronglyMeasurable hint)
    ((hu.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (huc.fderiv ℝ)) hc
    (by simpa [div_pow] using hle)

/-! ### Sobolev functions -/

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Passage to the limit in Hardy's inequality**: if `ψ n → u` and `Dψ n → Du` in `L²(ν)` and
`∫ ψ n² / ‖x‖² ≤ a ∫ ‖Dψ n‖² + b ∫ ψ n²` for all `n`, then the same holds for `u` and `Du`. -/
theorem integrable_sq_div_norm_sq_of_tendsto {ν : Measure E} {ψ : ℕ → E → ℝ}
    {Dψ : ℕ → E → E →L[ℝ] ℝ} {u : E → ℝ} {Du : E → E →L[ℝ] ℝ} {a b : ℝ}
    (hψ : ∀ n, MemLp (ψ n) 2 ν) (hDψ : ∀ n, MemLp (Dψ n) 2 ν) (hu : MemLp u 2 ν)
    (hDu : MemLp Du 2 ν) (h : Tendsto (fun n ↦ eLpNorm (ψ n - u) 2 ν) atTop (𝓝 0))
    (hD : Tendsto (fun n ↦ eLpNorm (Dψ n - Du) 2 ν) atTop (𝓝 0))
    (hle : ∀ n, Integrable (fun x ↦ ψ n x ^ 2 / ‖x‖ ^ 2) ν ∧ ∫ x, ψ n x ^ 2 / ‖x‖ ^ 2 ∂ν ≤
      a * ∫ x, ‖Dψ n x‖ ^ 2 ∂ν + b * ∫ x, ψ n x ^ 2 ∂ν) :
    Integrable (fun x ↦ u x ^ 2 / ‖x‖ ^ 2) ν ∧ ∫ x, u x ^ 2 / ‖x‖ ^ 2 ∂ν ≤
      a * ∫ x, ‖Du x‖ ^ 2 ∂ν + b * ∫ x, u x ^ 2 ∂ν := by
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero h).exists_seq_tendsto_ae
  exact integrable_and_integral_le_of_tendsto (fun n ↦ (hle (ns n)).1)
    (fun n ↦ .of_forall fun x ↦ by positivity) (hae.mono fun x hx ↦ (hx.pow 2).div_const _)
    ((((L2Convergence.tendsto_integral_norm_sq hDψ hDu hD).const_mul a).add
      ((L2Convergence.tendsto_integral_sq hψ hu h).const_mul b)).comp hns.tendsto_atTop)
    fun n ↦ (hle (ns n)).2

/-- **Hardy's inequality on `H¹(E)`** (Evans §5.8.4, Theorem 7): for `u ∈ W^{1,2}(E)`,
`n = dim E ≥ 3`, `u / ‖x‖ ∈ L²(E)` and `∫ u² / ‖x‖² ≤ (2 / (n - 2))² ∫ ‖Du‖²` (the sharp
constant). -/
theorem MemWkp.integral_sq_div_norm_sq_le (hn : 3 ≤ finrank ℝ E) {u : E → ℝ}
    (hu : MemWkp μ ⊤ 2 1 u) :
    MemLp (fun x ↦ u x / ‖x‖) 2 μ ∧ ∫ x, u x ^ 2 / ‖x‖ ^ 2 ∂μ ≤
      (2 / ((finrank ℝ E : ℝ) - 2)) ^ 2 * ∫ x, ‖weakFDeriv μ ⊤ u x‖ ^ 2 ∂μ := by
  obtain ⟨ψ, hψc, hψs, hψ, hD⟩ := hu.exists_contDiff_tendsto one_le_two ENNReal.ofNat_ne_top
  have huL : MemLp u 2 μ := by simpa using hu.memLp
  obtain ⟨hi, hle⟩ := integrable_sq_div_norm_sq_of_tendsto (b := 0)
    (fun n ↦ (hψc n).continuous.memLp_of_hasCompactSupport (hψs n))
    (fun n ↦ ((hψc n).continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport ((hψs n).fderiv ℝ))
    huL (by simpa using hu.memLp_weakFDeriv le_rfl) hψ hD
    fun n ↦ by simpa using PDEResLib.integral_sq_div_norm_sq_le (μ := μ) hn (hψc n) (hψs n)
  exact ⟨memLp_div_norm_of_integrable huL.aestronglyMeasurable hi, by simpa using hle⟩

/-- **Hardy's inequality on `H¹(E)`** (Evans §5.8.4, Theorem 7), `L²` form: for
`u ∈ W^{1,2}(E)`, `n = dim E ≥ 3`, `u / ‖x‖ ∈ L²(E)` and
`‖u / ‖x‖‖_{L²} ≤ 2 / (n - 2) ‖Du‖_{L²}`, `Du = weakFDeriv μ ⊤ u`. -/
theorem MemWkp.eLpNorm_div_norm_le (hn : 3 ≤ finrank ℝ E) {u : E → ℝ} (hu : MemWkp μ ⊤ 2 1 u) :
    MemLp (fun x ↦ u x / ‖x‖) 2 μ ∧ eLpNorm (fun x ↦ u x / ‖x‖) 2 μ ≤
      ENNReal.ofReal (2 / ((finrank ℝ E : ℝ) - 2)) * eLpNorm (weakFDeriv μ ⊤ u) 2 μ := by
  obtain ⟨h, hle⟩ := hu.integral_sq_div_norm_sq_le hn
  have hc : 0 ≤ 2 / ((finrank ℝ E : ℝ) - 2) :=
    div_nonneg zero_le_two (sub_nonneg.2 (Nat.ofNat_le_cast.2 ((Nat.le_succ 2).trans hn)))
  exact ⟨h, L2Convergence.eLpNorm_two_le_of_integral_norm_sq_le h
    (by simpa using hu.memLp_weakFDeriv le_rfl) hc (by simpa [div_pow] using hle)⟩

end PDEResLib
