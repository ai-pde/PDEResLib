import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import PDEResLib.Toolkit.Calculus.Differentiation.NormDerivative
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Plane
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDerivatives.LaplacianHessian

/-!
# Gradient interpolation in `Lᵖ`

Let `E` be a finite-dimensional real inner-product space of dimension `n` with an additive Haar
measure `μ`. For `φ ∈ C²_c(E)` and `r ≥ 2` (Evans, Chapter 5, Problem 10):

* `∫ |Dφ|^r ≤ (n + r - 2) ∫ |φ| |Dφ|^{r-2} |D²φ|`;
* (a) `‖Dφ‖_{Lʳ} ≤ (n + r - 2)^{1/2} ‖φ‖_{Lʳ}^{1/2} ‖D²φ‖_{Lʳ}^{1/2}`;
* (b) `‖Dφ‖_{L^{2p}} ≤ (n + 2p - 2)^{1/2} ‖φ‖_{L^∞}^{1/2} ‖D²φ‖_{Lᵖ}^{1/2}` for `1 ≤ p`,

with `Dφ`, `D²φ` measured pointwise in the operator norm (at most the Frobenius norm). By density,
(a) holds on `W₀^{2,p}(Ω)` for every open `Ω` and `2 ≤ p < ∞`.

## Main results

* `PDEResLib.integral_prod_rpow_le`: the generalized Hölder inequality
  `∫ ∏ᵢ fᵢ^{aᵢ} ≤ ∏ᵢ (∫ fᵢ)^{aᵢ}` for real functions (from Mathlib's
  `ENNReal.lintegral_prod_norm_pow_le`); `PDEResLib.integrable_and_integral_mul_rpow_mul_le`: the
  case `∫ u v^{r-2} w`, with exponents `(r, r/(r-2), r)`.
* `PDEResLib.integral_norm_fderiv_rpow_le`: the integration-by-parts inequality.
* `PDEResLib.rpow_one_div_le_of_le_mul_rpow`: `X ≤ C X^{(r-2)/r} ⇒ X^{1/r} ≤ C^{1/2}`.
* `PDEResLib.rpow_integral_norm_fderiv_rpow_le`, `PDEResLib.eLpNorm_fderiv_le`: (a).
* `PDEResLib.rpow_integral_norm_fderiv_rpow_le_eLpNorm_top`: (b).
* `PDEResLib.MemWkpZero.eLpNorm_weakFDeriv_le`: (a) on `W₀^{2,p}(Ω)`.

## Implementation notes

* The field `V = |∇φ|^{r-2} ∇φ` is differentiable for every `r ≥ 2`
  (`PDEResLib.hasFDerivAt_norm_rpow_smul`), although not `C¹` for `2 < r < 4`. Integration by parts
  along an orthonormal basis needs only this and the integrability of `φ DV`, and gives
  `∫ |Dφ|^r = -∫ φ div V` with `|div V| ≤ (n + r - 2) |Dφ|^{r-2} |D²φ|`.
* Hölder's inequality with exponents `(r, r/(r-2), r)`, resp. `(p/(p-1), p)`, and the algebraic
  step `X ≤ C X^{(r-2)/r} ⇒ X^{1/r} ≤ C^{1/2}` finish (a) and (b).
* On `W₀^{2,p}(Ω)`, (a) for the approximating test functions passes to the limit; the right-hand
  side is monotone in the norms, so only one-sided triangle inequalities are needed.
-/

open MeasureTheory Set Filter Topology Module TopologicalSpace Distributions
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### Hölder's inequality for products of powers -/

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- **Generalized Hölder inequality** for nonnegative real integrable functions:
`∫ ∏ᵢ fᵢ^{pᵢ} ≤ ∏ᵢ (∫ fᵢ)^{pᵢ}` for exponents `pᵢ ≥ 0` with `∑ pᵢ = 1`. -/
theorem integral_prod_rpow_le {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    (hf0 : ∀ i ∈ s, ∀ x, 0 ≤ f i x) (hfi : ∀ i ∈ s, Integrable (f i) μ) {a : ι → ℝ}
    (ha : ∑ i ∈ s, a i = 1) (ha0 : ∀ i ∈ s, 0 ≤ a i) :
    ∫ x, ∏ i ∈ s, f i x ^ a i ∂μ ≤ ∏ i ∈ s, (∫ x, f i x ∂μ) ^ a i := by
  have hnn : ∀ x, 0 ≤ ∏ i ∈ s, f i x ^ a i := fun x ↦
    Finset.prod_nonneg fun i hi ↦ Real.rpow_nonneg (hf0 i hi x) _
  have hm : AEMeasurable (fun x ↦ ∏ i ∈ s, f i x ^ a i) μ :=
    Finset.aemeasurable_fun_prod _ fun i hi ↦ (hfi i hi).1.aemeasurable.pow_const _
  have hofReal : ∀ x, ENNReal.ofReal (∏ i ∈ s, f i x ^ a i) =
      ∏ i ∈ s, ENNReal.ofReal (f i x) ^ a i := fun x ↦ by
    rw [ENNReal.ofReal_prod_of_nonneg fun i hi ↦ Real.rpow_nonneg (hf0 i hi x) _]
    exact Finset.prod_congr rfl fun i hi ↦ (ENNReal.ofReal_rpow_of_nonneg (hf0 i hi x)
      (ha0 i hi)).symm
  have hL := ENNReal.lintegral_prod_norm_pow_le (μ := μ) s
    (f := fun i x ↦ ENNReal.ofReal (f i x))
    (fun i hi ↦ ENNReal.measurable_ofReal.comp_aemeasurable (hfi i hi).1.aemeasurable) ha ha0
  have hI : ∀ i ∈ s, ∫⁻ x, ENNReal.ofReal (f i x) ∂μ = ENNReal.ofReal (∫ x, f i x ∂μ) :=
    fun i hi ↦ (ofReal_integral_eq_lintegral_ofReal (hfi i hi)
      (Eventually.of_forall (hf0 i hi))).symm
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hm.aestronglyMeasurable]
  simp_rw [hofReal]
  refine (ENNReal.toReal_mono ?_ hL).trans (le_of_eq ?_)
  · exact ENNReal.prod_ne_top fun i hi ↦ by
      rw [hI i hi]; exact ENNReal.rpow_ne_top_of_nonneg (ha0 i hi) ENNReal.ofReal_ne_top
  · rw [ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hI i hi, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg (hf0 i hi))]

/-- The integrand of the generalized Hölder inequality is integrable: `∏ᵢ fᵢ^{pᵢ}` is at most
`∑ᵢ pᵢ fᵢ` for exponents `pᵢ ≥ 0` with `∑ pᵢ = 1`. -/
theorem integrable_prod_rpow {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    {f : ι → α → ℝ} (hf0 : ∀ i ∈ s, ∀ x, 0 ≤ f i x) (hfi : ∀ i ∈ s, Integrable (f i) μ) {a : ι → ℝ}
    (ha : ∑ i ∈ s, a i = 1) (ha0 : ∀ i ∈ s, 0 ≤ a i) :
    Integrable (fun x ↦ ∏ i ∈ s, f i x ^ a i) μ :=
  (integrable_finsetSum s fun i hi ↦ (hfi i hi).const_mul (a i)).mono'
    (Finset.aemeasurable_fun_prod _ fun i hi ↦
      (hfi i hi).1.aemeasurable.pow_const _).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i hi ↦ Real.rpow_nonneg (hf0 i hi x) _)]
      exact Real.geom_mean_le_arith_mean_weighted s _ _ ha0 ha fun i hi ↦ hf0 i hi x)

/-- **Hölder's inequality with exponents `(r, r/(r-2), r)`**, `r ≥ 2`: for `u, v, w ≥ 0` in `Lʳ`,
the product `u v^{r-2} w` is integrable and `∫ u v^{r-2} w ≤ ‖u‖_{Lʳ} ‖v‖_{Lʳ}^{r-2} ‖w‖_{Lʳ}`. -/
theorem integrable_and_integral_mul_rpow_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r : ℝ} (hr : 2 ≤ r) {u v w : α → ℝ} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hw0 : 0 ≤ w)
    (hu : Integrable (fun x ↦ u x ^ r) μ) (hv : Integrable (fun x ↦ v x ^ r) μ)
    (hw : Integrable (fun x ↦ w x ^ r) μ) :
    Integrable (fun x ↦ u x * (v x ^ (r - 2) * w x)) μ ∧
      ∫ x, u x * (v x ^ (r - 2) * w x) ∂μ ≤ (∫ x, u x ^ r ∂μ) ^ (1 / r) *
        (∫ x, v x ^ r ∂μ) ^ ((r - 2) / r) * (∫ x, w x ^ r ∂μ) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  have h0 : ∀ i ∈ Finset.univ, ∀ x,
      0 ≤ ![fun x ↦ u x ^ r, fun x ↦ v x ^ r, fun x ↦ w x ^ r] i x := by
    simpa [Fin.forall_fin_succ] using ⟨fun x ↦ Real.rpow_nonneg (hu0 x) r,
      fun x ↦ Real.rpow_nonneg (hv0 x) r, fun x ↦ Real.rpow_nonneg (hw0 x) r⟩
  have hi : ∀ i ∈ Finset.univ,
      Integrable (![fun x ↦ u x ^ r, fun x ↦ v x ^ r, fun x ↦ w x ^ r] i) μ := by
    simpa [Fin.forall_fin_succ] using ⟨hu, hv, hw⟩
  have ha : ∑ i, ![1 / r, (r - 2) / r, 1 / r] i = 1 := by
    simp [Fin.sum_univ_three]; field_simp; ring
  have ha0 : ∀ i ∈ Finset.univ, 0 ≤ ![1 / r, (r - 2) / r, 1 / r] i := by
    simp [Fin.forall_fin_succ, hr0.le, div_nonneg (sub_nonneg.2 hr) hr0.le]
  have e (x : α) : (u x ^ r) ^ (1 / r) * (v x ^ r) ^ ((r - 2) / r) * (w x ^ r) ^ (1 / r) =
      u x * (v x ^ (r - 2) * w x) := by
    simp only [← Real.rpow_mul (hu0 x), ← Real.rpow_mul (hv0 x), ← Real.rpow_mul (hw0 x),
      mul_one_div_cancel hr0.ne', mul_div_cancel₀ (r - 2) hr0.ne', Real.rpow_one, mul_assoc]
  simpa only [Fin.prod_univ_three, Matrix.cons_val, e] using
    And.intro (integrable_prod_rpow _ h0 hi ha ha0) (integral_prod_rpow_le _ h0 hi ha ha0)

/-- The power `‖f‖^r`, `r > 0`, of a continuous function with compact support is integrable. -/
theorem integrable_norm_rpow_of_hasCompactSupport {X G : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup G] {f : X → G} (hf : Continuous f)
    (hc : HasCompactSupport f) {r : ℝ} (hr : 0 < r) : Integrable (fun x ↦ ‖f x‖ ^ r) μ :=
  (hf.norm.rpow_const fun _ ↦ .inr hr.le).integrable_of_hasCompactSupport
    (hc.comp_left (g := fun y ↦ ‖y‖ ^ r) (by simp [hr.ne']))

/-! ### The integration-by-parts inequality for `C²_c` functions -/

/-- **The integration-by-parts inequality** (Evans, Chapter 5, Problem 10): for `φ ∈ C²_c(E)`,
`n = dim E` and `r ≥ 2`, `∫ |Dφ|^r ≤ (n + r - 2) ∫ |φ| |Dφ|^{r-2} |D²φ|`, with `Dφ`, `D²φ`
measured pointwise in the operator norm. -/
theorem integral_norm_fderiv_rpow_le {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) {r : ℝ} (hr : 2 ≤ r) :
    ∫ x, ‖fderiv ℝ φ x‖ ^ r ∂μ ≤ ((finrank ℝ E : ℝ) + r - 2) *
      ∫ x, |φ x| * (‖fderiv ℝ φ x‖ ^ (r - 2) * ‖iteratedFDeriv ℝ 2 φ x‖) ∂μ := by
  have hr2 : 0 ≤ r - 2 := by linarith
  set b := stdOrthonormalBasis ℝ E
  set J := (InnerProductSpace.toDual ℝ E).symm
  set G : E → E := fun x ↦ J (fderiv ℝ φ x)
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hG : ContDiff ℝ 1 G := J.contDiff.comp hφ1
  have hGn (x : E) : ‖fderiv ℝ φ x‖ = ‖G x‖ := (J.norm_map _).symm
  have hD2 (x : E) : ‖iteratedFDeriv ℝ 2 φ x‖ = ‖fderiv ℝ G x‖ := by
    rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_one (f := G)]
    exact (J.norm_iteratedFDeriv_comp_left (fderiv ℝ φ) x 1).symm
  simp_rw [hGn, hD2]
  -- the field `V = |∇φ|^{r-2} ∇φ` and its differential
  set V : E → E := fun x ↦ ‖G x‖ ^ (r - 2) • G x
  have hV (x : E) : HasFDerivAt V (fderiv ℝ (fun y : E ↦ ‖y‖ ^ (r - 2) • y) (G x) ∘L fderiv ℝ G x)
      x := (hasFDerivAt_norm_rpow_smul hr (G x)).differentiableAt.hasFDerivAt.comp x
    (hG.differentiable one_ne_zero x).hasFDerivAt
  have hVc : Continuous V := continuous_iff_continuousAt.2 fun x ↦ (hV x).continuousAt
  have hcont : Continuous fun x ↦ |φ x| * (‖G x‖ ^ (r - 2) * ‖fderiv ℝ G x‖) :=
    hφ.continuous.abs.mul ((hG.continuous.norm.rpow_const fun _ ↦ .inr hr2).mul
      (hG.continuous_fderiv one_ne_zero).norm)
  have hint := hcont.integrable_of_hasCompactSupport (μ := μ) hφc.abs.mul_right
  have hT (x : E) : |∑ i, ⟪b i, fderiv ℝ V x (b i)⟫| ≤
      (finrank ℝ E + r - 2) * (‖G x‖ ^ (r - 2) * ‖fderiv ℝ G x‖) := by
    simpa [(hV x).fderiv] using abs_sum_inner_fderiv_norm_rpow_smul_le b hr (G x) (fderiv ℝ G x)
  -- integration by parts
  have hi (i) : Integrable (fun x ↦ ⟪b i, fderiv ℝ V x (b i)⟫ * φ x) μ := by
    refine (hint.const_mul (r - 1)).mono' ((Measurable.const_inner (c := b i)
      (measurable_fderiv_apply_const ℝ V (b i))).aestronglyMeasurable.mul
        hφ.continuous.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    have h : ‖fderiv ℝ V x‖ ≤ (r - 1) * (‖G x‖ ^ (r - 2) * ‖fderiv ℝ G x‖) := by
      rw [(hV x).fderiv, ← mul_assoc]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_norm_rpow_smul_le hr (G x)) (norm_nonneg _))
    rw [norm_mul, Real.norm_eq_abs (φ x), mul_comm, mul_left_comm]
    gcongr
    exact (norm_inner_le_norm _ _).trans
      (by simpa using ((fderiv ℝ V x).le_opNorm (b i)).trans (by simpa using h))
  have hi' (i) : Integrable (fun x ↦ ⟪b i, V x⟫ * fderiv ℝ φ x (b i)) μ :=
    ((continuous_const.inner hVc).mul (hφ1.continuous.clm_apply
      continuous_const)).integrable_of_hasCompactSupport (hφc.fderiv_apply ℝ (b i)).mul_left
  have hIBP (i) : ∫ x, ⟪b i, V x⟫ * fderiv ℝ φ x (b i) ∂μ =
      -∫ x, ⟪b i, fderiv ℝ V x (b i)⟫ * φ x ∂μ := by
    have hf (x : E) : HasFDerivAt (fun x ↦ ⟪b i, V x⟫) (innerSL ℝ (b i) ∘L fderiv ℝ V x) x :=
      (innerSL ℝ (b i)).hasFDerivAt.comp x (hV x).differentiableAt.hasFDerivAt
    simpa [(hf _).fderiv] using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun x ↦ ⟪b i, V x⟫) (by simpa [(hf _).fderiv] using hi i) (hi' i)
      (((continuous_const.inner hVc).mul hφ.continuous).integrable_of_hasCompactSupport
        hφc.mul_left) (fun x _ ↦ (hf x).differentiableAt)
      fun x _ ↦ hφ.differentiable two_ne_zero x
  calc ∫ x, ‖G x‖ ^ r ∂μ = ∫ x, ∑ i, ⟪b i, V x⟫ * fderiv ℝ φ x (b i) ∂μ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        have h1 (i) : fderiv ℝ φ x (b i) = ⟪G x, b i⟫ := InnerProductSpace.toDual_symm_apply.symm
        calc ‖G x‖ ^ r = ‖G x‖ ^ (r - 2) * ‖G x‖ ^ 2 := by
              rw [← Real.rpow_add_natCast' (norm_nonneg _) (by push_cast; linarith)]; norm_num
          _ = _ := by
              rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [h1, inner_smul_right]; ring
    _ = ∫ x, -((∑ i, ⟪b i, fderiv ℝ V x (b i)⟫) * φ x) ∂μ := by
        simp_rw [integral_finsetSum _ fun i _ ↦ hi' i, hIBP, Finset.sum_mul, integral_neg,
          integral_finsetSum _ fun i _ ↦ hi i, Finset.sum_neg_distrib]
    _ ≤ ∫ x, (finrank ℝ E + r - 2) * (|φ x| * (‖G x‖ ^ (r - 2) * ‖fderiv ℝ G x‖)) ∂μ := by
        refine integral_mono ((integrable_finsetSum Finset.univ fun i _ ↦ hi i).neg.congr
          (.of_forall fun x ↦ by simp [Finset.sum_mul])) (hint.const_mul _) fun x ↦ ?_
        refine (neg_le_abs _).trans ?_
        rw [abs_mul, mul_comm, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hT x) (abs_nonneg _)
    _ = _ := integral_const_mul _ _

/-! ### The interpolation inequalities for `C²_c` functions -/

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The algebraic step: `X ≤ C X^{(r-2)/r}` implies `X^{1/r} ≤ C^{1/2}` (`X, C ≥ 0`, `r ≥ 2`). -/
theorem rpow_one_div_le_of_le_mul_rpow {X C r : ℝ} (hr : 2 ≤ r) (hX : 0 ≤ X)
    (hC : 0 ≤ C) (h : X ≤ C * X ^ ((r - 2) / r)) : X ^ (1 / r) ≤ C ^ (1 / 2 : ℝ) := by
  have hr0 : 0 < r := by linarith
  rcases hX.eq_or_lt with rfl | hX
  · rw [Real.zero_rpow (by positivity)]; positivity
  have hsplit : X = X ^ ((r - 2) / r) * X ^ (2 / r) := by
    rw [← Real.rpow_add hX, show (r - 2) / r + 2 / r = 1 by field_simp; ring, Real.rpow_one]
  have h2 : X ^ (2 / r) ≤ C := by
    have hpos : 0 < X ^ ((r - 2) / r) := Real.rpow_pos_of_pos hX _
    have h' : X ^ ((r - 2) / r) * X ^ (2 / r) ≤ X ^ ((r - 2) / r) * C := by
      rw [← hsplit, mul_comm]; exact h
    exact le_of_mul_le_mul_left h' hpos
  calc X ^ (1 / r) = (X ^ (2 / r)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul hX.le]; congr 1; field_simp
    _ ≤ C ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)

/-- **Gradient interpolation in `Lʳ`** (Evans, Chapter 5, Problem 10(a)): for `φ ∈ C²_c(E)`,
`n = dim E` and `r ≥ 2`,
`‖Dφ‖_{Lʳ} ≤ (n + r - 2)^{1/2} ‖φ‖_{Lʳ}^{1/2} ‖D²φ‖_{Lʳ}^{1/2}`, with `‖f‖_{Lʳ} = (∫ |f|^r)^{1/r}`
and `Dφ`, `D²φ` measured pointwise in the operator norm. -/
theorem rpow_integral_norm_fderiv_rpow_le {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) {r : ℝ} (hr : 2 ≤ r) :
    (∫ x, ‖fderiv ℝ φ x‖ ^ r ∂μ) ^ (1 / r) ≤ ((finrank ℝ E : ℝ) + r - 2) ^ (1 / 2 : ℝ) *
      (((∫ x, |φ x| ^ r ∂μ) ^ (1 / r)) ^ (1 / 2 : ℝ) *
        ((∫ x, ‖iteratedFDeriv ℝ 2 φ x‖ ^ r ∂μ) ^ (1 / r)) ^ (1 / 2 : ℝ)) := by
  have hr0 : 0 < r := by linarith
  have hK : 0 ≤ (finrank ℝ E : ℝ) + r - 2 := by
    linarith [(Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ _)]
  have h := (integral_norm_fderiv_rpow_le (μ := μ) hφ hφc hr).trans
    (mul_le_mul_of_nonneg_left (integrable_and_integral_mul_rpow_mul_le hr
      (fun _ ↦ abs_nonneg _) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      (integrable_norm_rpow_of_hasCompactSupport hφ.continuous hφc hr0)
      (integrable_norm_rpow_of_hasCompactSupport (hφ.continuous_fderiv two_ne_zero)
        (hφc.fderiv ℝ) hr0)
      (integrable_norm_rpow_of_hasCompactSupport (hφ.continuous_iteratedFDeriv le_rfl)
        (hφc.iteratedFDeriv 2) hr0)).2 hK)
  rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow hK (by positivity)]
  exact rpow_one_div_le_of_le_mul_rpow hr (integral_nonneg fun x ↦ by positivity)
    (by positivity) (h.trans_eq (by ring))

/-- **Gradient interpolation with the sup norm** (Evans, Chapter 5, Problem 10(b)): for
`φ ∈ C²_c(E)`, `n = dim E` and `1 ≤ p`,
`‖Dφ‖_{L^{2p}} ≤ (n + 2p - 2)^{1/2} ‖φ‖_{L^∞}^{1/2} ‖D²φ‖_{Lᵖ}^{1/2}`, with `Dφ`, `D²φ` measured
pointwise in the operator norm. -/
theorem rpow_integral_norm_fderiv_rpow_le_eLpNorm_top {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) {p : ℝ} (hp : 1 ≤ p) :
    (∫ x, ‖fderiv ℝ φ x‖ ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤
      ((finrank ℝ E : ℝ) + 2 * p - 2) ^ (1 / 2 : ℝ) * (((eLpNorm φ ⊤ μ).toReal) ^ (1 / 2 : ℝ) *
        ((∫ x, ‖iteratedFDeriv ℝ 2 φ x‖ ^ p ∂μ) ^ (1 / p)) ^ (1 / 2 : ℝ)) := by
  have hp0 : 0 < p := by linarith
  have hr : 2 ≤ 2 * p := by linarith
  have hr0 : 0 < 2 * p := by linarith
  have hK : 0 ≤ (finrank ℝ E : ℝ) + 2 * p - 2 := by
    linarith [(Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ _)]
  have hD := hφ.continuous_fderiv two_ne_zero
  have hD2 := hφ.continuous_iteratedFDeriv (m := 2) le_rfl
  have hY : Continuous fun x ↦ ‖fderiv ℝ φ x‖ ^ (2 * p - 2) * ‖iteratedFDeriv ℝ 2 φ x‖ :=
    (hD.norm.rpow_const fun x ↦ .inr (by linarith)).mul hD2.norm
  have hYs : HasCompactSupport fun x ↦ ‖fderiv ℝ φ x‖ ^ (2 * p - 2) * ‖iteratedFDeriv ℝ 2 φ x‖ :=
    (hφc.iteratedFDeriv 2).norm.mul_left
  have h1 : ∫ x, |φ x| * (‖fderiv ℝ φ x‖ ^ (2 * p - 2) * ‖iteratedFDeriv ℝ 2 φ x‖) ∂μ ≤
      (eLpNorm φ ⊤ μ).toReal *
        ∫ x, ‖fderiv ℝ φ x‖ ^ (2 * p - 2) * ‖iteratedFDeriv ℝ 2 φ x‖ ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae ((hφ.continuous.abs.mul hY).integrable_of_hasCompactSupport
      hYs.mul_left) ((continuous_const.mul hY).integrable_of_hasCompactSupport hYs.mul_left) ?_
    have hmem : MemLp φ ⊤ μ := hφ.continuous.memLp_of_hasCompactSupport hφc
    filter_upwards [ae_le_eLpNormEssSup (f := φ) (μ := μ)] with x hx
    rw [← eLpNorm_exponent_top hmem.aestronglyMeasurable] at hx
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa using ENNReal.toReal_mono hmem.eLpNorm_ne_top hx
  have h2 := integral_prod_rpow_le (μ := μ) Finset.univ
    (f := ![fun x ↦ ‖fderiv ℝ φ x‖ ^ (2 * p), fun x ↦ ‖iteratedFDeriv ℝ 2 φ x‖ ^ p])
    (a := ![(p - 1) / p, 1 / p])
    (by simpa [Fin.forall_fin_succ] using ⟨fun x ↦ by positivity, fun x ↦ by positivity⟩)
    (by simpa [Fin.forall_fin_succ] using
      ⟨integrable_norm_rpow_of_hasCompactSupport hD (hφc.fderiv ℝ) hr0,
      integrable_norm_rpow_of_hasCompactSupport hD2 (hφc.iteratedFDeriv 2) hp0⟩)
    (by simp [Fin.sum_univ_two]; field_simp; ring)
    (by simp [Fin.forall_fin_succ, hp0.le, div_nonneg (sub_nonneg.2 hp) hp0.le])
  have e1 : 2 * p * ((p - 1) / p) = 2 * p - 2 := by field_simp
  have e2 : (2 * p - 2) / (2 * p) = (p - 1) / p := by field_simp
  simp only [Fin.prod_univ_two, Matrix.cons_val, ← Real.rpow_mul (norm_nonneg _), e1,
    mul_one_div_cancel hp0.ne', Real.rpow_one] at h2
  rw [← Real.mul_rpow ENNReal.toReal_nonneg (by positivity), ← Real.mul_rpow hK (by positivity)]
  refine rpow_one_div_le_of_le_mul_rpow hr (integral_nonneg fun x ↦ by positivity)
    (by positivity) ?_
  rw [e2]
  exact ((integral_norm_fderiv_rpow_le (μ := μ) hφ hφc hr).trans (mul_le_mul_of_nonneg_left
    (h1.trans (mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg)) hK)).trans_eq (by ring)

/-- **Gradient interpolation in `Lᵖ`, `eLpNorm` form**: for `φ ∈ C²_c(E)` and `2 ≤ p < ∞`,
`‖Dφ‖_{Lᵖ} ≤ (n + p - 2)^{1/2} ‖φ‖_{Lᵖ}^{1/2} ‖D²φ‖_{Lᵖ}^{1/2}`. -/
theorem eLpNorm_fderiv_le {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (fderiv ℝ φ) p μ ≤ ENNReal.ofReal (√((finrank ℝ E : ℝ) + p.toReal - 2)) *
      eLpNorm φ p μ ^ (1 / 2 : ℝ) * eLpNorm (iteratedFDeriv ℝ 2 φ) p μ ^ (1 / 2 : ℝ) := by
  have hp0 : p ≠ 0 := by rintro rfl; norm_num at hp2
  have hr : 2 ≤ p.toReal := by
    have := ENNReal.toReal_mono hpt hp2; simpa using this
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have m0 : MemLp φ p μ := hφ1.continuous.memLp_of_hasCompactSupport hφc
  have m1 : MemLp (fderiv ℝ φ) p μ :=
    (hφ1.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hφc.fderiv ℝ)
  have m2 : MemLp (iteratedFDeriv ℝ 2 φ) p μ :=
    (hφ.continuous_iteratedFDeriv (by norm_num)).memLp_of_hasCompactSupport
      (hφc.iteratedFDeriv 2)
  have hK : 0 ≤ (finrank ℝ E : ℝ) + p.toReal - 2 := by
    have : (0 : ℝ) ≤ finrank ℝ E := by positivity
    linarith
  rw [m0.eLpNorm_eq_integral_rpow_norm hp0 hpt, m1.eLpNorm_eq_integral_rpow_norm hp0 hpt,
    m2.eLpNorm_eq_integral_rpow_norm hp0 hpt,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := rpow_integral_norm_fderiv_rpow_le (μ := μ) hφ hφc hr
  simp only [Real.norm_eq_abs, one_div] at h ⊢
  rw [Real.sqrt_eq_rpow, mul_assoc]
  simpa only [one_div] using h

/-! ### Gradient interpolation on `W₀^{2,p}(Ω)` -/

variable {Ω : Opens E}

/-- **Gradient interpolation on `W₀^{2,p}(Ω)`**, any open `Ω`, `2 ≤ p < ∞`:
`‖Du‖_{Lᵖ(Ω)} ≤ (n + p - 2)^{1/2} ‖u‖_{Lᵖ(Ω)}^{1/2} ‖D²u‖_{Lᵖ(Ω)}^{1/2}`, with `Du`, `D²u`
measured pointwise in the operator norm. -/
theorem MemWkpZero.eLpNorm_weakFDeriv_le {p : ℝ≥0∞} {u : E → ℝ} (hu : MemWkpZero μ Ω p 2 u)
    (hp2 : 2 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (weakFDeriv μ Ω u) p (μ.restrict Ω) ≤
      ENNReal.ofReal (√((finrank ℝ E : ℝ) + p.toReal - 2)) *
        eLpNorm u p (μ.restrict Ω) ^ (1 / 2 : ℝ) *
          eLpNorm (weakIteratedFDeriv μ Ω 2 u) p (μ.restrict Ω) ^ (1 / 2 : ℝ) := by
  have : Fact (1 ≤ p) := ⟨one_le_two.trans hp2⟩
  obtain ⟨hW, φ, hφ⟩ := hu
  have h0 := hφ 0 zero_le_two
  have h1 := hφ 1 one_le_two
  simp only [eLpNorm_iteratedFDeriv_zero_sub, eLpNorm_iteratedFDeriv_one_sub] at h0 h1
  have hW2 := hW.memLp_weakIteratedFDeriv le_rfl
  have l0 := (tendsto_eLpNorm_of_tendsto_eLpNorm_sub hW.memLp h0).ennrpow_const (1 / 2 : ℝ)
  have l2 := (tendsto_eLpNorm_of_tendsto_eLpNorm_sub (F := fun n ↦ iteratedFDeriv ℝ 2 (φ n))
    hW2 (hφ 2 le_rfl)).ennrpow_const (1 / 2 : ℝ)
  have hle (n : ℕ) : eLpNorm (fderiv ℝ (φ n)) p (μ.restrict Ω) ≤
      ENNReal.ofReal (√((finrank ℝ E : ℝ) + p.toReal - 2)) *
        eLpNorm (φ n) p (μ.restrict Ω) ^ (1 / 2 : ℝ) *
          eLpNorm (iteratedFDeriv ℝ 2 (φ n)) p (μ.restrict Ω) ^ (1 / 2 : ℝ) := by
    have hc' : ContDiff ℝ ((2 : ℕ∞) : WithTop ℕ∞) (φ n) :=
      (φ n).contDiff.of_le (WithTop.coe_le_coe.2 le_top)
    have hc : ContDiff ℝ 2 (φ n) := hc'
    have hs := (φ n).tsupport_subset
    have e2 : eLpNorm (iteratedFDeriv ℝ 2 (φ n)) p (μ.restrict Ω) =
        eLpNorm (iteratedFDeriv ℝ 2 (φ n)) p μ :=
      eLpNorm_restrict_eq_of_support_subset (by fun_prop) (ε := E [×2]→L[ℝ] ℝ)
        ((subset_tsupport _).trans ((tsupport_iteratedFDeriv_subset 2).trans hs))
    rw [eLpNorm_fderiv_restrict_eq_of_tsupport_subset hs, e2,
      eLpNorm_restrict_eq_of_support_subset (by fun_prop) ((subset_tsupport _).trans hs)]
    exact eLpNorm_fderiv_le hc (φ n).hasCompactSupport hp2 hpt
  have hr {x : ℝ≥0∞} (hx : x ≠ ⊤) : x ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hx
  exact le_of_tendsto_of_tendsto' (tendsto_eLpNorm_of_tendsto_eLpNorm_sub
    (hW.memLp_weakFDeriv one_le_two) h1) (ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul l0
      (.inr ENNReal.ofReal_ne_top)) (.inr (hr hW2.eLpNorm_ne_top)) l2
      (.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hr hW.memLp.eLpNorm_ne_top)))) hle

end PDEResLib
