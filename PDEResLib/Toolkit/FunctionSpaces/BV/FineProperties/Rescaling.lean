import PDEResLib.Toolkit.FunctionSpaces.BV.Calculus.Slicing
import PDEResLib.Toolkit.FunctionSpaces.BV.FineProperties.ReducedBoundary

/-!
# Rescaling a set of finite perimeter around a point of its reduced boundary

For `r > 0` let `A_r = {z | x + r z ∈ A}`. If `x` is in the reduced boundary of `A`, with inner
normal `ν`, then the perimeters of the sets `A_r` in the ball `B_2` are bounded as `r → 0`, and the
derivatives of `1_{A_r}` in the directions `w` with `⟪w, ν⟫ ≥ 0` are almost nonnegative. These are
the estimates needed for De Giorgi's blow-up theorem.

## Main results

* `PDEResLib.MemBV.setIntegral_inner_fieldDiv_rescale`: the gradient of `z ↦ u(x + r z)`.
* `PDEResLib.HasInnerNormal.eventually_setIntegral_norm_sub_le`: the density `σ` of `D1_A` is close
  to `ν` in mean near `x`.
* `PDEResLib.perimeter_preimage_add_smul_le`, `PDEResLib.setIntegral_fderiv_mul_preimage_le`: the
  two estimates.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology Metric Module
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {A : Set E} {x ν : E}

/-! ### Rescaling -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The volume of the preimage of a set under `z ↦ x + r z`. -/
theorem measure_preimage_add_smul [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (x : E) {r : ℝ} (hr : 0 < r) (S : Set E) :
    μ ((fun z ↦ x + r • z) ⁻¹' S) = ENNReal.ofReal ((r ^ finrank ℝ E)⁻¹) * μ S := by
  have h : (fun z ↦ x + r • z) ⁻¹' S = (r • ·) ⁻¹' ((x + ·) ⁻¹' S) := rfl
  rw [h, Measure.addHaar_preimage_smul μ hr.ne', measure_preimage_add,
    abs_of_pos (by positivity)]

section Field

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F]

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- The test field `y ↦ Φ((y - x) / r)`. -/
theorem exists_testField_rescale {V : Opens E} (Φ : 𝓓(V, HSHom E F)) (x : E) {r : ℝ} (hr : 0 < r)
    (hV : ∀ z ∈ V, x + r • z ∈ Ω) :
    ∃ Ψ : 𝓓(Ω, HSHom E F), (∀ y, Ψ y = Φ (r⁻¹ • (y - x))) ∧
      ∀ y, fieldDiv Ψ y = r⁻¹ • fieldDiv Φ (r⁻¹ • (y - x)) := by
  let e : E ≃ₜ E := (Homeomorph.addRight (-x)).trans (Homeomorph.smulOfNeZero r⁻¹ (by positivity))
  have he (y : E) : e y = r⁻¹ • (y - x) := by
    change r⁻¹ • (y + -x) = _
    rw [sub_eq_add_neg]
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y : E ↦ r⁻¹ • (y - x) := by fun_prop
  have hsupp : tsupport (Φ ∘ e) = e ⁻¹' tsupport Φ := tsupport_comp_eq_preimage Φ e
  have hfun : (Φ ∘ e : E → HSHom E F) = fun y ↦ Φ (r⁻¹ • (y - x)) := funext fun y ↦ by
    rw [Function.comp_apply, he]
  let Ψ : 𝓓(Ω, HSHom E F) := ⟨fun y ↦ Φ (r⁻¹ • (y - x)), Φ.contDiff.comp hc, by
      rw [← hfun]
      exact Φ.hasCompactSupport.comp_homeomorph e, by
      rw [← hfun, hsupp]
      intro y hy
      have h1 := hV _ (Φ.tsupport_subset hy)
      rwa [he, smul_inv_smul₀ hr.ne', add_sub_cancel] at h1⟩
  refine ⟨Ψ, fun _ ↦ rfl, fun y ↦ ?_⟩
  have hd : HasFDerivAt Ψ ((fderiv ℝ Φ (r⁻¹ • (y - x))) ∘L
      (r⁻¹ • ContinuousLinearMap.id ℝ E)) y :=
    ((Φ.contDiff.differentiable (by simp) _).hasFDerivAt).comp y
      (((hasFDerivAt_id y).sub_const x).const_smul r⁻¹)
  rw [fieldDiv_eq_sum (stdOrthonormalBasis ℝ E), fieldDiv_eq_sum (stdOrthonormalBasis ℝ E),
    hd.fderiv, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, show (r⁻¹ • ContinuousLinearMap.id ℝ E)
    (stdOrthonormalBasis ℝ E i) = r⁻¹ • stdOrthonormalBasis ℝ E i from rfl, map_smul, map_smul]

/-- **Rescaling the gradient**: the distributional gradient of `z ↦ u(x + r z)`. -/
theorem MemBV.setIntegral_inner_fieldDiv_rescale {u : E → F} (hu : MemBV μ Ω u) {V : Opens E}
    (Φ : 𝓓(V, HSHom E F)) {r : ℝ} (hr : 0 < r) (hV : ∀ z ∈ V, x + r • z ∈ Ω) :
    ∫ z in V, ⟪u (x + r • z), fieldDiv Φ z⟫ ∂μ = -((r ^ finrank ℝ E)⁻¹ * r *
      ∫ y, ⟪gradDensity μ Ω u y, Φ (r⁻¹ • (y - x))⟫ ∂variationMeasure μ Ω u) := by
  obtain ⟨Ψ, h1, h2⟩ := exists_testField_rescale Φ x hr hV
  have h := hu.integral_inner_fieldDiv_eq Ψ
  rw [setIntegral_inner_fieldDiv_eq_integral] at h
  simp only [h1, h2] at h
  rw [setIntegral_inner_fieldDiv_eq_integral Φ fun z ↦ u (x + r • z)]
  have e1 : ∫ z, ⟪u (x + r • z), fieldDiv Φ z⟫ ∂μ =
      (r ^ finrank ℝ E)⁻¹ * ∫ y, ⟪u y, fieldDiv Φ (r⁻¹ • (y - x))⟫ ∂μ := by
    have h3 := Measure.integral_comp_smul_of_nonneg μ
      (fun z ↦ ⟪u (x + z), fieldDiv Φ (r⁻¹ • z)⟫) r (hR := hr.le)
    simp only [inv_smul_smul₀ hr.ne'] at h3
    rw [h3, smul_eq_mul, ← integral_add_left_eq_self (μ := μ)
      (fun y ↦ ⟪u y, fieldDiv Φ (r⁻¹ • (y - x))⟫) x]
    simp only [add_sub_cancel_left]
  have e2 : ∫ y, ⟪u y, r⁻¹ • fieldDiv Φ (r⁻¹ • (y - x))⟫ ∂μ =
      r⁻¹ * ∫ y, ⟪u y, fieldDiv Φ (r⁻¹ • (y - x))⟫ ∂μ := by
    simp only [real_inner_smul_right]
    exact integral_const_mul _ _
  rw [e2, inv_mul_eq_iff_eq_mul₀ hr.ne'] at h
  rw [e1, h]
  ring

end Field

/-! ### The normal is almost constant near a point of the reduced boundary -/

/-- A unit vector field whose average is almost the unit vector `e` is close to `e` in mean. -/
theorem setIntegral_norm_sub_le_of_le_setIntegral_inner {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure X} [IsFiniteMeasure P] {g : X → H}
    (hg : Integrable g P) (hn : ∀ᵐ y ∂P, ‖g y‖ = 1) {e : H} (he : ‖e‖ = 1) {ε : ℝ} (hε : 0 < ε)
    {S : Set X} (h : (1 - ε ^ 2 / 8) * P.real S ≤ ∫ y in S, ⟪g y, e⟫ ∂P) :
    ∫ y in S, ‖g y - e‖ ∂P ≤ ε * P.real S := by
  have hi : Integrable (fun y ↦ ⟪g y, e⟫) (P.restrict S) := (hg.inner_const e).integrableOn
  have hc (c : ℝ) : Integrable (fun _ ↦ c) (P.restrict S) := integrable_const c
  have hs : Integrable (fun y ↦ 1 - ⟪g y, e⟫) (P.restrict S) := (hc 1).sub hi
  have hq : Integrable (fun y ↦ 2 / ε * (1 - ⟪g y, e⟫)) (P.restrict S) := hs.const_mul _
  have h1 : ∫ y in S, ‖g y - e‖ ∂P ≤ ∫ y in S, (ε / 2 + 2 / ε * (1 - ⟪g y, e⟫)) ∂P := by
    refine integral_mono_ae (hg.integrableOn.sub (integrable_const e)).norm
      ((hc _).add hq) ?_
    filter_upwards [ae_restrict_of_ae hn] with y hy
    have h2 := norm_sub_sq_real (g y) e
    rw [hy, he] at h2
    have h3 : 1 - ⟪g y, e⟫ = ‖g y - e‖ ^ 2 / 2 := by linarith
    rw [h3]
    set t := ‖g y - e‖
    have h4 : ε / 2 + 2 / ε * (t ^ 2 / 2) - t = (t - ε / 2) ^ 2 / ε + ε / 4 := by
      field_simp
      ring
    have h5 : 0 ≤ (t - ε / 2) ^ 2 / ε := by positivity
    linarith
  refine h1.trans ?_
  rw [integral_add (hc _) hq, integral_const_mul,
    integral_sub (hc 1) hi, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one]
  have h6 : P.real S - ∫ y in S, ⟪g y, e⟫ ∂P ≤ ε ^ 2 / 8 * P.real S := by linarith
  calc P.real S * (ε / 2) + 2 / ε * (P.real S - ∫ y in S, ⟪g y, e⟫ ∂P)
      ≤ P.real S * (ε / 2) + 2 / ε * (ε ^ 2 / 8 * P.real S) := by gcongr
    _ = 3 / 4 * (ε * P.real S) := by
        field_simp
        ring
    _ ≤ ε * P.real S := by
        have : 0 ≤ ε * P.real S := mul_nonneg hε.le measureReal_nonneg
        linarith

omit [μ.IsAddHaarMeasure] in
/-- `∫_{B_r} |σ - ν| d|D1_A| ≤ ε |D1_A|(B_r)` for small `r`. -/
theorem HasInnerNormal.eventually_setIntegral_norm_sub_le (h : HasInnerNormal μ Ω A x ν)
    (hu : MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∫ y in closedBall x r,
      ‖gradDensity μ Ω (A.indicator fun _ ↦ (1 : ℝ)) y - HSHom.tensor ν (1 : ℝ)‖
        ∂perimeterMeasure μ Ω A ≤ ε * (perimeterMeasure μ Ω A).real (closedBall x r) := by
  have hfin : IsFiniteMeasure (perimeterMeasure μ Ω A) := hu.isFiniteMeasure_variationMeasure
  have hfin' := hu.isFiniteMeasure_variationMeasure
  have hν : ‖(HSHom.tensor ν (1 : ℝ) : HSHom E ℝ)‖ = 1 := by
    rw [HSHom.norm_tensor, h.1, norm_one, one_mul]
  filter_upwards [h.eventually_le_setIntegral hu (ε := ε ^ 2 / 8) (by positivity)] with r hr
  exact setIntegral_norm_sub_le_of_le_setIntegral_inner hu.integrable_gradDensity
    hu.norm_gradDensity hν hε hr

/-! ### Estimates for the rescaled sets -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- The indicator function of a rescaled set. -/
theorem indicator_preimage_add_smul [NormedSpace ℝ E] (A : Set E) (x : E) (r : ℝ) (z : E) :
    ((fun z ↦ x + r • z) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) z =
      A.indicator (fun _ ↦ (1 : ℝ)) (x + r • z) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- The field `Φ((y - x) / r)`, `Φ` supported in `B_2`, vanishes outside `B_{2r}(x)`. -/
theorem testField_rescale_eq_zero [NormedSpace ℝ E]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Φ : 𝓓((⟨ball 0 2, isOpen_ball⟩ : Opens E), H)) {r : ℝ} (hr : 0 < r) {y : E}
    (hy : y ∉ closedBall x (2 * r)) : Φ (r⁻¹ • (y - x)) = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h ↦ hy ?_
  have h1 : r⁻¹ • (y - x) ∈ ball (0 : E) 2 := Φ.tsupport_subset h
  rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr] at h1
  rw [mem_closedBall_iff_norm]
  linarith

/-- An integral of a bounded function vanishing outside a set. -/
theorem abs_integral_le_of_eq_zero {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsFiniteMeasure P] {f : X → ℝ} {S : Set X} {M : ℝ}
    (h0 : ∀ y ∉ S, f y = 0) (hM : ∀ᵐ y ∂P, |f y| ≤ M) : |∫ y, f y ∂P| ≤ M * P.real S := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  exact norm_setIntegral_le_of_norm_le_const_ae' (f := f) (measure_lt_top _ _)
    (hM.mono fun y hy _ ↦ hy)

/-- The factor `r / r ^ n` compensates the growth of the perimeter. -/
theorem inv_pow_mul_mul_le_of_le {n : ℕ} (hn : 1 ≤ n) {r ω P : ℝ} (hr : 0 < r)
    (hP : P ≤ 2 * (n * (2 * r) ^ (n - 1) * ω)) :
    (r ^ n)⁻¹ * r * P ≤ 2 * (n * 2 ^ (n - 1) * ω) := by
  have h1 : r ^ n = r ^ (n - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have h2 : 0 < r ^ (n - 1) := by positivity
  calc (r ^ n)⁻¹ * r * P ≤ (r ^ n)⁻¹ * r * (2 * (n * (2 * r) ^ (n - 1) * ω)) := by gcongr
    _ = 2 * (n * 2 ^ (n - 1) * ω) := by
        rw [h1, mul_pow]
        field_simp

/-- **Perimeter bound for the rescaled sets.** -/
theorem perimeter_preimage_add_smul_le (hu : MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ))) {r : ℝ}
    (hr : 0 < r) (hrΩ : ball x (2 * r) ⊆ Ω) :
    perimeter μ ⟨ball 0 2, isOpen_ball⟩ ((fun z ↦ x + r • z) ⁻¹' A) ≤
      ENNReal.ofReal ((r ^ finrank ℝ E)⁻¹ * r *
        (perimeterMeasure μ Ω A).real (closedBall x (2 * r))) := by
  have hfin : IsFiniteMeasure (perimeterMeasure μ Ω A) := hu.isFiniteMeasure_variationMeasure
  have hfin' := hu.isFiniteMeasure_variationMeasure
  refine variation_le_iff.2 fun Φ hΦ ↦ ENNReal.ofReal_le_ofReal ?_
  have hV : ∀ z ∈ (⟨ball 0 2, isOpen_ball⟩ : Opens E), x + r • z ∈ Ω := fun z hz ↦ hrΩ (by
    have hz' : ‖z‖ < 2 := mem_ball_zero_iff.1 hz
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith)
  simp only [indicator_preimage_add_smul]
  rw [hu.setIntegral_inner_fieldDiv_rescale Φ hr hV, ← mul_neg]
  gcongr
  refine (neg_le_abs _).trans ((abs_integral_le_of_eq_zero (M := 1)
    (S := closedBall x (2 * r)) (fun y hy ↦ ?_) ?_).trans_eq (one_mul _))
  · rw [testField_rescale_eq_zero Φ hr hy, inner_zero_right]
  · filter_upwards [hu.norm_gradDensity] with y hy
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hy, one_mul]
    exact hΦ _

omit [MeasurableSpace E] [BorelSpace E] in
/-- The pointwise estimate behind the almost monotonicity. -/
private theorem neg_inner_tensor_le {w : E} (hw : 0 ≤ ⟪w, ν⟫) {c M : ℝ} (hc : 0 ≤ c) (hM : c ≤ M)
    (g : HSHom E ℝ) :
    -⟪g, HSHom.tensor w c⟫ ≤ M * ‖w‖ * ‖g - HSHom.tensor ν (1 : ℝ)‖ := by
  have h1 : ⟪g, HSHom.tensor w c⟫ =
      ⟪g - HSHom.tensor ν (1 : ℝ), HSHom.tensor w c⟫ + ⟪w, ν⟫ * c := by
    rw [inner_sub_left, HSHom.inner_tensor (HSHom.tensor ν (1 : ℝ)), HSHom.eval_tensor,
      real_inner_comm w ν]
    simp [mul_comm]
  have h2 := (abs_le.1 (abs_real_inner_le_norm (g - HSHom.tensor ν (1 : ℝ))
    (HSHom.tensor w c))).1
  rw [HSHom.norm_tensor, Real.norm_of_nonneg hc] at h2
  have h3 : 0 ≤ ⟪w, ν⟫ * c := mul_nonneg hw hc
  have h4 : ‖g - HSHom.tensor ν (1 : ℝ)‖ * (‖w‖ * c) ≤
      M * ‖w‖ * ‖g - HSHom.tensor ν (1 : ℝ)‖ := by
    calc ‖g - HSHom.tensor ν (1 : ℝ)‖ * (‖w‖ * c) = c * ‖w‖ * ‖g - HSHom.tensor ν (1 : ℝ)‖ := by
          ring
      _ ≤ _ := by gcongr
  linarith

/-- **Almost monotonicity of the rescaled sets** in the directions `w` with `⟪w, ν⟫ ≥ 0`. -/
theorem setIntegral_fderiv_mul_preimage_le (hu : MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ))) {r : ℝ}
    (hr : 0 < r) (hrΩ : ball x (2 * r) ⊆ Ω) {w : E} (hw : 0 ≤ ⟪w, ν⟫)
    (φ : 𝓓((⟨ball 0 2, isOpen_ball⟩ : Opens E), ℝ)) (hφ : ∀ z, 0 ≤ φ z) {M : ℝ}
    (hM : ∀ z, φ z ≤ M) :
    ∫ z in ball 0 2, fderiv ℝ φ z w * ((fun z ↦ x + r • z) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) z ∂μ
      ≤ (r ^ finrank ℝ E)⁻¹ * r * (M * ‖w‖ * ∫ y in closedBall x (2 * r),
        ‖gradDensity μ Ω (A.indicator fun _ ↦ (1 : ℝ)) y - HSHom.tensor ν (1 : ℝ)‖
          ∂perimeterMeasure μ Ω A) := by
  have hfin : IsFiniteMeasure (perimeterMeasure μ Ω A) := hu.isFiniteMeasure_variationMeasure
  have hfin' := hu.isFiniteMeasure_variationMeasure
  have hV : ∀ z ∈ (⟨ball 0 2, isOpen_ball⟩ : Opens E), x + r • z ∈ Ω := fun z hz ↦ hrΩ (by
    have hz' : ‖z‖ < 2 := mem_ball_zero_iff.1 hz
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith)
  have h := hu.setIntegral_inner_fieldDiv_rescale (tensorTest w φ) hr hV
  have e (z : E) : fderiv ℝ φ z w * ((fun z ↦ x + r • z) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) z =
      ⟪A.indicator (fun _ ↦ (1 : ℝ)) (x + r • z), fieldDiv (tensorTest w φ) z⟫ := by
    rw [fieldDiv_tensorTest, indicator_preimage_add_smul]
    rfl
  simp only [e]
  refine (show _ = _ from h).trans_le ?_
  rw [← mul_neg]
  gcongr
  -- the pointwise bound
  have hpt (y : E) : -⟪gradDensity μ Ω (A.indicator fun _ ↦ (1 : ℝ)) y,
      tensorTest w φ (r⁻¹ • (y - x))⟫ ≤ (closedBall x (2 * r)).indicator (fun y ↦ M * ‖w‖ *
        ‖gradDensity μ Ω (A.indicator fun _ ↦ (1 : ℝ)) y - HSHom.tensor ν (1 : ℝ)‖) y := by
    by_cases hy : y ∈ closedBall x (2 * r)
    · rw [indicator_of_mem hy, tensorTest_apply]
      exact neg_inner_tensor_le hw (hφ _) (hM _) _
    · rw [indicator_of_notMem hy, tensorTest_apply, testField_rescale_eq_zero φ hr hy,
        HSHom.inner_tensor, inner_zero_right, neg_zero]
  have hi : Integrable (fun y ↦ ‖gradDensity μ Ω (A.indicator fun _ ↦ (1 : ℝ)) y -
      HSHom.tensor ν (1 : ℝ)‖) (perimeterMeasure μ Ω A) :=
    (hu.integrable_gradDensity.sub (integrable_const _)).norm
  rw [← integral_neg, ← integral_const_mul, ← integral_indicator measurableSet_closedBall]
  have hr0 : 0 ≤ ∫ y, (closedBall x (2 * r)).indicator (fun y ↦ M * ‖w‖ *
      ‖gradDensity μ Ω (A.indicator fun _ ↦ (1 : ℝ)) y - HSHom.tensor ν (1 : ℝ)‖) y
        ∂perimeterMeasure μ Ω A := by
    have hM0 : 0 ≤ M := (hφ 0).trans (hM 0)
    exact integral_nonneg fun y ↦ indicator_nonneg (fun _ _ ↦ by positivity) y
  by_cases hint : Integrable (fun y ↦ -⟪gradDensity μ Ω (A.indicator fun _ ↦ (1 : ℝ)) y,
      tensorTest w φ (r⁻¹ • (y - x))⟫) (perimeterMeasure μ Ω A)
  · exact integral_mono hint ((hi.const_mul _).indicator measurableSet_closedBall) hpt
  · exact (integral_undef hint).trans_le hr0

end PDEResLib
