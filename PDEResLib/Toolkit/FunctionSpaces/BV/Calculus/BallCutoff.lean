import PDEResLib.Toolkit.FunctionSpaces.BV.Calculus.Product
import PDEResLib.Toolkit.FunctionSpaces.BV.Calculus.Slicing

/-!
# Cutting functions of bounded variation by balls

The two basic estimates of De Giorgi's theory. Let `u ∈ BV(Ω)`, let `B_r = B_r(x)` be a closed ball
inside `Ω`, and let `L` be the derivative at `r` of `s ↦ ∫_{B_s} |u - a| dx`; it exists for a.e. `r`
and is the integral of `|u - a|` over the sphere `∂B_r`.

## Main definitions

* `PDEResLib.radialCutoff x r R`: the Lipschitz function equal to `1` on `B_r(x)`, to `0` outside
  `B_R(x)`, and radially affine in between.

## Main results

* `PDEResLib.MemBV.integral_mul_inner_gradDensity_eq`: **integration by parts against a Lipschitz
  function** with compact support, `∫ f dD_v u = -∫ (∂_v f) u dx`.
* `PDEResLib.MemBV.abs_setIntegral_inner_gradDensity_le`: `|D_v u(B_r)| ≤ |v| L`.
* `PDEResLib.MemBV.abs_setIntegral_inner_gradDensity_le_of_norm_le`: hence `|D_v u(B_r)| ≤ C r ^ (n
  - 1)` if `u` is bounded.
* `PDEResLib.MemBV.variation_indicator_closedBall_le`: `|D(1_{B_r} u)|(Ω) ≤ |Du|(B_r) + L`, with `a
  = 0`. -/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace Gradient

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E]

/-! ### Radial cutoffs -/

/-- The function equal to `1` on `B_r(x)`, to `0` outside `B_R(x)` and radially affine in between.
-/
def radialCutoff (x : E) (r R : ℝ) (y : E) : ℝ := max 0 (min 1 ((R - r)⁻¹ * (R - ‖y - x‖)))

variable {x : E} {r R : ℝ}

/-- The cutoff is nonnegative. -/
theorem radialCutoff_nonneg (y : E) : 0 ≤ radialCutoff x r R y := le_max_left _ _

/-- The cutoff is at most `1`. -/
theorem radialCutoff_le_one (y : E) : radialCutoff x r R y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- The cutoff is `1` on the inner ball. -/
theorem radialCutoff_eq_one (h : r < R) {y : E} (hy : y ∈ closedBall x r) :
    radialCutoff x r R y = 1 := by
  rw [mem_closedBall_iff_norm] at hy
  have h1 : 1 ≤ (R - r)⁻¹ * (R - ‖y - x‖) := by
    rw [← div_eq_inv_mul, one_le_div (by linarith)]
    linarith
  rw [radialCutoff, min_eq_left h1, max_eq_right zero_le_one]

/-- The cutoff is `0` outside the outer ball. -/
theorem radialCutoff_eq_zero (h : r < R) {y : E} (hy : y ∉ ball x R) :
    radialCutoff x r R y = 0 := by
  rw [mem_ball_iff_norm, not_lt] at hy
  refine max_eq_left ((min_le_right _ _).trans ?_)
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (by linarith)) (by linarith)

/-- The cutoff is Lipschitz with constant `1 / (R - r)`. -/
theorem lipschitzWith_radialCutoff (h : r < R) :
    LipschitzWith (Real.toNNReal (R - r)⁻¹) (radialCutoff x r R) := by
  refine LipschitzWith.const_max (LipschitzWith.const_min (LipschitzWith.of_dist_le_mul
    fun y z ↦ ?_) 1) 0
  have hp : 0 < (R - r)⁻¹ := inv_pos.2 (by linarith)
  rw [Real.coe_toNNReal _ hp.le, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hp]
  gcongr
  rw [show R - ‖y - x‖ - (R - ‖z - x‖) = ‖z - x‖ - ‖y - x‖ by ring, dist_eq_norm, norm_sub_rev y z]
  refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
  congr 1
  abel

/-- The support of the cutoff is contained in the outer closed ball. -/
theorem tsupport_radialCutoff_subset (h : r < R) :
    tsupport (radialCutoff x r R) ⊆ closedBall x R :=
  closure_minimal (fun _ hy ↦ ball_subset_closedBall
    (by_contra fun hcon ↦ hy (radialCutoff_eq_zero h hcon))) isClosed_closedBall

variable [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- The gradient of the cutoff is at most `1 / (R - r)`, and it vanishes outside the annulus. -/
theorem norm_fderiv_radialCutoff_le [NormedSpace ℝ E] (h : r < R) (y : E) :
    ‖fderiv ℝ (radialCutoff x r R) y‖ ≤
      (closedBall x R \ ball x r).indicator (fun _ ↦ (R - r)⁻¹) y := by
  by_cases hy : y ∈ closedBall x R \ ball x r
  · rw [indicator_of_mem hy]
    refine (norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_radialCutoff h)).trans_eq ?_
    exact Real.coe_toNNReal _ (inv_nonneg.2 (by linarith))
  · rw [indicator_of_notMem hy]
    have h0 : fderiv ℝ (radialCutoff x r R) y = 0 := by
      by_cases h1 : y ∈ closedBall x R
      · have h2 : y ∈ ball x r := not_not.1 fun h2 ↦ hy ⟨h1, h2⟩
        have h3 : radialCutoff x r R =ᶠ[𝓝 y] fun _ ↦ 1 := by
          filter_upwards [isOpen_ball.mem_nhds h2] with z hz
          exact radialCutoff_eq_one h (ball_subset_closedBall hz)
        rw [h3.fderiv_eq, fderiv_fun_const]
      · have h3 : radialCutoff x r R =ᶠ[𝓝 y] fun _ ↦ 0 := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h1] with z hz
          exact radialCutoff_eq_zero h fun hz' ↦ hz (ball_subset_closedBall hz')
        rw [h3.fderiv_eq, fderiv_fun_const]
    rw [h0, norm_zero]

/-! ### Integration by parts against Lipschitz functions -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {u : E → F}

/-- **Integration by parts against a Lipschitz function**: `∫ f d⟪D_v u, c⟫ = -∫ (∂_v f) ⟪u, c⟫` for
`u ∈ BV(Ω)` and `f` Lipschitz with compact support in `Ω`. -/
theorem MemBV.integral_mul_inner_gradDensity_eq (hu : MemBV μ Ω u) {L : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith L f) (hfc : HasCompactSupport f) (hfΩ : tsupport f ⊆ Ω) (v : E) (c : F) :
    ∫ y, f y * ⟪gradDensity μ Ω u y, HSHom.tensor v c⟫ ∂variationMeasure μ Ω u =
      -∫ y in Ω, fderiv ℝ f y v * ⟪u y, c⟫ ∂μ := by
  -- a test function equal to `1` on the support of `f`
  obtain ⟨η, h1, h2, h3, h4⟩ := exists_contDiff_eqOn_one_tsupport_subset hfc Ω.isOpen hfΩ
  let ψ : 𝓓(Ω, F) := ⟨fun y ↦ η y • c, h1.smul contDiff_const, h2.smul_right,
    (tsupport_smul_subset_left _ _).trans h3⟩
  have hψ (y : E) : ψ y = η y • c := rfl
  have e1 (y : E) (hy : f y ≠ 0) : fderiv ℝ ψ y v = 0 := by
    have h5 : (fun z ↦ ψ z) =ᶠ[𝓝 y] fun _ ↦ c := by
      filter_upwards [(hf.continuous.isOpen_support).mem_nhds hy] with z hz
      rw [hψ, h4 (subset_tsupport _ hz), Pi.one_apply, one_smul]
    have h6 : fderiv ℝ ψ y = 0 := by
      rw [show (ψ : E → F) = fun z ↦ ψ z from rfl, h5.fderiv_eq, fderiv_fun_const]
    rw [h6]
    rfl
  have h := hu.setIntegral_inner_smul_fieldDiv hf (tensorTest v ψ)
  have h0 : ∫ y in Ω, ⟪f y • u y, fieldDiv (tensorTest v ψ) y⟫ ∂μ = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [fieldDiv_tensorTest]
    by_cases hy : f y = 0
    · simp [hy]
    · simp [e1 y hy]
  rw [h0, eq_comm, neg_eq_zero, add_eq_zero_iff_eq_neg] at h
  have e2 : ∀ y, f y * ⟪gradDensity μ Ω u y, HSHom.tensor v c⟫ =
      f y * ⟪gradDensity μ Ω u y, tensorTest v ψ y⟫ := fun y ↦ by
    by_cases hy : f y = 0
    · rw [hy, zero_mul, zero_mul]
    · rw [tensorTest_apply, hψ, h4 (subset_tsupport _ hy), Pi.one_apply, one_smul]
  rw [integral_congr_ae (.of_forall e2), h]
  congr 1
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [tensorTest_apply, HSHom.inner_tensor, HSHom.eval_tensor, real_inner_smul_left, hψ,
    inner_gradient_left]
  by_cases hy : y ∈ tsupport f
  · rw [h4 hy, Pi.one_apply, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport (f := fderiv ℝ f)
      fun hy' ↦ hy (tsupport_fderiv_subset ℝ hy')]
    simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The integral of the derivative of a Lipschitz function with compact support vanishes. -/
theorem integral_fderiv_eq_zero_of_lipschitzWith [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith L f)
    (hfc : HasCompactSupport f) (v : E) : ∫ y, fderiv ℝ f y v ∂μ = 0 := by
  have h := LipschitzWith.integral_lineDeriv_mul_eq (μ := μ)
    (LipschitzWith.const (α := E) (1 : ℝ)) hf hfc v
  have h1 : ∀ y, lineDeriv ℝ (fun _ : E ↦ (1 : ℝ)) y v = 0 := fun y ↦ by simp [lineDeriv]
  simp only [h1, zero_mul, integral_zero, mul_one] at h
  have h2 : ∀ᵐ y ∂μ, lineDeriv ℝ f y (-v) = -fderiv ℝ f y v := by
    filter_upwards [hf.ae_differentiableAt] with y hy
    rw [hy.lineDeriv_eq_fderiv, map_neg]
  rw [integral_congr_ae h2, integral_neg, eq_comm, neg_eq_zero] at h
  exact h

/-- The estimate of `D_v u` on an annulus. -/
theorem MemBV.abs_integral_radialCutoff_mul_inner_le (hu : MemBV μ Ω u) (h : r < R)
    (hR : closedBall x R ⊆ Ω) (v : E) (a c : F) :
    |∫ y, radialCutoff x r R y * ⟪gradDensity μ Ω u y, HSHom.tensor v c⟫ ∂variationMeasure μ Ω u| ≤
      (R - r)⁻¹ * (‖v‖ * ‖c‖ * ∫ y in closedBall x R \ ball x r, ‖u y - a‖ ∂μ) := by
  have hL := lipschitzWith_radialCutoff (x := x) h
  have hs := tsupport_radialCutoff_subset (x := x) h
  have hc : HasCompactSupport (radialCutoff x r R) :=
    (isCompact_closedBall x R).of_isClosed_subset (isClosed_tsupport _) hs
  have hp : 0 < (R - r)⁻¹ := inv_pos.2 (by linarith)
  set f := radialCutoff x r R
  rw [hu.integral_mul_inner_gradDensity_eq hL hc (hs.trans hR), abs_neg]
  have hm : MeasurableSet (closedBall x R \ ball x r) :=
    measurableSet_closedBall.diff measurableSet_ball
  have hD0 : ∀ y ∉ closedBall x R \ ball x r, fderiv ℝ f y v = 0 := fun y hy ↦ by
    have h1 := norm_fderiv_radialCutoff_le (x := x) h y
    rw [indicator_of_notMem hy, norm_le_zero_iff] at h1
    rw [show fderiv ℝ f y = 0 from h1]
    rfl
  -- the integral over `Ω` is the integral over the annulus
  have hsub : closedBall x R \ ball x r ⊆ (Ω : Set E) := sdiff_subset.trans hR
  have e1 : ∫ y in Ω, fderiv ℝ f y v * ⟪u y, c⟫ ∂μ =
      ∫ y in closedBall x R \ ball x r, fderiv ℝ f y v * ⟪u y, c⟫ ∂μ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hsub
      fun y hy ↦ by rw [hD0 y hy.2, zero_mul]
  have e2 : ∫ y in closedBall x R \ ball x r, fderiv ℝ f y v ∂μ = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hD0]
    exact integral_fderiv_eq_zero_of_lipschitzWith hL hc v
  have hfin : μ (closedBall x R \ ball x r) ≠ ⊤ :=
    measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne
  have hmeas : AEStronglyMeasurable (fun y ↦ fderiv ℝ f y v)
      (μ.restrict (closedBall x R \ ball x r)) :=
    (measurable_fderiv_apply_const ℝ f v).aestronglyMeasurable
  have hbd (y : E) : ‖fderiv ℝ f y v‖ ≤ (R - r)⁻¹ * ‖v‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    refine (norm_fderiv_radialCutoff_le h y).trans ?_
    exact indicator_le_self' (fun _ _ ↦ hp.le) y
  have hui : IntegrableOn u (closedBall x R \ ball x r) μ :=
    (memLp_one_iff_integrable.1 hu.1).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hi1 : IntegrableOn (fun y ↦ fderiv ℝ f y v * ⟪u y, c⟫) (closedBall x R \ ball x r) μ :=
    (hui.inner_const c).bdd_mul hmeas (.of_forall hbd)
  have hi2 : IntegrableOn (fun y ↦ fderiv ℝ f y v * ⟪a, c⟫) (closedBall x R \ ball x r) μ :=
    (integrableOn_const hfin).bdd_mul hmeas (.of_forall hbd)
  have e3 : ∫ y in Ω, fderiv ℝ f y v * ⟪u y, c⟫ ∂μ =
      ∫ y in closedBall x R \ ball x r, fderiv ℝ f y v * ⟪u y - a, c⟫ ∂μ := by
    simp only [inner_sub_left, mul_sub]
    rw [integral_sub hi1 hi2, integral_mul_const, e2, zero_mul, sub_zero, e1]
  rw [e3, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
    (((hui.sub (integrableOn_const hfin)).norm.const_mul _).const_mul _) (.of_forall fun y ↦ ?_)
  dsimp only
  rw [norm_mul]
  calc ‖fderiv ℝ f y v‖ * ‖⟪u y - a, c⟫‖ ≤ ((R - r)⁻¹ * ‖v‖) * (‖u y - a‖ * ‖c‖) := by
        gcongr
        · exact hbd y
        · exact norm_inner_le_norm _ _
    _ = _ := by ring

/-! ### Passage to the limit -/

omit [FiniteDimensional ℝ F] [InnerProductSpace ℝ F] in
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The mean of `|w|` over the annuli `B_R \ B_r` tends to the derivative at `r` of the integral
over balls. -/
theorem tendsto_annulus_of_hasDerivAt [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {w : E → F} (hw : IntegrableOn w Ω μ) {ρ L : ℝ}
    (hρ : closedBall x ρ ⊆ Ω) (hr : r ∈ Ioo 0 ρ)
    (hL : HasDerivAt (fun s ↦ ∫ y in closedBall x s, ‖w y‖ ∂μ) L r) :
    Tendsto (fun R ↦ (R - r)⁻¹ * ∫ y in closedBall x R \ ball x r, ‖w y‖ ∂μ) (𝓝[>] r) (𝓝 L) := by
  have h := hL.tendsto_slope.mono_left
    (nhdsWithin_mono r (show Ioi r ⊆ {r}ᶜ from fun y hy ↦ ne_of_gt hy))
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr.2] with R hR
  have hi {s : ℝ} (hs : s ≤ ρ) : IntegrableOn (fun y ↦ ‖w y‖) (closedBall x s) μ :=
    (hw.mono_set ((closedBall_subset_closedBall hs).trans hρ)).norm
  have e : (closedBall x R \ ball x r : Set E) =ᵐ[μ] (closedBall x R \ closedBall x r : Set E) :=
    ae_eq_set_sdiff .rfl (ae_eq_of_subset_of_measure_ge ball_subset_closedBall (by
      rw [← ball_union_sphere]
      refine (measure_union_le _ _).trans ?_
      rw [Measure.addHaar_sphere_of_ne_zero μ x hr.1.ne', add_zero])
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne)
  rw [slope_def_field, setIntegral_congr_set e, setIntegral_sdiff measurableSet_closedBall
    (hi hR.2.le) (closedBall_subset_closedBall hR.1.le), div_eq_inv_mul]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The integrals against the cutoffs tend to the integral over the closed ball. -/
theorem tendsto_integral_radialCutoff_mul {ν : Measure E} {g : E → ℝ} (hg : Integrable g ν)
    (r : ℝ) : Tendsto (fun R ↦ ∫ y, radialCutoff x r R y * g y ∂ν) (𝓝[>] r)
      (𝓝 (∫ y in closedBall x r, g y ∂ν)) := by
  rw [← integral_indicator measurableSet_closedBall]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖g y‖) ?_ ?_ hg.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with R hR
    exact (lipschitzWith_radialCutoff hR).continuous.aestronglyMeasurable.mul hg.1
  · refine .of_forall fun R ↦ .of_forall fun y ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (radialCutoff_nonneg y)]
    exact mul_le_of_le_one_left (norm_nonneg _) (radialCutoff_le_one y)
  · refine .of_forall fun y ↦ tendsto_const_nhds.congr' ?_
    by_cases hy : y ∈ closedBall x r
    · filter_upwards [self_mem_nhdsWithin] with R hR
      rw [indicator_of_mem hy, radialCutoff_eq_one hR hy, one_mul]
    · have hy' : r < dist y x := not_le.1 hy
      filter_upwards [Ioo_mem_nhdsGT hy'] with R hR
      rw [indicator_of_notMem hy, radialCutoff_eq_zero hR.1 fun h ↦ (hR.2.trans h).false, zero_mul]

/-- **The flux of the gradient through a ball**: `|⟪D_v u(B_r), c⟫| ≤ |v| |c| L`, where `L` is the
derivative at `r` of `s ↦ ∫_{B_s} |u - a|`. -/
theorem MemBV.abs_setIntegral_inner_gradDensity_le (hu : MemBV μ Ω u) {ρ L : ℝ}
    (hρ : closedBall x ρ ⊆ Ω) (hr : r ∈ Ioo 0 ρ) {a : F}
    (hL : HasDerivAt (fun s ↦ ∫ y in closedBall x s, ‖u y - a‖ ∂μ) L r) (v : E) (c : F) :
    |∫ y in closedBall x r, ⟪gradDensity μ Ω u y, HSHom.tensor v c⟫ ∂variationMeasure μ Ω u| ≤
      ‖v‖ * ‖c‖ * L := by
  -- replace `Ω` by a ball, on which the constants are integrable
  have hw : IntegrableOn (fun y ↦ u y - a) (ball x ρ) μ :=
    ((memLp_one_iff_integrable.1 hu.1).mono_measure
      (Measure.restrict_mono (ball_subset_closedBall.trans hρ) le_rfl)).sub
      (integrableOn_const measure_ball_lt_top.ne)
  obtain ⟨ρ', h1, h2⟩ := exists_between hr.2
  have h3 := tendsto_annulus_of_hasDerivAt (Ω := ⟨ball x ρ, isOpen_ball⟩) hw
    (closedBall_subset_ball h2) ⟨hr.1, h1⟩ hL
  have h4 := (tendsto_integral_radialCutoff_mul (x := x)
    (hu.integrable_gradDensity.inner_const (HSHom.tensor v c)) r).abs
  refine le_of_tendsto_of_tendsto h4 (h3.const_mul (‖v‖ * ‖c‖)) ?_
  filter_upwards [Ioo_mem_nhdsGT hr.2] with R hR
  refine (hu.abs_integral_radialCutoff_mul_inner_le hR.1
    ((closedBall_subset_closedBall hR.2.le).trans hρ) v a c).trans (le_of_eq ?_)
  ring

/-- **The flux of the gradient of a bounded function through a ball**: if `|u| ≤ M`, then
`|⟪D_v u(B_r), c⟫| ≤ |v| |c| M n ω r ^ (n - 1)`, where `ω` is the volume of the unit ball. -/
theorem MemBV.abs_setIntegral_inner_gradDensity_le_of_norm_le (hu : MemBV μ Ω u) {ρ M : ℝ}
    (hρ : closedBall x ρ ⊆ Ω) (hr : r ∈ Ioo 0 ρ) (hM : ∀ y, ‖u y‖ ≤ M) (v : E) (c : F) :
    |∫ y in closedBall x r, ⟪gradDensity μ Ω u y, HSHom.tensor v c⟫ ∂variationMeasure μ Ω u| ≤
      ‖v‖ * ‖c‖ * (M * (Module.finrank ℝ E * r ^ (Module.finrank ℝ E - 1) *
        μ.real (ball (0 : E) 1))) := by
  have hL : HasDerivAt (fun s ↦ ∫ _ in closedBall x s, ‖(1 : ℝ)‖ ∂μ)
      (Module.finrank ℝ E * r ^ (Module.finrank ℝ E - 1) * μ.real (ball (0 : E) 1)) r := by
    refine ((hasDerivAt_pow (Module.finrank ℝ E) r).mul_const _).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr.1] with s hs
    rw [norm_one, setIntegral_const, smul_eq_mul, mul_one,
      Measure.addHaar_real_closedBall μ x (le_of_lt hs)]
  obtain ⟨ρ', h1, h2⟩ := exists_between hr.2
  have h3 := tendsto_annulus_of_hasDerivAt (Ω := ⟨ball x ρ, isOpen_ball⟩)
    (w := fun _ : E ↦ (1 : ℝ)) (integrableOn_const measure_ball_lt_top.ne)
    (closedBall_subset_ball h2) ⟨hr.1, h1⟩ hL
  have h4 := (tendsto_integral_radialCutoff_mul (x := x)
    (hu.integrable_gradDensity.inner_const (HSHom.tensor v c)) r).abs
  refine le_of_tendsto_of_tendsto h4 ((h3.const_mul M).const_mul (‖v‖ * ‖c‖)) ?_
  filter_upwards [Ioo_mem_nhdsGT hr.2] with R hR
  refine (hu.abs_integral_radialCutoff_mul_inner_le hR.1
    ((closedBall_subset_closedBall hR.2.le).trans hρ) v 0 c).trans ?_
  have hp : 0 < (R - r)⁻¹ := inv_pos.2 (by linarith [hR.1])
  have h5 : ∫ y in closedBall x R \ ball x r, ‖u y - 0‖ ∂μ ≤
      M * ∫ _ in closedBall x R \ ball x r, ‖(1 : ℝ)‖ ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
      (integrableOn_const (measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne))
      (.of_forall fun y ↦ ?_)
    simpa using hM y
  calc (R - r)⁻¹ * (‖v‖ * ‖c‖ * ∫ y in closedBall x R \ ball x r, ‖u y - 0‖ ∂μ)
      ≤ (R - r)⁻¹ * (‖v‖ * ‖c‖ * (M * ∫ _ in closedBall x R \ ball x r, ‖(1 : ℝ)‖ ∂μ)) := by
        gcongr
    _ = _ := by ring

/-- **Cutting by a ball**: `|D(1_{B_r} u)|(Ω) ≤ |Du|(B_r) + L`, where `L` is the derivative at `r`
of `s ↦ ∫_{B_s} |u|`. -/
theorem MemBV.variation_indicator_closedBall_le (hu : MemBV μ Ω u) {ρ L : ℝ}
    (hρ : closedBall x ρ ⊆ Ω) (hr : r ∈ Ioo 0 ρ)
    (hL : HasDerivAt (fun s ↦ ∫ y in closedBall x s, ‖u y‖ ∂μ) L r) :
    variation μ Ω ((closedBall x r).indicator u) ≤
      variationMeasure μ Ω u (closedBall x r) + ENNReal.ofReal L := by
  have hfin := hu.isFiniteMeasure_variationMeasure
  have hui := memLp_one_iff_integrable.1 hu.1
  have h3 := tendsto_annulus_of_hasDerivAt hui hρ hr hL
  have hm (R : ℝ) : MeasurableSet (closedBall x R \ ball x r) :=
    measurableSet_closedBall.diff measurableSet_ball
  have hann {R : ℝ} (hR : R < ρ) : ∫⁻ y in closedBall x R \ ball x r, ‖u y‖ₑ ∂μ =
      ENNReal.ofReal (∫ y in closedBall x R \ ball x r, ‖u y‖ ∂μ) :=
    (ofReal_integral_norm_eq_lintegral_eNorm (hui.mono_measure (Measure.restrict_mono
      (sdiff_subset.trans ((closedBall_subset_closedBall hR.le).trans hρ)) le_rfl))).symm
  -- the integrals over the annuli tend to zero
  have h0 : Tendsto (fun R ↦ ∫⁻ y in closedBall x R \ ball x r, ‖u y‖ₑ ∂μ) (𝓝[>] r) (𝓝 0) := by
    have h4 : Tendsto (fun R ↦ R - r) (𝓝[>] r) (𝓝 0) := by
      have h : Continuous fun R : ℝ ↦ R - r := by fun_prop
      simpa using (h.tendsto r).mono_left nhdsWithin_le_nhds
    have h5 := ENNReal.tendsto_ofReal (h4.mul h3)
    rw [zero_mul, ENNReal.ofReal_zero] at h5
    refine h5.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr.2] with R hR
    rw [hann hR.2, ← mul_assoc, mul_inv_cancel₀ (by linarith [hR.1]), one_mul]
  have hli : LocallyIntegrableOn ((closedBall x r).indicator u) Ω μ :=
    IntegrableOn.locallyIntegrableOn (hui.indicator measurableSet_closedBall)
  have h6 : variation μ Ω ((closedBall x r).indicator u) ≤
      liminf (fun R ↦ variation μ Ω fun y ↦ radialCutoff x r R y • u y) (𝓝[>] r) := by
    have hli' (R : Ioi r) : LocallyIntegrableOn (fun y ↦ radialCutoff x r R y • u y) Ω μ :=
      IntegrableOn.locallyIntegrableOn (Integrable.bdd_smul hui 1
        (lipschitzWith_radialCutoff R.property).continuous.aestronglyMeasurable
        (.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (radialCutoff_nonneg y)]
          exact radialCutoff_le_one y))
    have h7 := variation_le_liminf (l := comap ((↑) : Ioi r → ℝ) (𝓝[>] r)) hli' hli fun K hKΩ _ ↦ by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h0.comp tendsto_comap) (fun _ ↦ zero_le) fun R ↦ ?_
      have hum : AEStronglyMeasurable u (μ.restrict K) :=
        hu.1.aestronglyMeasurable.mono_measure (Measure.restrict_mono hKΩ le_rfl)
      have hfm : AEStronglyMeasurable (fun y ↦ radialCutoff x r R y • u y) (μ.restrict K) :=
        (lipschitzWith_radialCutoff R.property).continuous.aestronglyMeasurable.smul hum
      rw [eLpNorm_one_eq_lintegral_eNorm (hfm.sub (hum.indicator measurableSet_closedBall))]
      rw [Function.comp_apply, ← lintegral_indicator (hm R)]
      refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun y ↦ ?_)
      dsimp only [Pi.sub_apply]
      by_cases hy : y ∈ closedBall x r
      · rw [indicator_of_mem hy, radialCutoff_eq_one R.property hy, one_smul, sub_self, eNorm_zero]
        exact zero_le
      rw [indicator_of_notMem hy, sub_zero]
      by_cases hy' : y ∈ ball x R
      · rw [indicator_of_mem (show y ∈ closedBall x R \ ball x r from
            ⟨ball_subset_closedBall hy', fun h ↦ hy (ball_subset_closedBall h)⟩),
          eNorm_smul, ← ofReal_norm (radialCutoff x r R y),
          Real.norm_of_nonneg (radialCutoff_nonneg y)]
        exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (radialCutoff_le_one y))
      · rw [radialCutoff_eq_zero R.property hy', zero_smul, eNorm_zero]
        exact zero_le
    refine h7.trans (le_of_eq ?_)
    have h8 : map ((↑) : Ioi r → ℝ) (comap (↑) (𝓝[>] r)) = 𝓝[>] r :=
      map_comap_of_mem (by rw [Subtype.range_coe]; exact self_mem_nhdsWithin)
    conv_rhs => rw [← h8]
    rw [liminf, liminf, map_map]
    rfl
  refine h6.trans ?_
  have h8 : Tendsto (fun R ↦ variationMeasure μ Ω u (closedBall x R) +
      ENNReal.ofReal ((R - r)⁻¹ * ∫ y in closedBall x R \ ball x r, ‖u y‖ ∂μ)) (𝓝[>] r)
      (𝓝 (variationMeasure μ Ω u (closedBall x r) + ENNReal.ofReal L)) := by
    refine Tendsto.add ?_ (ENNReal.tendsto_ofReal h3)
    have e : closedBall x r = ⋂ R > r, closedBall x R := by
      ext y
      simp only [mem_iInter, mem_closedBall]
      exact ⟨fun h R hR ↦ h.trans (le_of_lt hR), fun h ↦ le_of_forall_gt_imp_ge_of_dense h⟩
    rw [e]
    exact tendsto_measure_biInter_gt (fun R _ ↦ measurableSet_closedBall.nullMeasurableSet)
      (fun i j _ hij ↦ closedBall_subset_closedBall hij) ⟨r + 1, by linarith, measure_ne_top _ _⟩
  rw [← h8.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [Ioo_mem_nhdsGT hr.2] with R hR
  have hp : 0 < (R - r)⁻¹ := inv_pos.2 (by linarith [hR.1])
  refine (hu.variation_smul_le (lipschitzWith_radialCutoff hR.1)).trans (add_le_add ?_ ?_)
  · rw [← lintegral_indicator_one measurableSet_closedBall]
    refine lintegral_mono fun y ↦ ?_
    by_cases hy : y ∈ closedBall x R
    · rw [indicator_of_mem hy, ← ofReal_norm, Real.norm_of_nonneg (radialCutoff_nonneg y)]
      exact ENNReal.ofReal_le_one.2 (radialCutoff_le_one y)
    · rw [radialCutoff_eq_zero hR.1 fun h ↦ hy (ball_subset_closedBall h), eNorm_zero]
      exact zero_le
  · rw [ENNReal.ofReal_mul hp.le, ← hann hR.2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator (hm R)]
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun y ↦ ?_)
    have h9 := norm_fderiv_radialCutoff_le (x := x) hR.1 y
    by_cases hy : y ∈ closedBall x R \ ball x r
    · rw [indicator_of_mem hy] at h9 ⊢
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal h9
    · rw [indicator_of_notMem hy, norm_le_zero_iff] at h9
      rw [show fderiv ℝ (radialCutoff x r R) y = 0 from h9]
      exact (show ‖(0 : E →L[ℝ] ℝ)‖ₑ * ‖u y‖ₑ = 0 by
        rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero, zero_mul]).trans_le zero_le

end PDEResLib
