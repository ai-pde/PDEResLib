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
  simp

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
  set f := radialCutoff x r R
  set A := closedBall x R \ ball x r
  have hA : MeasurableSet A := measurableSet_closedBall.diff measurableSet_ball
  have hAΩ : A ⊆ (Ω : Set E) := sdiff_subset.trans hR
  have hAfin : μ A ≠ ⊤ := measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne
  have hm (ν : Measure E) : AEStronglyMeasurable (fun y ↦ fderiv ℝ f y v) ν :=
    (measurable_fderiv_apply_const ℝ f v).aestronglyMeasurable
  have hbd (y : E) : ‖fderiv ℝ f y v‖ ≤ A.indicator (fun _ ↦ (R - r)⁻¹ * ‖v‖) y := by
    refine ((fderiv ℝ f y).le_of_opNorm_le (norm_fderiv_radialCutoff_le h y) v).trans_eq ?_
    by_cases hy : y ∈ A <;> simp [A, hy]
  have hD : IntegrableOn (fun y ↦ fderiv ℝ f y v) Ω μ :=
    (((integrable_indicator_iff hA).2 (integrableOn_const hAfin)).mono' (hm _)
      (.of_forall hbd)).integrableOn
  -- the constant `a` may be subtracted, and `|∂_v f ⟪u - a, c⟫|` is bounded on the annulus
  have hb (y : E) : ‖fderiv ℝ f y v * ⟪u y - a, c⟫‖ ≤
      A.indicator (fun y ↦ (R - r)⁻¹ * (‖v‖ * ‖c‖ * ‖u y - a‖)) y := by
    rw [norm_mul]
    refine (mul_le_mul (hbd y) (norm_inner_le_norm _ _) (norm_nonneg _)
      ((norm_nonneg _).trans (hbd y))).trans_eq ?_
    by_cases hy : y ∈ A
    · simp only [indicator_of_mem hy]
      ring
    · simp [hy]
  have hui := memLp_one_iff_integrable.1 hu.1
  have hi : Integrable (A.indicator fun y ↦ (R - r)⁻¹ * (‖v‖ * ‖c‖ * ‖u y - a‖))
      (μ.restrict Ω) := ((integrable_indicator_iff hA).2
    ((((hui.mono_measure (Measure.restrict_mono hAΩ le_rfl)).sub
      (integrableOn_const hAfin)).norm.const_mul _).const_mul _)).integrableOn
  have e : ∫ y in Ω, fderiv ℝ f y v * ⟪u y, c⟫ ∂μ =
      ∫ y in Ω, fderiv ℝ f y v * ⟪u y - a, c⟫ ∂μ := by
    have h0 : ∫ y in Ω, fderiv ℝ f y v ∂μ = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_]
      · exact integral_fderiv_eq_zero_of_lipschitzWith hL hc v
      · simpa [show y ∉ A from fun h ↦ hy (hAΩ h)] using hbd y
    have h1 := integral_add (hi.mono' ((hm _).mul ((hui.1.sub
      aestronglyMeasurable_const).inner aestronglyMeasurable_const)) (.of_forall hb))
        (hD.mul_const ⟪a, c⟫)
    rw [integral_mul_const, h0, zero_mul, add_zero] at h1
    exact (integral_congr_ae (.of_forall fun y ↦ by simp [inner_sub_left, mul_sub])).trans h1
  rw [hu.integral_mul_inner_gradDensity_eq hL hc (hs.trans hR), abs_neg, e, ← integral_const_mul,
    ← integral_const_mul, ← inter_eq_right.2 hAΩ, ← setIntegral_indicator hA]
  exact norm_integral_le_of_norm_le hi (.of_forall hb)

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

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The cutoffs converge pointwise to the indicator function of the closed ball as `R → r⁺`. -/
theorem tendsto_radialCutoff (r : ℝ) (y : E) : Tendsto (fun R ↦ radialCutoff x r R y) (𝓝[>] r)
    (𝓝 ((closedBall x r).indicator (fun _ ↦ 1) y)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases hy : y ∈ closedBall x r
  · filter_upwards [self_mem_nhdsWithin] with R hR
    rw [indicator_of_mem hy, radialCutoff_eq_one hR hy]
  · filter_upwards [Ioo_mem_nhdsGT (not_le.1 hy : r < dist y x)] with R hR
    rw [indicator_of_notMem hy, radialCutoff_eq_zero hR.1 fun h ↦ (hR.2.trans h).false]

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
  · refine .of_forall fun y ↦ ?_
    have h := (tendsto_radialCutoff (x := x) r y).mul_const (g y)
    by_cases hy : y ∈ closedBall x r <;> simpa [hy] using h

/-- The flux of the gradient through a ball, if `|u - a| ≤ |w|` and `L` is the derivative at `r` of
`s ↦ ∫_{B_s} |w|`. -/
private theorem MemBV.abs_setIntegral_inner_gradDensity_le_of_le (hu : MemBV μ Ω u) {ρ L : ℝ}
    (hρ : closedBall x ρ ⊆ Ω) (hr : r ∈ Ioo 0 ρ) {a : F} {G : Type*} [NormedAddCommGroup G]
    {w : E → G}
    (hw : IntegrableOn w (ball x ρ) μ) (hle : ∀ y, ‖u y - a‖ ≤ ‖w y‖)
    (hL : HasDerivAt (fun s ↦ ∫ y in closedBall x s, ‖w y‖ ∂μ) L r) (v : E) (c : F) :
    |∫ y in closedBall x r, ⟪gradDensity μ Ω u y, HSHom.tensor v c⟫ ∂variationMeasure μ Ω u| ≤
      ‖v‖ * ‖c‖ * L := by
  obtain ⟨ρ', h1, h2⟩ := exists_between hr.2
  have h3 := tendsto_annulus_of_hasDerivAt (Ω := ⟨ball x ρ, isOpen_ball⟩) hw
    (closedBall_subset_ball h2) ⟨hr.1, h1⟩ hL
  refine le_of_tendsto_of_tendsto (tendsto_integral_radialCutoff_mul (x := x)
    (hu.integrable_gradDensity.inner_const (HSHom.tensor v c)) r).abs
      (h3.const_mul (‖v‖ * ‖c‖)) ?_
  filter_upwards [Ioo_mem_nhdsGT hr.2] with R hR
  have hp : 0 < (R - r)⁻¹ := inv_pos.2 (by linarith [hR.1])
  rw [mul_left_comm]
  refine (hu.abs_integral_radialCutoff_mul_inner_le hR.1
    ((closedBall_subset_closedBall hR.2.le).trans hρ) v a c).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
    (.of_forall fun _ ↦ norm_nonneg _) (hw.mono_set (sdiff_subset.trans
      (closedBall_subset_ball hR.2))).norm (.of_forall hle)) (by positivity)) hp.le

/-- **The flux of the gradient through a ball**: `|⟪D_v u(B_r), c⟫| ≤ |v| |c| L`, where `L` is the
derivative at `r` of `s ↦ ∫_{B_s} |u - a|`. -/
theorem MemBV.abs_setIntegral_inner_gradDensity_le (hu : MemBV μ Ω u) {ρ L : ℝ}
    (hρ : closedBall x ρ ⊆ Ω) (hr : r ∈ Ioo 0 ρ) {a : F}
    (hL : HasDerivAt (fun s ↦ ∫ y in closedBall x s, ‖u y - a‖ ∂μ) L r) (v : E) (c : F) :
    |∫ y in closedBall x r, ⟪gradDensity μ Ω u y, HSHom.tensor v c⟫ ∂variationMeasure μ Ω u| ≤
      ‖v‖ * ‖c‖ * L := by
  refine hu.abs_setIntegral_inner_gradDensity_le_of_le hρ hr (w := fun y ↦ u y - a) ?_
    (fun _ ↦ le_rfl) hL v c
  exact ((memLp_one_iff_integrable.1 hu.1).mono_measure
    (Measure.restrict_mono (ball_subset_closedBall.trans hρ) le_rfl)).sub
      (integrableOn_const measure_ball_lt_top.ne)

/-- **The flux of the gradient of a bounded function through a ball**: if `|u| ≤ M`, then
`|⟪D_v u(B_r), c⟫| ≤ |v| |c| M n ω r ^ (n - 1)`, where `ω` is the volume of the unit ball. -/
theorem MemBV.abs_setIntegral_inner_gradDensity_le_of_norm_le (hu : MemBV μ Ω u) {ρ M : ℝ}
    (hρ : closedBall x ρ ⊆ Ω) (hr : r ∈ Ioo 0 ρ) (hM : ∀ y, ‖u y‖ ≤ M) (v : E) (c : F) :
    |∫ y in closedBall x r, ⟪gradDensity μ Ω u y, HSHom.tensor v c⟫ ∂variationMeasure μ Ω u| ≤
      ‖v‖ * ‖c‖ * (M * (Module.finrank ℝ E * r ^ (Module.finrank ℝ E - 1) *
        μ.real (ball (0 : E) 1))) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  refine hu.abs_setIntegral_inner_gradDensity_le_of_le hρ hr (a := 0) (w := fun _ ↦ M)
    (integrableOn_const measure_ball_lt_top.ne)
    (fun y ↦ by simpa [abs_of_nonneg hM0] using hM y) ?_ v c
  refine (((hasDerivAt_pow (Module.finrank ℝ E) r).mul_const _).const_mul
    M).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr.1] with s hs
  rw [setIntegral_const, Real.norm_of_nonneg hM0, smul_eq_mul, mul_comm,
    Measure.addHaar_real_closedBall μ x (le_of_lt hs)]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [μ.IsAddHaarMeasure] in
/-- `∫ |Dχ| |u| ≤ (R - r)⁻¹ ∫_{B_R \ B_r} |u|` for the radial cut-off function `χ` of the radii
`r < R`. -/
private theorem setLIntegral_eNorm_fderiv_radialCutoff_mul_le {S : Set E} {R : ℝ} (hR : r < R)
    (hu : IntegrableOn u (closedBall x R \ ball x r) μ) :
    ∫⁻ y in S, ‖fderiv ℝ (radialCutoff x r R) y‖ₑ * ‖u y‖ₑ ∂μ ≤
      ENNReal.ofReal ((R - r)⁻¹ * ∫ y in closedBall x R \ ball x r, ‖u y‖ ∂μ) := by
  rw [ENNReal.ofReal_mul (inv_nonneg.2 (by linarith)), ofReal_integral_norm_eq_lintegral_eNorm hu,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator (measurableSet_closedBall.diff measurableSet_ball)]
  refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun y ↦ ?_)
  have h3 := norm_fderiv_radialCutoff_le (x := x) hR y
  by_cases hy : y ∈ closedBall x R \ ball x r
  · rw [indicator_of_mem hy] at h3 ⊢
    gcongr
    exact (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal h3)
  · rw [indicator_of_notMem hy, norm_le_zero_iff] at h3
    rw [h3, ← ofReal_norm]
    simp

/-- **Cutting by a ball**: `|D(1_{B_r} u)|(Ω) ≤ |Du|(B_r) + L`, where `L` is the derivative at `r`
of `s ↦ ∫_{B_s} |u|`. -/
theorem MemBV.variation_indicator_closedBall_le (hu : MemBV μ Ω u) {ρ L : ℝ}
    (hρ : closedBall x ρ ⊆ Ω) (hr : r ∈ Ioo 0 ρ)
    (hL : HasDerivAt (fun s ↦ ∫ y in closedBall x s, ‖u y‖ ∂μ) L r) :
    variation μ Ω ((closedBall x r).indicator u) ≤
      variationMeasure μ Ω u (closedBall x r) + ENNReal.ofReal L := by
  have hfin := hu.isFiniteMeasure_variationMeasure
  have hui := memLp_one_iff_integrable.1 hu.1
  obtain ⟨R, -, hR, hRl⟩ := exists_seq_strictAnti_tendsto' hr.2
  have hRr : Tendsto R atTop (𝓝[>] r) :=
    tendsto_nhdsWithin_iff.2 ⟨hRl, .of_forall fun n ↦ (hR n).1⟩
  have hc (n : ℕ) {ν : Measure E} : AEStronglyMeasurable (radialCutoff x r (R n)) ν :=
    (lipschitzWith_radialCutoff (hR n).1).continuous.aestronglyMeasurable
  have h1 (n : ℕ) (y : E) : ‖radialCutoff x r (R n) y‖ ≤ 1 := by
    simpa [abs_of_nonneg (radialCutoff_nonneg y)] using radialCutoff_le_one y
  have hi (n : ℕ) : IntegrableOn (fun y ↦ radialCutoff x r (R n) y • u y) Ω μ :=
    Integrable.bdd_smul hui 1 (hc n) (.of_forall (h1 n))
  have hi' : IntegrableOn ((closedBall x r).indicator u) Ω μ :=
    hui.indicator measurableSet_closedBall
  have hlim : Tendsto (fun n ↦ eLpNorm ((fun y ↦ radialCutoff x r (R n) y • u y) -
      (closedBall x r).indicator u) 1 (μ.restrict Ω)) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_zero_of_dominated (g := fun y ↦ ‖u y‖) ENNReal.one_ne_top
      (fun n ↦ ((hi n).sub hi').1) (memLp_one_iff_integrable.2 hui.norm)
      (fun n ↦ .of_forall fun y ↦ ?_) (.of_forall fun y ↦ ?_)
    · by_cases hy : y ∈ closedBall x r
      · simp [hy, radialCutoff_eq_one (hR n).1 hy]
      · simpa [hy, norm_smul] using mul_le_of_le_one_left (norm_nonneg (u y)) (h1 n y)
    · have h := (((tendsto_radialCutoff (x := x) r y).comp hRr).smul_const (u y)).sub_const
        ((closedBall x r).indicator u y)
      by_cases hy : y ∈ closedBall x r <;> simpa [hy] using h
  refine (variation_le_liminf (fun n ↦ (hi n).locallyIntegrableOn) hi'.locallyIntegrableOn
    fun K hK _ ↦ tendsto_eLpNorm_restrict_of_subset hlim hK).trans ?_
  -- the bounds from the product rule converge
  have h2 := (ENNReal.tendsto_ofReal ((tendsto_integral_radialCutoff_mul (x := x)
    (integrable_const (1 : ℝ) (μ := variationMeasure μ Ω u)) r).comp hRr)).add
      (ENNReal.tendsto_ofReal ((tendsto_annulus_of_hasDerivAt hui hρ hr hL).comp hRr))
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h2
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h2
  rw [← h2.liminf_eq]
  refine liminf_le_liminf (.of_forall fun n ↦ ?_)
  refine (hu.variation_smul_le (lipschitzWith_radialCutoff (hR n).1)).trans (add_le_add ?_ ?_)
  · rw [← ofReal_integral_norm_eq_lintegral_eNorm (.of_bound (hc n) 1 (.of_forall (h1 n)))]
    simp [abs_of_nonneg (radialCutoff_nonneg _)]
  · exact setLIntegral_eNorm_fderiv_radialCutoff_mul_le (hR n).1 (hui.mono_measure
      (Measure.restrict_mono (sdiff_subset.trans ((closedBall_subset_closedBall
        (hR n).2.le).trans hρ)) le_rfl))

end PDEResLib
