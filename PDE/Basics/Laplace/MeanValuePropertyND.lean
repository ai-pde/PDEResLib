import PDE.Background.CalculusMeasureTheory.BallBoundaryND
import PDE.Background.CalculusMeasureTheory.PolarIntegration
import PDE.Basics.LaplacianBridge
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The mean value property for harmonic functions in every dimension

This module proves the spherical and solid mean value properties for harmonic
functions on the divergence-theorem model space `EN m = WithLp 2 (EM m × ℝ)`
(Euclidean `ℝ^{m+1}`, `0 < m`), together with the sub-mean-value inequalities for
subharmonic functions and the converse (a `C²` function with the spherical mean value
property on small spheres is harmonic).

Throughout, `μHE[m]` is Mathlib's `m`-dimensional Euclidean Hausdorff measure (the surface
measure on spheres) and `laplacian = div ∘ gradient` is the Laplacian of
`GeneralizedDivergenceStandalone`; the headline theorems are also restated with Mathlib's `Δ`
through `Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib`.

Main results (`x₀ : EN m`, `O` open, `Metric.closedBall x₀ R ⊆ O`, `u ∈ C²(O)`):

* `MeanValueND.sphereMeasure_pos`, `MeanValueND.muHE_sphere_eq` — positivity and the scaling
  law `μHE[m] (sphere x₀ r) = ofReal (r ^ m) * μHE[m] (sphere 0 1)`;
* `MeanValueND.hasDerivAt_sphericalMean`, `MeanValueND.deriv_sphericalMean_eq` — the spherical
  mean `ψ(r) = ∫_{S¹} u(x₀ + rω) dσ(ω)` is differentiable with `ψ'(r) = r^{-m} ∫_{B_r} Δu`;
* `MeanValueND.mean_value_sphere`, `MeanValueND.mean_value_ball` — the mean value property
  for harmonic functions;
* `MeanValueND.subharmonic_le_sphere_average`, `MeanValueND.subharmonic_le_ball_average`,
  `MeanValueND.sphericalMean_mono_of_subharmonic` — the sub-mean-value inequalities;
* `MeanValueND.laplacian_eq_zero_of_mean_value` — the converse;
* `MeanValueND.mean_value_sphere_mathlib`, `MeanValueND.mean_value_ball_mathlib`,
  `MeanValueND.mathlibLaplacian_eq_zero_of_mean_value` — the same with Mathlib's `Δ`.
-/

namespace GeneralizedDivergenceStandalone

namespace MeanValueND

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal Pointwise

variable {m : ℕ}

/-- Spheres are measurable. -/
lemma measurableSet_sphere' (x₀ : EN m) (r : ℝ) : MeasurableSet (Metric.sphere x₀ r) :=
  Metric.isClosed_sphere.measurableSet

/-! ### The dilation `ω ↦ x₀ + r • ω` and the surface measure of spheres -/

/-- The surface measure `μHE[m] (sphere x₀ r)` of a sphere, as a real number. -/
noncomputable def sphereMeasure (x₀ : EN m) (r : ℝ) : ℝ := (μHE[m] (Metric.sphere x₀ r)).toReal

/-- Points `x₀ + t • ω` with `‖ω‖ = 1` and `|t| ≤ R` lie in the closed ball. -/
lemma add_smul_mem_closedBall (x₀ : EN m) {ω : EN m} (hω : ω ∈ Metric.sphere (0 : EN m) 1)
    {t R : ℝ} (ht : |t| ≤ R) : x₀ + t • ω ∈ Metric.closedBall x₀ R := by
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    mem_sphere_zero_iff_norm.mp hω, mul_one]
  exact ht

/-- The dilation maps the unit sphere onto `sphere x₀ r`. -/
lemma image_dil_sphere (x₀ : EN m) {r : ℝ} (hr : 0 < r) :
    (fun ω : EN m => x₀ + r • ω) '' Metric.sphere (0 : EN m) 1 = Metric.sphere x₀ r := by
  ext y
  constructor
  · rintro ⟨ω, hω, rfl⟩
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, mem_sphere_zero_iff_norm.mp hω, mul_one]
  · intro hy
    refine ⟨r⁻¹ • (y - x₀), ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
        ← dist_eq_norm, Metric.mem_sphere.mp hy, inv_mul_cancel₀ hr.ne']
    · show x₀ + r • r⁻¹ • (y - x₀) = y
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

/-- The surface measure scales like `r ^ m` under the dilation `ω ↦ x₀ + r • ω`. -/
lemma muHE_image_dil (x₀ : EN m) {r : ℝ} (hr : r ≠ 0) (S : Set (EN m)) :
    μHE[m] ((fun ω : EN m => x₀ + r • ω) '' S) = (‖r‖₊ : ℝ≥0∞) ^ m * μHE[m] S := by
  have h1 : (fun ω : EN m => x₀ + r • ω) '' S = (fun y : EN m => x₀ + y) '' (r • S) := by
    rw [← Set.image_smul, Set.image_image]
  have h2 : μHE[m] ((fun y : EN m => x₀ + y) '' (r • S)) = μHE[m] (r • S) :=
    (isometry_vadd (EN m) x₀).euclideanHausdorffMeasure_image (r • S)
  rw [h1, h2, Measure.euclideanHausdorffMeasure_smul₀ m hr, ENNReal.smul_def, smul_eq_mul,
    ENNReal.coe_pow]

/-- Surjectivity of the dilation (`r ≠ 0`). -/
lemma dil_surjective (x₀ : EN m) {r : ℝ} (hr : r ≠ 0) :
    Function.Surjective (fun ω : EN m => x₀ + r • ω) := fun y =>
  ⟨r⁻¹ • (y - x₀), by
    show x₀ + r • r⁻¹ • (y - x₀) = y
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul, add_sub_cancel]⟩

/-- The dilation is a measurable embedding (it is a homeomorphism). -/
lemma measurableEmbedding_dil (x₀ : EN m) {r : ℝ} (hr : r ≠ 0) :
    MeasurableEmbedding (fun ω : EN m => x₀ + r • ω) := by
  exact (measurableEmbedding_addLeft x₀).comp (measurableEmbedding_const_smul₀ hr)

/-- The dilation pushes `‖r‖₊ ^ m • μHE[m]` forward to `μHE[m]`. -/
lemma measurePreserving_dil (x₀ : EN m) {r : ℝ} (hr : r ≠ 0) :
    MeasurePreserving (fun ω : EN m => x₀ + r • ω)
      (((‖r‖₊ : ℝ≥0∞) ^ m) • (μHE[m] : Measure (EN m))) μHE[m] := by
  have hmeas : Measurable (fun ω : EN m => x₀ + r • ω) :=
    (measurableEmbedding_dil x₀ hr).measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.smul_apply, smul_eq_mul, ← muHE_image_dil x₀ hr,
    Set.image_preimage_eq _ (dil_surjective x₀ hr)]

/-- **Change of variables on spheres**:
`∫_{S(x₀,r)} f dσ = r^m ∫_{S(0,1)} f(x₀ + rω) dσ(ω)`. -/
theorem integral_sphere_dil (x₀ : EN m) {r : ℝ} (hr : 0 < r) (f : EN m → ℝ) :
    ∫ x in Metric.sphere x₀ r, f x ∂μHE[m]
      = r ^ m * ∫ ω in Metric.sphere (0 : EN m) 1, f (x₀ + r • ω) ∂μHE[m] := by
  rw [← image_dil_sphere x₀ hr,
    (measurePreserving_dil x₀ hr.ne').setIntegral_image_emb (measurableEmbedding_dil x₀ hr.ne') f,
    Measure.restrict_smul, integral_smul_measure, smul_eq_mul, ENNReal.toReal_pow,
    ENNReal.coe_toReal, coe_nnnorm, Real.norm_of_nonneg hr.le]

/-- **Scaling law for the surface measure of spheres**. -/
theorem muHE_sphere_eq (x₀ : EN m) {r : ℝ} (hr : 0 < r) :
    μHE[m] (Metric.sphere x₀ r) = ENNReal.ofReal (r ^ m) * μHE[m] (Metric.sphere (0 : EN m) 1) := by
  rw [← image_dil_sphere x₀ hr, muHE_image_dil x₀ hr.ne', ENNReal.ofReal_pow hr.le,
    ENNReal.ofReal_eq_coe_nnreal hr.le, Real.nnnorm_of_nonneg hr.le]

/-- `sphereMeasure x₀ r = r ^ m * sphereMeasure 0 1`. -/
theorem sphereMeasure_eq (x₀ : EN m) {r : ℝ} (hr : 0 < r) :
    sphereMeasure x₀ r = r ^ m * sphereMeasure (0 : EN m) 1 := by
  unfold sphereMeasure
  rw [muHE_sphere_eq x₀ hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le m)]

/-- Spheres have finite surface measure. -/
theorem muHE_sphere_lt_top (hm : 0 < m) (x₀ : EN m) {r : ℝ} (hr : 0 < r) :
    μHE[m] (Metric.sphere x₀ r) < ⊤ := by
  have h := measure_frontier_lt_top hm Metric.isOpen_ball Metric.isBounded_ball
    (BallND.hasC1Boundary_ball_EN x₀ hr)
  rwa [frontier_ball x₀ hr.ne'] at h

/-- Finite measure instance for `μHE[m]` restricted to a sphere. -/
theorem isFiniteMeasure_restrict_sphere (hm : 0 < m) (x₀ : EN m) {r : ℝ} (hr : 0 < r) :
    IsFiniteMeasure ((μHE[m] : Measure (EN m)).restrict (Metric.sphere x₀ r)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact muHE_sphere_lt_top hm x₀ hr

/-- A function continuous on a sphere is `μHE[m]`-integrable on it. -/
theorem integrableOn_sphere_of_continuousOn (hm : 0 < m) (x₀ : EN m) {r : ℝ} (hr : 0 < r)
    {f : EN m → ℝ} (hf : ContinuousOn f (Metric.sphere x₀ r)) :
    IntegrableOn f (Metric.sphere x₀ r) μHE[m] := by
  haveI := isFiniteMeasure_restrict_sphere hm x₀ hr
  obtain ⟨C, hC⟩ := (isCompact_sphere x₀ r).exists_bound_of_continuousOn hf
  refine (integrable_const C).mono' (hf.aestronglyMeasurable (measurableSet_sphere' x₀ r)) ?_
  exact ae_restrict_of_forall_mem (measurableSet_sphere' x₀ r) fun x hx => hC x hx

/-- The dimension of `EN m` is `m + 1`. -/
lemma finrank_EN : Module.finrank ℝ (EN m) = m + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (EM m × ℝ)).finrank_eq, Module.finrank_prod,
    finrank_euclideanSpace_fin, Module.finrank_self]

/-- `div (x ↦ x − x₀) = m + 1`. -/
lemma div_sub_const (x₀ x : EN m) : div (fun y : EN m => y - x₀) x = (m : ℝ) + 1 := by
  unfold div
  rw [fderiv_sub_const, fderiv_fun_id]
  simp only [ContinuousLinearMap.coe_id', id_eq]
  have h : ∀ i, ⟪stdOrthonormalBasis ℝ (EN m) i, stdOrthonormalBasis ℝ (EN m) i⟫ = (1 : ℝ) :=
    fun i => (stdOrthonormalBasis ℝ (EN m)).orthonormal.1 i |> fun h => by
      rw [real_inner_self_eq_norm_sq, h, one_pow]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, finrank_EN, nsmul_eq_mul,
    mul_one, Nat.cast_add, Nat.cast_one]

/-- **Surface area versus volume**: `(m+1) vol(B(x₀,r)) = r · σ(S(x₀,r))` (divergence theorem
applied to the field `x ↦ x − x₀`). -/
theorem volume_ball_eq_sphereMeasure (hm : 0 < m) (x₀ : EN m) {r : ℝ} (hr : 0 < r) :
    ((m : ℝ) + 1) * (volume (Metric.ball x₀ r)).toReal = r * sphereMeasure x₀ r := by
  have hF : ContDiffOn ℝ 1 (fun y : EN m => y - x₀) Set.univ :=
    (contDiff_id.sub contDiff_const).contDiffOn
  have h := BallND.divergence_theorem_ball_vector_field hm x₀ hr isOpen_univ (subset_univ _) hF
  have hL : ∫ x in Metric.ball x₀ r, div (fun y : EN m => y - x₀) x
      = ((m : ℝ) + 1) * (volume (Metric.ball x₀ r)).toReal := by
    rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet
      (fun x _ => div_sub_const x₀ x), setIntegral_const, measureReal_def, smul_eq_mul, mul_comm]
  have hR : ∫ x in Metric.sphere x₀ r, ⟪x - x₀, (1 / r) • (x - x₀)⟫ ∂μHE[m]
      = r * sphereMeasure x₀ r := by
    have hint : EqOn (fun x : EN m => ⟪x - x₀, (1 / r) • (x - x₀)⟫) (fun _ => r)
        (Metric.sphere x₀ r) := by
      intro x hx
      have hx' : ‖x - x₀‖ = r := by rw [← dist_eq_norm]; exact Metric.mem_sphere.mp hx
      show ⟪x - x₀, (1 / r) • (x - x₀)⟫ = r
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hx']
      field_simp
    rw [setIntegral_congr_fun (measurableSet_sphere' x₀ r) hint, setIntegral_const,
      measureReal_def, smul_eq_mul, mul_comm]
    rfl
  rw [← hL, h, hR]

/-- **Positivity of the surface measure of spheres**. -/
theorem sphereMeasure_pos (hm : 0 < m) (x₀ : EN m) {r : ℝ} (hr : 0 < r) :
    0 < sphereMeasure x₀ r := by
  have hvol : 0 < (volume (Metric.ball x₀ r)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne
  have h := volume_ball_eq_sphereMeasure hm x₀ hr
  have hpos : 0 < r * sphereMeasure x₀ r := by
    rw [← h]; positivity
  exact (pos_iff_pos_of_mul_pos hpos).mp hr

/-- The unit-sphere measure is positive. -/
theorem sphereMeasure_unit_pos (hm : 0 < m) : 0 < sphereMeasure (0 : EN m) 1 :=
  sphereMeasure_pos hm 0 one_pos

/-- A closed ball inside an open set can be slightly enlarged. -/
lemma exists_closedBall_subset {O : Set (EN m)} (hO : IsOpen O) {x₀ : EN m} {R : ℝ}
    (hR : 0 ≤ R) (hO' : Metric.closedBall x₀ R ⊆ O) :
    ∃ R' : ℝ, R < R' ∧ Metric.closedBall x₀ R' ⊆ O := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall x₀ R).exists_cthickening_subset_open hO hO'
  refine ⟨δ + R, by linarith, ?_⟩
  rw [← cthickening_closedBall hδ.le hR x₀]
  exact hsub

/-! ### The spherical mean and its derivative -/

/-- The spherical mean `ψ(r) = ∫_{S(0,1)} u(x₀ + r ω) dσ(ω)` (unnormalized). -/
noncomputable def sphericalMean (u : EN m → ℝ) (x₀ : EN m) (r : ℝ) : ℝ :=
  ∫ ω in Metric.sphere (0 : EN m) 1, u (x₀ + r • ω) ∂μHE[m]

/-- `∫_{S(x₀,r)} u dσ = r^m ψ(r)`. -/
theorem integral_sphere_eq_sphericalMean (u : EN m → ℝ) (x₀ : EN m) {r : ℝ} (hr : 0 < r) :
    ∫ x in Metric.sphere x₀ r, u x ∂μHE[m] = r ^ m * sphericalMean u x₀ r :=
  integral_sphere_dil x₀ hr u

/-- `ψ(0) = u(x₀) σ(S(0,1))`. -/
theorem sphericalMean_zero (u : EN m → ℝ) (x₀ : EN m) :
    sphericalMean u x₀ 0 = u x₀ * sphereMeasure (0 : EN m) 1 := by
  unfold sphericalMean sphereMeasure
  simp only [zero_smul, add_zero]
  rw [setIntegral_const, measureReal_def, smul_eq_mul, mul_comm]

/-- **Differentiation of the spherical mean under the integral sign**: for `|r| < R`,
`ψ'(r) = ∫_{S(0,1)} Du(x₀ + rω)·ω dσ(ω)`. -/
theorem hasDerivAt_sphericalMean (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O) {x₀ : EN m}
    {R : ℝ} (hO' : Metric.closedBall x₀ R ⊆ O) {u : EN m → ℝ} (hu : ContDiffOn ℝ 1 u O)
    {r : ℝ} (hr : |r| < R) :
    HasDerivAt (sphericalMean u x₀)
      (∫ ω in Metric.sphere (0 : EN m) 1, fderiv ℝ u (x₀ + r • ω) ω ∂μHE[m]) r := by
  haveI := isFiniteMeasure_restrict_sphere hm (0 : EN m) one_pos
  obtain ⟨hr1, hr2⟩ := abs_lt.mp hr
  have hmem : ∀ t ∈ Ioo (-R) R, ∀ ω ∈ Metric.sphere (0 : EN m) 1, x₀ + t • ω ∈ O :=
    fun t ht ω hω => hO' (add_smul_mem_closedBall x₀ hω (abs_lt.mpr ht).le)
  have hcont_u : ContinuousOn u O := hu.continuousOn
  have hfd : ContinuousOn (fderiv ℝ u) O := hu.continuousOn_fderiv_of_isOpen hO le_rfl
  have hφ : ∀ t : ℝ, Continuous (fun ω : EN m => x₀ + t • ω) := fun t =>
    continuous_const.add (continuous_id.const_smul t)
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn (hfd.mono hO')
  have hs : Ioo (-R) R ∈ 𝓝 r := Ioo_mem_nhds hr1 hr2
  have hF_meas : ∀ᶠ t in 𝓝 r, AEStronglyMeasurable (fun ω : EN m => u (x₀ + t • ω))
      ((μHE[m] : Measure (EN m)).restrict (Metric.sphere (0 : EN m) 1)) := by
    filter_upwards [hs] with t ht
    exact (hcont_u.comp (hφ t).continuousOn (fun ω hω => hmem t ht ω hω)).aestronglyMeasurable
      (measurableSet_sphere' 0 1)
  have hF_int : Integrable (fun ω : EN m => u (x₀ + r • ω))
      ((μHE[m] : Measure (EN m)).restrict (Metric.sphere (0 : EN m) 1)) :=
    integrableOn_sphere_of_continuousOn hm 0 one_pos
      (hcont_u.comp (hφ r).continuousOn (fun ω hω => hmem r ⟨hr1, hr2⟩ ω hω))
  have hF'_meas : AEStronglyMeasurable (fun ω : EN m => fderiv ℝ u (x₀ + r • ω) ω)
      ((μHE[m] : Measure (EN m)).restrict (Metric.sphere (0 : EN m) 1)) := by
    have : ContinuousOn (fun ω : EN m => fderiv ℝ u (x₀ + r • ω) ω)
        (Metric.sphere (0 : EN m) 1) :=
      (hfd.comp (hφ r).continuousOn (fun ω hω => hmem r ⟨hr1, hr2⟩ ω hω)).clm_apply
        continuousOn_id
    exact this.aestronglyMeasurable (measurableSet_sphere' 0 1)
  have h_bound : ∀ᵐ ω ∂((μHE[m] : Measure (EN m)).restrict (Metric.sphere (0 : EN m) 1)),
      ∀ t ∈ Ioo (-R) R, ‖fderiv ℝ u (x₀ + t • ω) ω‖ ≤ C := by
    refine ae_restrict_of_forall_mem (measurableSet_sphere' 0 1) fun ω hω t ht => ?_
    calc ‖fderiv ℝ u (x₀ + t • ω) ω‖
        ≤ ‖fderiv ℝ u (x₀ + t • ω)‖ * ‖ω‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ u (x₀ + t • ω)‖ := by rw [mem_sphere_zero_iff_norm.mp hω, mul_one]
      _ ≤ C := hC _ (add_smul_mem_closedBall x₀ hω (abs_lt.mpr ht).le)
  have h_diff : ∀ᵐ ω ∂((μHE[m] : Measure (EN m)).restrict (Metric.sphere (0 : EN m) 1)),
      ∀ t ∈ Ioo (-R) R,
        HasDerivAt (fun t' : ℝ => u (x₀ + t' • ω)) (fderiv ℝ u (x₀ + t • ω) ω) t := by
    refine ae_restrict_of_forall_mem (measurableSet_sphere' 0 1) fun ω hω t ht => ?_
    have hdiff : DifferentiableAt ℝ u (x₀ + t • ω) :=
      differentiableAt_of_contDiffOn hO hu (hmem t ht ω hω)
    have hlin : HasDerivAt (fun t' : ℝ => x₀ + t' • ω) ((1 : ℝ) • ω) t :=
      ((hasDerivAt_id t).smul_const ω).const_add x₀
    rw [one_smul] at hlin
    exact hdiff.hasFDerivAt.comp_hasDerivAt t hlin
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas h_bound
    (integrable_const C) h_diff
  exact key.2

/-- **The derivative of the spherical mean is the mean of the Laplacian**: for `0 < r ≤ R`,
`∫_{S(0,1)} Du(x₀ + rω)·ω dσ(ω) = r^{-m} ∫_{B(x₀,r)} Δu`. -/
theorem deriv_sphericalMean_eq (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O) {x₀ : EN m}
    {R : ℝ} (hO' : Metric.closedBall x₀ R ⊆ O) {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O)
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ∫ ω in Metric.sphere (0 : EN m) 1, fderiv ℝ u (x₀ + r • ω) ω ∂μHE[m]
      = (r ^ m)⁻¹ * ∫ x in Metric.ball x₀ r, laplacian u x := by
  have hO'' : Metric.closedBall x₀ r ⊆ O := (Metric.closedBall_subset_closedBall hrR).trans hO'
  have hflux := BallND.integral_laplacian_ball_eq_flux hm x₀ hr hO hO'' hu
  rw [integral_sphere_dil x₀ hr] at hflux
  have hint : ∀ ω : EN m, ⟪gradient u (x₀ + r • ω), (1 / r) • (x₀ + r • ω - x₀)⟫
      = fderiv ℝ u (x₀ + r • ω) ω := by
    intro ω
    rw [add_sub_cancel_left, smul_smul, one_div_mul_cancel hr.ne', one_smul, inner_gradient_apply]
  simp only [hint] at hflux
  rw [hflux, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m hr.ne'), one_mul]

/-- Continuity of the spherical mean on `[0, R)` when `closedBall x₀ R ⊆ O`. -/
theorem continuousOn_sphericalMean (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O) {x₀ : EN m}
    {R : ℝ} (hO' : Metric.closedBall x₀ R ⊆ O) {u : EN m → ℝ} (hu : ContDiffOn ℝ 1 u O)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b < R) :
    ContinuousOn (sphericalMean u x₀) (Icc a b) := by
  intro t ht
  have h := hasDerivAt_sphericalMean hm hO hO' hu (r := t)
    (by rw [abs_of_nonneg (ha.trans ht.1)]; exact lt_of_le_of_lt ht.2 hb)
  exact h.continuousAt.continuousWithinAt

/-- The Laplacian of a `C²` function is continuous on `O`. -/
theorem continuousOn_laplacian {O : Set (EN m)} (hO : IsOpen O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) : ContinuousOn (laplacian u) O :=
  continuousOn_div hO (contDiffOn_gradient hO hu)

/-- The Laplacian of a `C²` function is integrable on balls inside `O`. -/
theorem integrableOn_laplacian_ball {O : Set (EN m)} (hO : IsOpen O) {x₀ : EN m}
    {r : ℝ} (hr : 0 < r) (hO' : Metric.closedBall x₀ r ⊆ O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) : IntegrableOn (laplacian u) (Metric.ball x₀ r) volume := by
  refine integrableOn_of_continuousOn Metric.isBounded_ball ?_ (continuousOn_laplacian hO hu)
  rw [closure_ball x₀ hr.ne']
  exact hO'

/-! ### The mean value property -/

/-- **Spherical mean value property**, unnormalized form: `ψ(r) = u(x₀) σ(S(0,1))`. -/
theorem sphericalMean_eq_of_harmonic (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O) {x₀ : EN m}
    {R : ℝ} (hO' : Metric.closedBall x₀ R ⊆ O) {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ x ∈ O, laplacian u x = 0) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    sphericalMean u x₀ r = u x₀ * sphereMeasure (0 : EN m) 1 := by
  obtain ⟨R', hRR', hO''⟩ := exists_closedBall_subset hO (hr.trans_le hrR).le hO'
  have hu1 : ContDiffOn ℝ 1 u O := hu.of_le (by norm_num)
  have hderiv : ∀ t ∈ Ioo 0 r, HasDerivAt (sphericalMean u x₀) ((fun _ => (0 : ℝ)) t) t := by
    intro t ht
    have h1 := hasDerivAt_sphericalMean hm hO hO'' hu1 (r := t)
      (by rw [abs_of_pos ht.1]; linarith [ht.2])
    have h2 := deriv_sphericalMean_eq hm hO hO'' hu ht.1 (by linarith [ht.2])
    have h3 : ∫ x in Metric.ball x₀ t, laplacian u x = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => hharm x ?_
      exact hO' (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith [ht.2])) hx)
    rw [h2, h3, mul_zero] at h1
    exact h1
  have hcont : ContinuousOn (sphericalMean u x₀) (Icc 0 r) :=
    continuousOn_sphericalMean hm hO hO'' hu1 le_rfl (hrR.trans_lt hRR')
  obtain ⟨c, -, hc'⟩ := exists_hasDerivAt_eq_slope (sphericalMean u x₀) (fun _ => (0 : ℝ)) hr
    hcont hderiv
  rw [sub_zero, eq_comm, div_eq_iff hr.ne', zero_mul, sub_eq_zero] at hc'
  rw [hc', sphericalMean_zero]

/-- **Spherical mean value property for harmonic functions** in every dimension:
`u(x₀) = (1/σ(S(x₀,r))) ∫_{S(x₀,r)} u dσ`. -/
theorem mean_value_sphere (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O) {x₀ : EN m}
    {R : ℝ} (hO' : Metric.closedBall x₀ R ⊆ O) {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ x ∈ O, laplacian u x = 0) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    u x₀ = (1 / sphereMeasure x₀ r) * ∫ x in Metric.sphere x₀ r, u x ∂μHE[m] := by
  have hS1 : sphereMeasure (0 : EN m) 1 ≠ 0 := (sphereMeasure_unit_pos hm).ne'
  have hrm : r ^ m ≠ 0 := pow_ne_zero m hr.ne'
  rw [integral_sphere_eq_sphericalMean u x₀ hr, sphericalMean_eq_of_harmonic hm hO hO' hu hharm hr hrR,
    sphereMeasure_eq x₀ hr]
  field_simp

/-- **Polar integration on a ball centred at `x₀`**:
`∫_{B(x₀,r)} f = ∫_0^r (∫_{S(x₀,ρ)} f dσ) dρ` for `f` continuous on the closed ball. -/
theorem integral_ball_eq_polar (hm : 0 < m) (x₀ : EN m) {r : ℝ} (hr : 0 < r) {f : EN m → ℝ}
    (hf : ContinuousOn f (Metric.closedBall x₀ r)) :
    ∫ x in Metric.ball x₀ r, f x
      = ∫ ρ in Set.Ioo 0 r, ∫ x in Metric.sphere x₀ ρ, f x ∂μHE[m] := by
  have himg : (fun y : EN m => x₀ + y) '' Metric.ball (0 : EN m) r = Metric.ball x₀ r := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      rwa [Metric.mem_ball, dist_zero_right] at hz
    · intro hy
      refine ⟨y - x₀, ?_, add_sub_cancel x₀ y⟩
      rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
      exact hy
  have h1 : ∫ x in Metric.ball x₀ r, f x = ∫ y in Metric.ball (0 : EN m) r, f (x₀ + y) := by
    rw [← himg]
    exact (measurePreserving_add_left volume x₀).setIntegral_image_emb
      (measurableEmbedding_addLeft x₀) f _
  have hcont : ContinuousOn (fun y : EN m => f (x₀ + y)) (Metric.closedBall (0 : EN m) r) := by
    refine hf.comp (continuous_const.add continuous_id).continuousOn fun y hy => ?_
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    rwa [Metric.mem_closedBall, dist_zero_right] at hy
  have h2 : IntegrableOn (fun y : EN m => f (x₀ + y)) (Metric.ball (0 : EN m) r) :=
    (hcont.integrableOn_compact (isCompact_closedBall 0 r)).mono_set Metric.ball_subset_closedBall
  rw [h1, integral_ball_polar_EN m r hr hm _ h2]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ => ?_
  show ∫ y in Metric.sphere (0 : EN m) ρ, f (x₀ + y) ∂μHE[m]
    = ∫ x in Metric.sphere x₀ ρ, f x ∂μHE[m]
  rw [integral_sphere_dil x₀ hρ.1 f, integral_sphere_dil (0 : EN m) hρ.1 (fun y => f (x₀ + y))]
  simp only [zero_add]

/-- `∫_{B(x₀,r)} (u − c) = ∫_{B(x₀,r)} u − c · vol(B(x₀,r))`. -/
theorem integral_ball_sub_const (x₀ : EN m) {r : ℝ} {u : EN m → ℝ}
    (hu : ContinuousOn u (Metric.closedBall x₀ r)) (c : ℝ) :
    ∫ x in Metric.ball x₀ r, (u x - c)
      = (∫ x in Metric.ball x₀ r, u x) - c * (volume (Metric.ball x₀ r)).toReal := by
  have hint : IntegrableOn u (Metric.ball x₀ r) volume :=
    (hu.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set Metric.ball_subset_closedBall
  rw [integral_sub hint (integrableOn_const measure_ball_lt_top.ne), setIntegral_const,
    measureReal_def, smul_eq_mul, mul_comm]

/-- `∫_{S(x₀,ρ)} (u − c) dσ = ∫_{S(x₀,ρ)} u dσ − c · σ(S(x₀,ρ))`. -/
theorem integral_sphere_sub_const (hm : 0 < m) (x₀ : EN m) {ρ : ℝ} (hρ : 0 < ρ) {u : EN m → ℝ}
    (hu : ContinuousOn u (Metric.sphere x₀ ρ)) (c : ℝ) :
    ∫ x in Metric.sphere x₀ ρ, (u x - c) ∂μHE[m]
      = (∫ x in Metric.sphere x₀ ρ, u x ∂μHE[m]) - c * sphereMeasure x₀ ρ := by
  rw [integral_sub (integrableOn_sphere_of_continuousOn hm x₀ hρ hu)
    (integrableOn_const (muHE_sphere_lt_top hm x₀ hρ).ne), setIntegral_const, measureReal_def,
    smul_eq_mul, mul_comm]
  rfl

/-- **Solid mean value property for harmonic functions**:
`u(x₀) = (1/vol(B(x₀,r))) ∫_{B(x₀,r)} u`. -/
theorem mean_value_ball (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O) {x₀ : EN m}
    {R : ℝ} (hO' : Metric.closedBall x₀ R ⊆ O) {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ x ∈ O, laplacian u x = 0) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    u x₀ = (1 / (volume (Metric.ball x₀ r)).toReal) * ∫ x in Metric.ball x₀ r, u x := by
  have hO'' : Metric.closedBall x₀ r ⊆ O := (Metric.closedBall_subset_closedBall hrR).trans hO'
  have hcont : ContinuousOn u (Metric.closedBall x₀ r) := hu.continuousOn.mono hO''
  have hvol : 0 < (volume (Metric.ball x₀ r)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne
  have h1 : ∫ x in Metric.ball x₀ r, (u x - u x₀) = 0 := by
    rw [integral_ball_eq_polar hm x₀ hr (f := fun x => u x - u x₀) (hcont.sub continuousOn_const)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun ρ hρ => ?_
    have hρR : ρ ≤ R := hρ.2.le.trans hrR
    have hS : 0 < sphereMeasure x₀ ρ := sphereMeasure_pos hm x₀ hρ.1
    rw [integral_sphere_sub_const hm x₀ hρ.1
      (hcont.mono (Metric.sphere_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hρ.2.le))),
      mean_value_sphere hm hO hO' hu hharm hρ.1 hρR]
    field_simp
    ring
  rw [integral_ball_sub_const x₀ hcont] at h1
  have h2 : ∫ x in Metric.ball x₀ r, u x = u x₀ * (volume (Metric.ball x₀ r)).toReal := by
    linarith
  rw [h2]
  field_simp

/-! ### Subharmonic functions -/

/-- **Monotonicity of spherical means of subharmonic functions**: `ψ` is nondecreasing on
`[0, R]`. -/
theorem sphericalMean_mono_of_subharmonic (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O)
    {x₀ : EN m} {R : ℝ} (hO' : Metric.closedBall x₀ R ⊆ O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hsub : ∀ x ∈ O, 0 ≤ laplacian u x) {r₁ r₂ : ℝ}
    (h₁ : 0 ≤ r₁) (h₁₂ : r₁ ≤ r₂) (h₂ : r₂ ≤ R) :
    sphericalMean u x₀ r₁ ≤ sphericalMean u x₀ r₂ := by
  obtain ⟨R', hRR', hO''⟩ := exists_closedBall_subset hO (h₁.trans (h₁₂.trans h₂)) hO'
  have hu1 : ContDiffOn ℝ 1 u O := hu.of_le (by norm_num)
  rcases h₁₂.eq_or_lt with heq | hlt
  · rw [heq]
  have hcont : ContinuousOn (sphericalMean u x₀) (Icc r₁ r₂) :=
    continuousOn_sphericalMean hm hO hO'' hu1 h₁ (h₂.trans_lt hRR')
  have hderiv : ∀ t ∈ Ioo r₁ r₂, HasDerivAt (sphericalMean u x₀)
      ((fun t => (t ^ m)⁻¹ * ∫ x in Metric.ball x₀ t, laplacian u x) t) t := by
    intro t ht
    have h1 := hasDerivAt_sphericalMean hm hO hO'' hu1 (r := t)
      (by rw [abs_of_pos (h₁.trans_lt ht.1)]; linarith [ht.2])
    rwa [deriv_sphericalMean_eq hm hO hO'' hu (h₁.trans_lt ht.1) (by linarith [ht.2])] at h1
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (sphericalMean u x₀) _ hlt hcont hderiv
  have hpos : 0 ≤ (c ^ m)⁻¹ * ∫ x in Metric.ball x₀ c, laplacian u x := by
    refine mul_nonneg (inv_nonneg.mpr (pow_nonneg (h₁.trans hc.1.le) m))
      (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x hx => hsub x ?_)
    exact hO' (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [hc.2])) hx)
  rw [hc', le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hpos
  linarith

/-- **Sub-mean-value inequality on spheres** for subharmonic functions. -/
theorem subharmonic_le_sphere_average (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O)
    {x₀ : EN m} {R : ℝ} (hO' : Metric.closedBall x₀ R ⊆ O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hsub : ∀ x ∈ O, 0 ≤ laplacian u x) {r : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) :
    u x₀ ≤ (1 / sphereMeasure x₀ r) * ∫ x in Metric.sphere x₀ r, u x ∂μHE[m] := by
  have hS1 : 0 < sphereMeasure (0 : EN m) 1 := sphereMeasure_unit_pos hm
  have hmono := sphericalMean_mono_of_subharmonic hm hO hO' hu hsub le_rfl hr.le hrR
  rw [sphericalMean_zero] at hmono
  rw [integral_sphere_eq_sphericalMean u x₀ hr, sphereMeasure_eq x₀ hr]
  have hrm : 0 < r ^ m := pow_pos hr m
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (mul_pos hrm hS1)]
  calc u x₀ * (r ^ m * sphereMeasure (0 : EN m) 1)
      = r ^ m * (u x₀ * sphereMeasure (0 : EN m) 1) := by ring
    _ ≤ r ^ m * sphericalMean u x₀ r := mul_le_mul_of_nonneg_left hmono hrm.le

/-- **Sub-mean-value inequality on balls** for subharmonic functions. -/
theorem subharmonic_le_ball_average (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O)
    {x₀ : EN m} {R : ℝ} (hO' : Metric.closedBall x₀ R ⊆ O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hsub : ∀ x ∈ O, 0 ≤ laplacian u x) {r : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) :
    u x₀ ≤ (1 / (volume (Metric.ball x₀ r)).toReal) * ∫ x in Metric.ball x₀ r, u x := by
  have hO'' : Metric.closedBall x₀ r ⊆ O := (Metric.closedBall_subset_closedBall hrR).trans hO'
  have hcont : ContinuousOn u (Metric.closedBall x₀ r) := hu.continuousOn.mono hO''
  have hvol : 0 < (volume (Metric.ball x₀ r)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne
  have h1 : 0 ≤ ∫ x in Metric.ball x₀ r, (u x - u x₀) := by
    rw [integral_ball_eq_polar hm x₀ hr (f := fun x => u x - u x₀) (hcont.sub continuousOn_const)]
    refine setIntegral_nonneg measurableSet_Ioo fun ρ hρ => ?_
    have hρR : ρ ≤ R := hρ.2.le.trans hrR
    have hS : 0 < sphereMeasure x₀ ρ := sphereMeasure_pos hm x₀ hρ.1
    rw [integral_sphere_sub_const hm x₀ hρ.1
      (hcont.mono (Metric.sphere_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hρ.2.le)))]
    have hle := subharmonic_le_sphere_average hm hO hO' hu hsub hρ.1 hρR
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hS] at hle
    linarith
  rw [integral_ball_sub_const x₀ hcont] at h1
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hvol]
  linarith

/-! ### The converse: the mean value property forces harmonicity -/

/-- If the spherical mean value property holds at radius `r`, then `ψ(r) = ψ(0)`. -/
theorem sphericalMean_eq_zero_of_mean_value (hm : 0 < m) {u : EN m → ℝ} {x₀ : EN m} {r : ℝ}
    (hr : 0 < r)
    (hmv : u x₀ = (1 / sphereMeasure x₀ r) * ∫ y in Metric.sphere x₀ r, u y ∂μHE[m]) :
    sphericalMean u x₀ r = sphericalMean u x₀ 0 := by
  have hS1 : sphereMeasure (0 : EN m) 1 ≠ 0 := (sphereMeasure_unit_pos hm).ne'
  have hrm : r ^ m ≠ 0 := pow_ne_zero m hr.ne'
  rw [integral_sphere_eq_sphericalMean u x₀ hr, sphereMeasure_eq x₀ hr] at hmv
  rw [sphericalMean_zero, hmv]
  field_simp

/-- **Converse of the mean value property**: a `C²` function with the spherical mean value
property on all small spheres around every point of `O` is harmonic on `O`. -/
theorem laplacian_eq_zero_of_mean_value (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O)
    {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hmv : ∀ x ∈ O, ∃ ε > 0, ∀ r, 0 < r → r < ε →
      u x = (1 / sphereMeasure x r) * ∫ y in Metric.sphere x r, u y ∂μHE[m]) :
    ∀ x ∈ O, laplacian u x = 0 := by
  intro x hx
  by_contra hne
  obtain ⟨ε, hε, hmvx⟩ := hmv x hx
  have hu1 : ContDiffOn ℝ 1 u O := hu.of_le (by norm_num)
  have hlap : ContinuousOn (laplacian u) O := continuousOn_laplacian hO hu
  -- the Laplacian keeps a definite sign near `x`
  have hnear : ∀ᶠ y in 𝓝 x, |laplacian u y - laplacian u x| < |laplacian u x| / 2 := by
    have hc : ContinuousAt (laplacian u) x := hlap.continuousAt (hO.mem_nhds hx)
    have h0 : 0 < |laplacian u x| / 2 := by positivity
    have := Metric.tendsto_nhds.mp hc _ h0
    filter_upwards [this] with y hy
    rwa [Real.dist_eq] at hy
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨ε₁, hε₁, hε₁'⟩ := Metric.isOpen_iff.mp hO x hx
  -- a common small radius
  set R : ℝ := min (min δ ε₁) ε / 2 with hR_def
  have hR : 0 < R := by positivity
  have hRδ : R < δ := by
    have : min (min δ ε₁) ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hRε₁ : R < ε₁ := by
    have : min (min δ ε₁) ε ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hRε : R < ε := by
    have : min (min δ ε₁) ε ≤ ε := min_le_right _ _
    linarith
  have hO' : Metric.closedBall x R ⊆ O :=
    (Metric.closedBall_subset_ball hRε₁).trans hε₁'
  obtain ⟨R', hRR', hO''⟩ := exists_closedBall_subset hO hR.le hO'
  -- the mean value theorem gives a radius where the derivative vanishes
  have hcont : ContinuousOn (sphericalMean u x) (Icc 0 R) :=
    continuousOn_sphericalMean hm hO hO'' hu1 le_rfl hRR'
  have hderiv : ∀ t ∈ Ioo 0 R, HasDerivAt (sphericalMean u x)
      ((fun t => (t ^ m)⁻¹ * ∫ y in Metric.ball x t, laplacian u y) t) t := by
    intro t ht
    have h1 := hasDerivAt_sphericalMean hm hO hO'' hu1 (r := t)
      (by rw [abs_of_pos ht.1]; linarith [ht.2])
    rwa [deriv_sphericalMean_eq hm hO hO'' hu ht.1 (by linarith [ht.2])] at h1
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (sphericalMean u x) _ hR hcont hderiv
  rw [sphericalMean_eq_zero_of_mean_value hm hR (hmvx R hR hRε), sub_self, zero_div] at hc'
  have hint0 : ∫ y in Metric.ball x c, laplacian u y = 0 := by
    have hcm : (c ^ m)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero m hc.1.ne')
    exact (mul_eq_zero.mp hc').resolve_left hcm
  -- but the Laplacian has a definite sign on `ball x c`
  have hOc : Metric.closedBall x c ⊆ O :=
    (Metric.closedBall_subset_closedBall hc.2.le).trans hO'
  have hint : IntegrableOn (laplacian u) (Metric.ball x c) volume :=
    integrableOn_laplacian_ball hO hc.1 hOc hu
  have hvol : 0 < (volume (Metric.ball x c)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x hc.1).ne' measure_ball_lt_top.ne
  have hsign : ∀ y ∈ Metric.ball x c, |laplacian u y - laplacian u x| < |laplacian u x| / 2 := by
    intro y hy
    exact hδ' (lt_trans (Metric.mem_ball.mp hy) (hc.2.trans hRδ))
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- `Δu ≤ Δu(x)/2 < 0` on the ball
    have hle : ∀ y ∈ Metric.ball x c, laplacian u y ≤ laplacian u x / 2 := by
      intro y hy
      have h := (abs_lt.mp (hsign y hy)).2
      rw [abs_of_neg hneg] at h
      linarith
    have := setIntegral_mono_on hint (integrableOn_const measure_ball_lt_top.ne)
      Metric.isOpen_ball.measurableSet hle
    rw [hint0, setIntegral_const, measureReal_def, smul_eq_mul] at this
    have : 0 < (volume (Metric.ball x c)).toReal * (-(laplacian u x / 2)) := by
      apply mul_pos hvol; linarith
    linarith
  · -- `Δu ≥ Δu(x)/2 > 0` on the ball
    have hle : ∀ y ∈ Metric.ball x c, laplacian u x / 2 ≤ laplacian u y := by
      intro y hy
      have h := (abs_lt.mp (hsign y hy)).1
      rw [abs_of_pos hpos] at h
      linarith
    have := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint
      Metric.isOpen_ball.measurableSet hle
    rw [hint0, setIntegral_const, measureReal_def, smul_eq_mul] at this
    have : 0 < (volume (Metric.ball x c)).toReal * (laplacian u x / 2) := by
      apply mul_pos hvol; linarith
    linarith

/-! ### Restatements with Mathlib's Laplacian `Δ` -/

section MathlibLaplacian

open InnerProductSpace
open scoped Laplacian

/-- Spherical mean value property, with Mathlib's `Δ`. -/
theorem mean_value_sphere_mathlib (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O) {x₀ : EN m}
    {R : ℝ} (hO' : Metric.closedBall x₀ R ⊆ O) {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ x ∈ O, Δ u x = 0) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    u x₀ = (1 / sphereMeasure x₀ r) * ∫ x in Metric.sphere x₀ r, u x ∂μHE[m] :=
  mean_value_sphere hm hO hO' hu
    (fun x hx => (Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib u x).trans
      (hharm x hx)) hr hrR

/-- Solid mean value property, with Mathlib's `Δ`. -/
theorem mean_value_ball_mathlib (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O) {x₀ : EN m}
    {R : ℝ} (hO' : Metric.closedBall x₀ R ⊆ O) {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ x ∈ O, Δ u x = 0) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    u x₀ = (1 / (volume (Metric.ball x₀ r)).toReal) * ∫ x in Metric.ball x₀ r, u x :=
  mean_value_ball hm hO hO' hu
    (fun x hx => (Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib u x).trans
      (hharm x hx)) hr hrR

/-- Sub-mean-value inequality on spheres, with Mathlib's `Δ`. -/
theorem subharmonic_le_sphere_average_mathlib (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O)
    {x₀ : EN m} {R : ℝ} (hO' : Metric.closedBall x₀ R ⊆ O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hsub : ∀ x ∈ O, 0 ≤ Δ u x) {r : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) :
    u x₀ ≤ (1 / sphereMeasure x₀ r) * ∫ x in Metric.sphere x₀ r, u x ∂μHE[m] :=
  subharmonic_le_sphere_average hm hO hO' hu
    (fun x hx => (Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib u x).symm ▸
      hsub x hx) hr hrR

/-- Sub-mean-value inequality on balls, with Mathlib's `Δ`. -/
theorem subharmonic_le_ball_average_mathlib (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O)
    {x₀ : EN m} {R : ℝ} (hO' : Metric.closedBall x₀ R ⊆ O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hsub : ∀ x ∈ O, 0 ≤ Δ u x) {r : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) :
    u x₀ ≤ (1 / (volume (Metric.ball x₀ r)).toReal) * ∫ x in Metric.ball x₀ r, u x :=
  subharmonic_le_ball_average hm hO hO' hu
    (fun x hx => (Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib u x).symm ▸
      hsub x hx) hr hrR

/-- Converse of the mean value property, with Mathlib's `Δ`. -/
theorem mathlibLaplacian_eq_zero_of_mean_value (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O)
    {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hmv : ∀ x ∈ O, ∃ ε > 0, ∀ r, 0 < r → r < ε →
      u x = (1 / sphereMeasure x r) * ∫ y in Metric.sphere x r, u y ∂μHE[m]) :
    ∀ x ∈ O, Δ u x = 0 := fun x hx =>
  (Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib u x).symm.trans
    (laplacian_eq_zero_of_mean_value hm hO hu hmv x hx)

end MathlibLaplacian

end MeanValueND

end GeneralizedDivergenceStandalone
