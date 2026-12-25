/-
# Spherical projection integrals

Reusable infrastructure for integrals over the unit sphere in
`E = EuclideanSpace ℝ (Fin 3)` with respect to the Hausdorff surface measure
`surfaceArea`.

Main results:

* **Target A (parametric smoothness).** For `f : ℝ → ℝ` with `ContDiff ℝ m f`,
  the map `(x, t) ↦ ∫ ω in sphere 0 1, f (t + ⟪ω, x⟫) ∂surfaceArea` is
  `ContDiff ℝ m` jointly in `(x, t)`.  This is the analytic engine behind
  spherical means (Kirchhoff's formula).

The proof is by induction on `m`, differentiating under the integral sign with
`hasFDerivAt_integral_of_dominated_of_fderiv_le`.  To make the induction close,
the statement is generalized to integrands of the form
`ω ↦ f (slopeCLM ω p) • c ω` with values in an arbitrary complete normed space,
where `slopeCLM ω : E × ℝ →L[ℝ] ℝ` is the affine-slope functional
`(v, s) ↦ s + ⟪ω, v⟫`.
-/
import PDE.Background.CalculusMeasureTheory.SphereSurfaceMeasure
import PDE.Background.CalculusMeasureTheory.PolarIntegration
import Mathlib.Analysis.Calculus.ParametricIntegral

open Real Set MeasureTheory Metric Filter Function InnerProductSpace
open scoped Topology
open RealInnerProductSpace

namespace SphereIntegral

/-- The affine-slope continuous linear functional `(v, s) ↦ s + ⟪ω, v⟫` on `E × ℝ`.
For `p = (x, t)` we have `slopeCLM ω p = t + ⟪ω, x⟫`, the argument appearing in
spherical-mean integrands. -/
noncomputable def slopeCLM (ω : E) : (E × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ E ℝ + (innerSL ℝ ω).comp (ContinuousLinearMap.fst ℝ E ℝ)

@[simp] lemma slopeCLM_apply (ω : E) (p : E × ℝ) : slopeCLM ω p = p.2 + ⟪ω, p.1⟫ := rfl

/-- `slopeCLM` depends continuously on the direction `ω`. -/
lemma continuous_slopeCLM : Continuous fun ω : E => slopeCLM ω := by
  unfold slopeCLM
  exact continuous_const.add
    (((ContinuousLinearMap.compL ℝ (E × ℝ) E ℝ).flip (ContinuousLinearMap.fst ℝ E ℝ)).continuous.comp
      (innerSL ℝ).continuous)

/-- Operator norm bound for the affine-slope functional. -/
lemma norm_slopeCLM_le (ω : E) : ‖slopeCLM ω‖ ≤ 1 + ‖ω‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  calc ‖slopeCLM ω p‖ = ‖p.2 + ⟪ω, p.1⟫‖ := rfl
    _ ≤ ‖p.2‖ + ‖⟪ω, p.1⟫‖ := norm_add_le _ _
    _ ≤ ‖p‖ + ‖ω‖ * ‖p.1‖ := by
        gcongr
        · exact norm_snd_le p
        · exact norm_inner_le_norm ω p.1
    _ ≤ ‖p‖ + ‖ω‖ * ‖p‖ := by gcongr; exact norm_fst_le p
    _ = (1 + ‖ω‖) * ‖p‖ := by ring

/-- A continuous function is integrable on the unit sphere for the surface measure
(the sphere is compact and its surface measure is finite). -/
lemma integrableOn_sphere_of_continuous {G : Type} [NormedAddCommGroup G] {g : E → G}
    (hg : Continuous g) : IntegrableOn g (sphere (0 : E) 1) surfaceArea := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hg.continuousOn
  exact MeasureTheory.Integrable.of_bound hg.aestronglyMeasurable.restrict C
    (by filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with x hx using hC x hx)

/-- For a fixed parameter `p`, the slope `ω ↦ slopeCLM ω p` is continuous in the direction. -/
lemma continuous_slopeCLM_apply (p : E × ℝ) : Continuous fun ω : E => slopeCLM ω p := by
  simp only [slopeCLM_apply]
  exact continuous_const.add (continuous_id.inner continuous_const)

/-- Base case of the smoothness induction: continuity of the parametric sphere integral
`p ↦ ∫ ω in sphere 0 1, f (slopeCLM ω p) • c ω`. -/
lemma continuous_integral_slope_smul {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → ℝ} (hf : Continuous f) {c : E → G} (hc : Continuous c) :
    Continuous fun p : E × ℝ => ∫ ω in sphere (0 : E) 1, f (slopeCLM ω p) • c ω ∂surfaceArea := by
  have h1 : Continuous fun q : (E × ℝ) × E => slopeCLM q.2 q.1 := by
    simp only [slopeCLM_apply]
    exact (continuous_fst.snd).add (continuous_snd.inner continuous_fst.fst)
  have h0 : Continuous
      (Function.uncurry fun (p : E × ℝ) (ω : E) => f (slopeCLM ω p) • c ω) :=
    (hf.comp h1).smul (hc.comp continuous_snd)
  have h2 := continuous_parametric_integral_of_continuous
    (μ := surfaceArea.restrict (sphere (0 : E) 1)) h0 (isCompact_sphere (0 : E) 1)
  rwa [show (surfaceArea.restrict (sphere (0 : E) 1)).restrict (sphere (0 : E) 1)
      = surfaceArea.restrict (sphere (0 : E) 1) by
    rw [Measure.restrict_restrict isClosed_sphere.measurableSet, Set.inter_self]] at h2

/-- The derivative coefficient `ω ↦ (slopeCLM ω).smulRight (c ω)` is continuous whenever `c` is.
This is the "next" coefficient in the smoothness induction. -/
lemma continuous_smulRight_slopeCLM {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c : E → G} (hc : Continuous c) :
    Continuous fun ω : E => (slopeCLM ω).smulRight (c ω) :=
  isBoundedBilinearMap_smulRight.continuous.comp (continuous_slopeCLM.prodMk hc)

/-- Pointwise derivative of the integrand: for a fixed direction `ω` and vector `v`,
the map `p ↦ f (slopeCLM ω p) • v` has Fréchet derivative
`deriv f (slopeCLM ω p) • (slopeCLM ω).smulRight v` at `p`. -/
lemma hasFDerivAt_slope_smul {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (ω : E) (v : G) (p : E × ℝ) :
    HasFDerivAt (fun q : E × ℝ => f (slopeCLM ω q) • v)
      (deriv f (slopeCLM ω p) • (slopeCLM ω).smulRight v) p := by
  have h1 : HasFDerivAt (fun q : E × ℝ => f (slopeCLM ω q))
      (deriv f (slopeCLM ω p) • slopeCLM ω) p :=
    (hf (slopeCLM ω p)).hasDerivAt.comp_hasFDerivAt p (slopeCLM ω).hasFDerivAt
  have h2 := h1.smul_const v
  have h3 : (deriv f (slopeCLM ω p) • slopeCLM ω).smulRight v
      = deriv f (slopeCLM ω p) • (slopeCLM ω).smulRight v := by
    refine ContinuousLinearMap.ext fun q => ?_
    simp [smul_smul]
  rwa [h3] at h2

/-- Differentiation under the integral sign for parametric sphere integrals: at any point
`p₀`, the derivative of `p ↦ ∫ ω in sphere 0 1, f (slopeCLM ω p) • c ω ∂surfaceArea` is the
integral of the pointwise derivatives.  The domination is by a constant, obtained from
compactness of the sphere and of the slope range. -/
lemma hasFDerivAt_integral_slope_smul {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf' : Continuous (deriv f))
    {c : E → G} (hc : Continuous c) (p₀ : E × ℝ) :
    HasFDerivAt (fun p : E × ℝ => ∫ ω in sphere (0 : E) 1, f (slopeCLM ω p) • c ω ∂surfaceArea)
      (∫ ω in sphere (0 : E) 1,
        deriv f (slopeCLM ω p₀) • (slopeCLM ω).smulRight (c ω) ∂surfaceArea) p₀ := by
  set M : ℝ := 2 * (‖p₀‖ + 1) with hM
  have hM0 : (0 : ℝ) ≤ M := by positivity
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-M) M) hf'.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hc.continuousOn
  have hC₁0 : (0 : ℝ) ≤ C₁ := le_trans (norm_nonneg _) (hC₁ 0 ⟨by linarith, hM0⟩)
  -- uniform bound for the pointwise derivatives on `ball p₀ 1`
  have key : ∀ ω ∈ sphere (0 : E) 1, ∀ x ∈ ball p₀ 1,
      ‖deriv f (slopeCLM ω x) • (slopeCLM ω).smulRight (c ω)‖ ≤ C₁ * (2 * C₂) := by
    intro ω hω x hx
    have hω1 : ‖ω‖ = 1 := mem_sphere_zero_iff_norm.mp hω
    have h4 : ‖slopeCLM ω‖ ≤ 2 := by
      have := norm_slopeCLM_le ω; rw [hω1] at this; linarith
    have hxn : ‖x‖ < ‖p₀‖ + 1 := by
      have h1 : ‖x - p₀‖ < 1 := mem_ball_iff_norm.mp hx
      have h2 : ‖x‖ - ‖p₀‖ ≤ ‖x - p₀‖ := norm_sub_norm_le x p₀
      linarith
    have hslope : |slopeCLM ω x| ≤ M := by
      have h3 : ‖slopeCLM ω x‖ ≤ ‖slopeCLM ω‖ * ‖x‖ := (slopeCLM ω).le_opNorm x
      have h5 : ‖slopeCLM ω‖ * ‖x‖ ≤ 2 * (‖p₀‖ + 1) :=
        mul_le_mul h4 hxn.le (norm_nonneg _) (by norm_num)
      rw [← Real.norm_eq_abs, hM]
      exact h3.trans h5
    have hd : |deriv f (slopeCLM ω x)| ≤ C₁ := by
      have hmem : slopeCLM ω x ∈ Set.Icc (-M) M := abs_le.mp hslope
      simpa [Real.norm_eq_abs] using hC₁ _ hmem
    have hsr : ‖(slopeCLM ω).smulRight (c ω)‖ ≤ 2 * C₂ := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul h4 (hC₂ ω hω) (norm_nonneg _) (by norm_num)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hd hsr (norm_nonneg _) hC₁0
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun p ω => f (slopeCLM ω p) • c ω)
    (F' := fun p ω => deriv f (slopeCLM ω p) • (slopeCLM ω).smulRight (c ω))
    (bound := fun _ => C₁ * (2 * C₂)) (ball_mem_nhds p₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x =>
      ((hf.continuous.comp (continuous_slopeCLM_apply x)).smul hc).aestronglyMeasurable
  · exact integrableOn_sphere_of_continuous
      ((hf.continuous.comp (continuous_slopeCLM_apply p₀)).smul hc)
  · exact ((hf'.comp (continuous_slopeCLM_apply p₀)).smul
      (continuous_smulRight_slopeCLM hc)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with ω hω
    exact key ω hω
  · exact integrable_const _
  · exact Eventually.of_forall fun ω x _ => hasFDerivAt_slope_smul hf ω (c ω) x

/-- Smoothness induction engine: for `f : ℝ → ℝ` of class `C^m` and a continuous coefficient
`c : E → G`, the parametric sphere integral
`p ↦ ∫ ω in sphere 0 1, f (slopeCLM ω p) • c ω ∂surfaceArea` is `C^m` on `E × ℝ`.
The generalization over the coefficient `c` (with values in an arbitrary complete normed
space) is what makes the induction on `m` close: differentiating produces the integrand
`deriv f (slopeCLM ω p) • (slopeCLM ω).smulRight (c ω)`, which has the same shape. -/
lemma contDiff_integral_slope_smul (m : ℕ) :
    ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (f : ℝ → ℝ), ContDiff ℝ m f → ∀ (c : E → G), Continuous c →
      ContDiff ℝ m (fun p : E × ℝ =>
        ∫ ω in sphere (0 : E) 1, f (slopeCLM ω p) • c ω ∂surfaceArea) := by
  induction m with
  | zero =>
    intro G _ _ _ f hf c hc
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_integral_slope_smul hf.continuous hc
  | succ n ih =>
    intro G _ _ _ f hf c hc
    rw [Nat.cast_succ] at hf
    have hf' : ContDiff ℝ n (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    have hdiff : Differentiable ℝ f := (contDiff_succ_iff_deriv.mp hf).1
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun p => ∫ ω in sphere (0 : E) 1,
        deriv f (slopeCLM ω p) • (slopeCLM ω).smulRight (c ω) ∂surfaceArea, ?_, ?_⟩
    · exact ih ((E × ℝ) →L[ℝ] G) (deriv f) hf' _ (continuous_smulRight_slopeCLM hc)
    · exact fun p => hasFDerivAt_integral_slope_smul hdiff hf'.continuous hc p

/-- **Target A: parametric smoothness of sphere integrals.**
For `f : ℝ → ℝ` of class `C^m`, the map
`(x, t) ↦ ∫ ω in sphere 0 1, f (t + ⟪ω, x⟫) ∂surfaceArea`
is `C^m` jointly on `EuclideanSpace ℝ (Fin 3) × ℝ`.
This is the analytic engine behind spherical means and Kirchhoff's formula. -/
theorem contDiff_integral_sphere_inner (m : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ m f) :
    ContDiff ℝ m (fun p : E × ℝ =>
      ∫ ω in sphere (0 : E) 1, f (p.2 + ⟪ω, p.1⟫) ∂surfaceArea) := by
  have h := contDiff_integral_slope_smul m ℝ f hf (fun _ => (1 : ℝ)) continuous_const
  simpa [smul_eq_mul] using h

/-- Curried version of `contDiff_integral_sphere_inner` in the space variable `x`. -/
theorem contDiff_integral_sphere_inner_left (m : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ m f) (t : ℝ) :
    ContDiff ℝ m (fun x : E =>
      ∫ ω in sphere (0 : E) 1, f (t + ⟪ω, x⟫) ∂surfaceArea) :=
  (contDiff_integral_sphere_inner m hf).comp (contDiff_id.prodMk contDiff_const)

/-- Curried version of `contDiff_integral_sphere_inner` in the time variable `t`. -/
theorem contDiff_integral_sphere_inner_right (m : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ m f) (x : E) :
    ContDiff ℝ m (fun t : ℝ =>
      ∫ ω in sphere (0 : E) 1, f (t + ⟪ω, x⟫) ∂surfaceArea) :=
  (contDiff_integral_sphere_inner m hf).comp (contDiff_const.prodMk contDiff_id)

/-! ### Target B: the projection (Archimedes/Funk–Hecke) formula

`∫ ω in sphere 0 1, g ⟪ω, v⟫ ∂surfaceArea = 2π ∫ s in -1..1, g (s * ‖v‖)`.

Strategy: rotation invariance of `surfaceArea` reduces to `v = r • e₃`; for the aligned
case we compare the polar decomposition of `∫_{ball(0,R)} g ⟪x, e₃⟫ dx` with its Fubini
slicing, and differentiate in `R`. -/

/-- The Hausdorff surface measure on `E` is invariant under linear isometry equivalences. -/
lemma surfaceArea_map_isometryEquiv (T : E ≃ₗᵢ[ℝ] E) :
    Measure.map T surfaceArea = surfaceArea := by
  unfold surfaceArea
  have h := T.isometry.map_euclideanHausdorffMeasure (d := 2)
  rwa [Set.range_eq_univ.mpr T.surjective, Measure.restrict_univ] at h

/-- Rotation invariance of sphere integrals: precomposition with a linear isometry
equivalence does not change the integral over the unit sphere. -/
lemma integral_sphere_comp_isometryEquiv (T : E ≃ₗᵢ[ℝ] E) (u : E → ℝ) :
    ∫ ω in sphere (0 : E) 1, u (T ω) ∂surfaceArea
      = ∫ ω in sphere (0 : E) 1, u ω ∂surfaceArea := by
  have hT : MeasurePreserving T surfaceArea surfaceArea :=
    ⟨T.continuous.measurable, surfaceArea_map_isometryEquiv T⟩
  have h_pre : T ⁻¹' sphere (0 : E) 1 = sphere (0 : E) 1 := by
    ext x
    simp
  have h := hT.setIntegral_preimage_emb T.toHomeomorph.measurableEmbedding u (sphere (0 : E) 1)
  rwa [h_pre] at h

/-- Continuity in `r` of the aligned sphere integral `r ↦ ∫ ω in sphere 0 1, g (r * ω 2)`. -/
lemma continuous_integral_sphere_coord {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous fun r : ℝ =>
      ∫ ω in sphere (0 : E) 1, g (r * ω 2) ∂surfaceArea := by
  have h0 : Continuous (Function.uncurry fun (r : ℝ) (ω : E) => g (r * ω 2)) := by
    refine hg.comp (continuous_fst.mul ?_)
    exact (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_snd
  have h2 := continuous_parametric_integral_of_continuous
    (μ := surfaceArea.restrict (sphere (0 : E) 1)) h0 (isCompact_sphere (0 : E) 1)
  rwa [show (surfaceArea.restrict (sphere (0 : E) 1)).restrict (sphere (0 : E) 1)
      = surfaceArea.restrict (sphere (0 : E) 1) by
    rw [Measure.restrict_restrict isClosed_sphere.measurableSet, Set.inter_self]] at h2

/-- Scaling: the sphere-`r` integral of `x ↦ g (x 2)` in terms of the unit sphere. -/
lemma integral_sphere_coord_scaled {g : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    ∫ x in sphere (0 : E) r, g (x 2) ∂surfaceArea
      = r ^ 2 * ∫ ω in sphere (0 : E) 1, g (r * ω 2) ∂surfaceArea := by
  have h := integral_sphere_change_vars (0 : E) r hr (fun x => g (x 2))
  simpa using h

/-- Integrability of `x ↦ g (x 2)` on a ball. -/
lemma integrableOn_coord_ball {g : ℝ → ℝ} (hg : Continuous g) (R : ℝ) :
    IntegrableOn (fun x : E => g (x 2)) (Metric.ball 0 R) volume := by
  have hcont : Continuous fun x : E => g (x 2) :=
    hg.comp (EuclideanSpace.proj (2 : Fin 3)).continuous
  exact (hcont.locallyIntegrable.integrableOn_isCompact
    (isCompact_closedBall (0 : E) R)).mono_set Metric.ball_subset_closedBall

/-- Polar side: the ball integral of `x ↦ g (x 2)` as an integral of scaled sphere integrals. -/
lemma integral_ball_coord_polar {g : ℝ → ℝ} (hg : Continuous g) (R : ℝ) :
    ∫ x in Metric.ball (0 : E) R, g (x 2) ∂volume
      = ∫ r in Set.Ioo 0 R,
          r ^ 2 * ∫ ω in sphere (0 : E) 1, g (r * ω 2) ∂surfaceArea := by
  rw [integral_ball_polar R _ (integrableOn_coord_ball hg R)]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  exact integral_sphere_coord_scaled hr.1

/-- The last coordinate transforms correctly under the repo's isometry `E ≃ₗᵢ EN 2`. -/
lemma E_to_EN2_coord (x : E) : (WithLp.ofLp (E_to_EN2 x)).2 = x 2 := rfl

/-- The slice region for the ball of radius `R`: pairs `(z, h)` with `‖z‖² + h² < R²`. -/
def sliceRegion (R : ℝ) : Set (GeneralizedDivergenceStandalone.EM 2 × ℝ) :=
  {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < R ^ 2}

lemma measurableSet_sliceRegion (R : ℝ) : MeasurableSet (sliceRegion R) := by
  have : IsOpen (sliceRegion R) :=
    isOpen_lt (((continuous_norm.comp continuous_fst).pow 2).add (continuous_snd.pow 2))
      continuous_const
  exact this.measurableSet

/-- Transfer of the ball integral of `x ↦ g (x 2)` to the product space `EM 2 × ℝ`. -/
lemma integral_ball_coord_transfer (g : ℝ → ℝ) {R : ℝ} (hR : 0 < R) :
    ∫ x in Metric.ball (0 : E) R, g (x 2) ∂volume
      = ∫ p in sliceRegion R, g p.2
          ∂(volume : Measure (GeneralizedDivergenceStandalone.EM 2 × ℝ)) := by
  -- step 1: through the linear isometry `E ≃ₗᵢ EN 2`
  have h_embed : MeasurableEmbedding E_to_EN2 := E_to_EN2.toHomeomorph.measurableEmbedding
  have h1 := E_to_EN2.measurePreserving.setIntegral_preimage_emb h_embed
    (fun y : GeneralizedDivergenceStandalone.EN 2 => g ((WithLp.ofLp y).2))
    (Metric.ball (0 : GeneralizedDivergenceStandalone.EN 2) R)
  have h_ball : E_to_EN2 ⁻¹' Metric.ball (0 : GeneralizedDivergenceStandalone.EN 2) R
      = Metric.ball (0 : E) R := by
    ext x
    simp [Metric.mem_ball, dist_eq_norm]
  rw [h_ball] at h1
  -- step 2: through `ofLp : EN 2 → EM 2 × ℝ`
  have h_mp : MeasurePreserving (WithLp.ofLp :
      GeneralizedDivergenceStandalone.EN 2 → GeneralizedDivergenceStandalone.EM 2 × ℝ) :=
    WithLp.volume_preserving_ofLp _ _
  have h_embed2 : MeasurableEmbedding (WithLp.ofLp :
      GeneralizedDivergenceStandalone.EN 2 → GeneralizedDivergenceStandalone.EM 2 × ℝ) := by
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ
      (GeneralizedDivergenceStandalone.EM 2) ℝ).toHomeomorph.measurableEmbedding
  have h2 := h_mp.setIntegral_preimage_emb h_embed2
    (fun p : GeneralizedDivergenceStandalone.EM 2 × ℝ => g p.2) (sliceRegion R)
  have h_pre : (WithLp.ofLp :
      GeneralizedDivergenceStandalone.EN 2 → GeneralizedDivergenceStandalone.EM 2 × ℝ)
        ⁻¹' sliceRegion R = Metric.ball (0 : GeneralizedDivergenceStandalone.EN 2) R := by
    ext y
    simp only [Set.mem_preimage, sliceRegion, Set.mem_setOf_eq, Metric.mem_ball,
      dist_zero_right]
    have h_norm : ‖y‖ ^ 2 = ‖(WithLp.ofLp y).1‖ ^ 2 + ((WithLp.ofLp y).2) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2 y]
      have h2' : ‖y.snd‖ ^ 2 = ((WithLp.ofLp y).2) ^ 2 := by
        simp [Real.norm_eq_abs, sq_abs]
      have h1' : ‖y.fst‖ = ‖(WithLp.ofLp y).1‖ := rfl
      rw [h1', h2']
    constructor
    · intro h
      have hy2 : ‖y‖ ^ 2 < R ^ 2 := h_norm ▸ h
      nlinarith [norm_nonneg y]
    · intro h
      rw [← h_norm]
      nlinarith [norm_nonneg y]
  rw [h_pre] at h2
  exact h1.trans h2

/-- Fubini slicing: the integral of `g (p.2)` over the slice region equals a weighted
one-dimensional integral, the weight `π (R² - h²)` being the area of the horizontal disk
slice at height `h`. -/
lemma integral_sliceRegion {g : ℝ → ℝ} (hg : Continuous g) {R : ℝ} (hR : 0 < R) :
    ∫ p in sliceRegion R, g p.2
        ∂(volume : Measure (GeneralizedDivergenceStandalone.EM 2 × ℝ))
      = ∫ h in Set.Ioo (-R) R, g h * (π * (R ^ 2 - h ^ 2)) := by
  have hvol : ((volume : Measure (GeneralizedDivergenceStandalone.EM 2)).prod
      (volume : Measure ℝ)) = (volume : Measure (GeneralizedDivergenceStandalone.EM 2 × ℝ)) :=
    rfl
  -- integrability of the indicator
  have hS_sub : sliceRegion R ⊆ Metric.closedBall 0 R := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖p‖ = max ‖p.1‖ ‖p.2‖ := rfl
    rw [h1, max_le_iff]
    have hp' : ‖p.1‖ ^ 2 + p.2 ^ 2 < R ^ 2 := hp
    constructor
    · nlinarith [norm_nonneg p.1, sq_abs p.2, abs_nonneg p.2]
    · rw [Real.norm_eq_abs]
      nlinarith [norm_nonneg p.1, sq_abs p.2, abs_nonneg p.2]
  have h_int : IntegrableOn (fun p : GeneralizedDivergenceStandalone.EM 2 × ℝ => g p.2)
      (sliceRegion R) volume :=
    ((hg.comp continuous_snd).locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall _ _)).mono_set hS_sub
  rw [← integral_indicator (measurableSet_sliceRegion R)]
  have h_int_ind : Integrable
      ((sliceRegion R).indicator fun p : GeneralizedDivergenceStandalone.EM 2 × ℝ => g p.2)
      ((volume : Measure (GeneralizedDivergenceStandalone.EM 2)).prod (volume : Measure ℝ)) := by
    rw [hvol]
    exact (integrable_indicator_iff (measurableSet_sliceRegion R)).mpr h_int
  rw [← hvol, integral_prod_symm _ h_int_ind]
  rw [← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  show (∫ z : GeneralizedDivergenceStandalone.EM 2,
      (sliceRegion R).indicator (fun p => g p.2) (z, h))
    = (Set.Ioo (-R) R).indicator (fun h => g h * (π * (R ^ 2 - h ^ 2))) h
  by_cases hh : h ∈ Set.Ioo (-R) R
  · have hh2 : h ^ 2 < R ^ 2 := by
      obtain ⟨h1', h2'⟩ := hh
      nlinarith
    have hpos : (0 : ℝ) ≤ R ^ 2 - h ^ 2 := by linarith
    have h_inner_eq : (fun z : GeneralizedDivergenceStandalone.EM 2 =>
        (sliceRegion R).indicator (fun p => g p.2) (z, h))
        = (Metric.ball (0 : GeneralizedDivergenceStandalone.EM 2)
            (Real.sqrt (R ^ 2 - h ^ 2))).indicator (fun _ => g h) := by
      ext z
      have hmem : z ∈ Metric.ball (0 : GeneralizedDivergenceStandalone.EM 2)
          (Real.sqrt (R ^ 2 - h ^ 2)) ↔ (z, h) ∈ sliceRegion R := by
        rw [Metric.mem_ball, dist_zero_right, show ((z, h) ∈ sliceRegion R)
          ↔ ‖z‖ ^ 2 + h ^ 2 < R ^ 2 from Iff.rfl, Real.lt_sqrt (norm_nonneg z)]
        constructor <;> intro hz <;> linarith
      by_cases hz : (z, h) ∈ sliceRegion R
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem.mpr hz)]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (fun hc => hz (hmem.mp hc))]
    rw [h_inner_eq, integral_indicator measurableSet_ball, setIntegral_const,
      Set.indicator_of_mem hh]
    have hvol_ball : (volume (Metric.ball (0 : GeneralizedDivergenceStandalone.EM 2)
        (Real.sqrt (R ^ 2 - h ^ 2)))).toReal = π * (R ^ 2 - h ^ 2) := by
      rw [EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ← ENNReal.ofReal_pow
        (Real.sqrt_nonneg _), ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal Real.pi_nonneg, Real.sq_sqrt hpos]
      ring
    rw [Measure.real, hvol_ball, smul_eq_mul, mul_comm]
  · have hh' := hh
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hh'
    have hh2 : R ^ 2 ≤ h ^ 2 := by
      rcases hh' with h1' | h1' <;> nlinarith
    have h_inner_zero : (fun z : GeneralizedDivergenceStandalone.EM 2 =>
        (sliceRegion R).indicator (fun p => g p.2) (z, h))
        = fun _ : GeneralizedDivergenceStandalone.EM 2 => (0 : ℝ) := by
      ext z
      refine Set.indicator_of_notMem (fun hc => ?_) _
      have : ‖z‖ ^ 2 + h ^ 2 < R ^ 2 := hc
      nlinarith [norm_nonneg z, sq_nonneg ‖z‖]
    rw [h_inner_zero, integral_zero, Set.indicator_of_notMem hh]

/-- Reshaping the slice integral as a combination of primitives based at `0`,
suitable for differentiation in `R`. -/
lemma integral_slice_eq_primitives {g : ℝ → ℝ} (hg : Continuous g) {R : ℝ} (hR : 0 < R) :
    ∫ h in Set.Ioo (-R) R, g h * (π * (R ^ 2 - h ^ 2))
      = π * R ^ 2 * ((∫ x in (0:ℝ)..R, g x) - ∫ x in (0:ℝ)..(-R), g x)
        - π * ((∫ x in (0:ℝ)..R, x ^ 2 * g x) - ∫ x in (0:ℝ)..(-R), x ^ 2 * g x) := by
  have hgi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b =>
    hg.intervalIntegrable a b
  have hg2 : Continuous fun x : ℝ => x ^ 2 * g x := (continuous_pow 2).mul hg
  have hg2i : ∀ a b : ℝ, IntervalIntegrable (fun x => x ^ 2 * g x) volume a b := fun a b =>
    hg2.intervalIntegrable a b
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have h_expand : ∀ h : ℝ, g h * (π * (R ^ 2 - h ^ 2))
      = π * R ^ 2 * g h - π * (h ^ 2 * g h) := fun h => by ring
  simp_rw [h_expand]
  rw [intervalIntegral.integral_sub ((hg.const_mul _).intervalIntegrable _ _)
      ((hg2.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hsplit : ∀ (f : ℝ → ℝ), (∀ a b : ℝ, IntervalIntegrable f volume a b) →
      ∫ x in (-R)..R, f x = (∫ x in (0:ℝ)..R, f x) - ∫ x in (0:ℝ)..(-R), f x := by
    intro f hf
    rw [← intervalIntegral.integral_add_adjacent_intervals (a := -R) (b := 0) (c := R)
      (hf _ _) (hf _ _), intervalIntegral.integral_symm]
    ring
  rw [hsplit g hgi, hsplit _ hg2i]

/-- **Aligned projection formula.** For continuous `g` and `r > 0`,
`∫ ω in sphere 0 1, g (r * ω 2) ∂surfaceArea = 2π ∫ s in -1..1, g (s * r)`.
Proved by computing `∫_{ball(0,R)} g (x 2) dx` in two ways (polar shells vs. horizontal
slices) and differentiating in `R` at `R = r`. -/
lemma integral_sphere_coord_eq {g : ℝ → ℝ} (hg : Continuous g) {r : ℝ} (hr : 0 < r) :
    ∫ ω in sphere (0 : E) 1, g (r * ω 2) ∂surfaceArea
      = 2 * π * ∫ s in (-1:ℝ)..1, g (s * r) := by
  set S : ℝ → ℝ := fun ρ => ∫ ω in sphere (0 : E) 1, g (ρ * ω 2) ∂surfaceArea with hS_def
  have hS_cont : Continuous S := continuous_integral_sphere_coord hg
  set G : ℝ → ℝ := fun R => ∫ x in (0:ℝ)..R, g x with hG_def
  set H : ℝ → ℝ := fun R => ∫ x in (0:ℝ)..R, x ^ 2 * g x with hH_def
  set A : ℝ → ℝ := fun R => ∫ ρ in (0:ℝ)..R, ρ ^ 2 * S ρ with hA_def
  set B : ℝ → ℝ := fun R => π * R ^ 2 * (G R - G (-R)) - π * (H R - H (-R)) with hB_def
  have hg2 : Continuous fun x : ℝ => x ^ 2 * g x := (continuous_pow 2).mul hg
  have hshell : Continuous fun ρ : ℝ => ρ ^ 2 * S ρ := (continuous_pow 2).mul hS_cont
  -- derivative of the polar side
  have hA : HasDerivAt A (r ^ 2 * S r) r :=
    intervalIntegral.integral_hasDerivAt_right (hshell.intervalIntegrable 0 r)
      hshell.aestronglyMeasurable.stronglyMeasurableAtFilter hshell.continuousAt
  -- derivative of the slice side
  have hFTC : ∀ (f : ℝ → ℝ), Continuous f → ∀ x : ℝ,
      HasDerivAt (fun R => ∫ t in (0:ℝ)..R, f t) (f x) x := fun f hf x =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hGr : HasDerivAt G (g r) r := hFTC g hg r
  have hGm : HasDerivAt (fun R => G (-R)) (g (-r) * (-1)) r :=
    (hFTC g hg (-r)).comp r ((hasDerivAt_id r).neg)
  have hHr : HasDerivAt H (r ^ 2 * g r) r := hFTC _ hg2 r
  have hHm : HasDerivAt (fun R => H (-R)) ((-r) ^ 2 * g (-r) * (-1)) r :=
    (hFTC _ hg2 (-r)).comp r ((hasDerivAt_id r).neg)
  have hsq : HasDerivAt (fun R : ℝ => π * R ^ 2) (π * (2 * r ^ 1)) r :=
    (hasDerivAt_pow 2 r).const_mul π
  have hB : HasDerivAt B
      (π * (2 * r ^ 1) * (G r - G (-r)) + π * r ^ 2 * (g r - g (-r) * (-1))
        - π * (r ^ 2 * g r - (-r) ^ 2 * g (-r) * (-1))) r :=
    (hsq.mul (hGr.sub hGm)).sub ((hHr.sub hHm).const_mul π)
  -- the two sides agree near r
  have hAB : A =ᶠ[𝓝 r] B := by
    filter_upwards [Ioi_mem_nhds hr] with R hR
    have hR0 : (0:ℝ) < R := hR
    have h1 : A R = ∫ x in Metric.ball (0 : E) R, g (x 2) ∂volume := by
      show (∫ ρ in (0:ℝ)..R, ρ ^ 2 * S ρ) = _
      rw [integral_ball_coord_polar hg R,
        intervalIntegral.integral_of_le hR0.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have h2 : (∫ x in Metric.ball (0 : E) R, g (x 2) ∂volume) = B R := by
      rw [integral_ball_coord_transfer g hR0, integral_sliceRegion hg hR0,
        integral_slice_eq_primitives hg hR0]
    rw [h1, h2]
  -- identify the derivatives
  have hA' : HasDerivAt A
      (π * (2 * r ^ 1) * (G r - G (-r)) + π * r ^ 2 * (g r - g (-r) * (-1))
        - π * (r ^ 2 * g r - (-r) ^ 2 * g (-r) * (-1))) r :=
    hB.congr_of_eventuallyEq hAB
  have hkey : r ^ 2 * S r = 2 * π * r * (G r - G (-r)) := by
    have := hA.unique hA'
    rw [this]; ring
  -- convert the right-hand side to the scaled interval integral
  have hcomp : (∫ s in (-1:ℝ)..1, g (s * r)) = r⁻¹ * (G r - G (-r)) := by
    rw [intervalIntegral.integral_comp_mul_right g hr.ne']
    have hends : ((-1:ℝ) * r = -r) ∧ ((1:ℝ) * r = r) := by constructor <;> ring
    rw [hends.1, hends.2, smul_eq_mul]
    congr 1
    rw [← intervalIntegral.integral_add_adjacent_intervals (a := -r) (b := 0) (c := r)
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      intervalIntegral.integral_symm]
    rw [hG_def]
    ring
  have hr2 : (r:ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have hfinal : S r = 2 * π * (r⁻¹ * (G r - G (-r))) := by
    field_simp at hkey ⊢
    nlinarith [hkey]
  show S r = 2 * π * ∫ s in (-1:ℝ)..1, g (s * r)
  rw [hcomp]
  exact hfinal

/-- **Target B: the projection (Archimedes/Funk–Hecke) formula.**
For continuous `g : ℝ → ℝ` and any `v : EuclideanSpace ℝ (Fin 3)`,
`∫ ω in sphere 0 1, g ⟪ω, v⟫ ∂surfaceArea = 2π ∫ s in -1..1, g (s * ‖v‖)`. -/
theorem integral_sphere_inner_eq {g : ℝ → ℝ} (hg : Continuous g) (v : E) :
    ∫ ω in sphere (0 : E) 1, g ⟪ω, v⟫ ∂surfaceArea
      = 2 * π * ∫ s in (-1:ℝ)..1, g (s * ‖v‖) := by
  rcases eq_or_ne v 0 with rfl | hv
  · -- degenerate case: both sides are `4π g 0`
    simp only [inner_zero_right, norm_zero, mul_zero]
    rw [setIntegral_const, intervalIntegral.integral_const, Measure.real,
      surfaceArea_sphere_unit, ENNReal.toReal_ofReal (by positivity)]
    simp only [smul_eq_mul, sub_neg_eq_add]
    ring
  · have hvn : (0:ℝ) < ‖v‖ := norm_pos_iff.mpr hv
    set u : E := ‖v‖⁻¹ • v with hu_def
    have hu_norm : ‖u‖ = 1 := by
      rw [hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
    set e₃ : E := EuclideanSpace.single (2 : Fin 3) (1 : ℝ) with he3_def
    have he3_norm : ‖e₃‖ = 1 := by simp [he3_def]
    -- the reflection swapping `u` and `e₃`
    set T : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (u - e₃))ᗮ.reflection with hT_def
    have hTu : T u = e₃ := Submodule.reflection_sub (hu_norm.trans he3_norm.symm)
    have hTe₃ : T e₃ = u := by
      have h := congrArg T hTu
      rw [Submodule.reflection_reflection] at h
      exact h.symm
    -- rewrite the integrand along T
    have hv_eq : v = ‖v‖ • u := by
      rw [hu_def, smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
    have h_rot := integral_sphere_comp_isometryEquiv T (fun ω => g ⟪ω, v⟫)
    have h_integrand : ∀ ω : E, g ⟪T ω, v⟫ = g (‖v‖ * ω 2) := by
      intro ω
      have h1 : ⟪T ω, v⟫ = ‖v‖ * ⟪T ω, u⟫ := by
        nth_rewrite 1 [hv_eq]
        rw [real_inner_smul_right]
      have h2 : ⟪T ω, u⟫ = ⟪ω, e₃⟫ := by
        calc ⟪T ω, u⟫ = ⟪T ω, T e₃⟫ := by rw [hTe₃]
          _ = ⟪ω, e₃⟫ := T.inner_map_map ω e₃
      have h3 : ⟪ω, e₃⟫ = ω 2 := by
        rw [he3_def]
        simpa using EuclideanSpace.inner_single_right (2 : Fin 3) (1 : ℝ) ω
      rw [h1, h2, h3]
    rw [← h_rot, show (fun ω : E => g ⟪T ω, v⟫) = fun ω : E => g (‖v‖ * ω 2) from
      funext h_integrand] at *
    calc ∫ ω in sphere (0 : E) 1, g (‖v‖ * ω 2) ∂surfaceArea
        = 2 * π * ∫ s in (-1:ℝ)..1, g (s * ‖v‖) := integral_sphere_coord_eq hg hvn

/-- Special case of the projection formula for a unit vector:
`∫ ω in sphere 0 1, g ⟪ω, v⟫ ∂surfaceArea = 2π ∫ s in -1..1, g s`. -/
theorem integral_sphere_inner_eq_of_norm_one {g : ℝ → ℝ} (hg : Continuous g)
    {v : E} (hv : ‖v‖ = 1) :
    ∫ ω in sphere (0 : E) 1, g ⟪ω, v⟫ ∂surfaceArea
      = 2 * π * ∫ s in (-1:ℝ)..1, g s := by
  have h := integral_sphere_inner_eq hg v
  simpa [hv] using h

end SphereIntegral
