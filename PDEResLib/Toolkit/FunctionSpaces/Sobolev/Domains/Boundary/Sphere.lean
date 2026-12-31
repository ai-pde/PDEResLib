import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Ball
import PDEResLib.Toolkit.MeasureTheory.Integrals.PolarCoordinates
import PDEResLib.Toolkit.Calculus.Cutoffs.SmoothApprox
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# The surface measure of spheres and polar coordinates

In a finite-dimensional real inner product space `E` of dimension `n`, the standard surface measure
of the sphere `sphere c r` is `μHE[n - 1].restrict (sphere c r)`, the boundary measure of the ball
`ball c r` (`boundaryMeasure_ball`). This file identifies it with Mathlib's polar-coordinate
measure `volume.toSphere` and derives polar coordinates with the surface measure.

## Main results

* `PDEResLib.map_toSphere_volume`: `volume.toSphere.map (↑) = μHE[n - 1].restrict (sphere 0 1)`;
  integral forms `PDEResLib.integral_toSphere_eq_setIntegral_sphere`,
  `PDEResLib.lintegral_toSphere_eq_setLIntegral_sphere`.
* `PDEResLib.euclideanHausdorffMeasure_sphere`: the area of a sphere,
  `μHE[n - 1] (sphere c r) = rⁿ⁻¹ · n · vol (ball 0 1)`; finiteness and positivity
  (`PDEResLib.euclideanHausdorffMeasure_sphere_lt_top`, `PDEResLib.measureReal_sphere_pos`),
  integrability of continuous functions (`PDEResLib.integrableOn_sphere_of_continuousOn`) and
  `n vol (ball c r) = r μHE[n - 1] (sphere c r)` (`PDEResLib.finrank_mul_measureReal_ball`).
* `PDEResLib.integral_eq_integral_Ioi_integral_sphere`: **polar coordinates**,
  `∫ f = ∫_{(0,∞)} ∫_{sphere c r} f dμHE[n - 1] dr`; lower-integral form
  `PDEResLib.lintegral_eq_lintegral_Ioi_lintegral_sphere`; on balls,
  `PDEResLib.setIntegral_ball_eq_integral_Ioo_integral_sphere`,
  `PDEResLib.setLIntegral_ball_eq_lintegral_Ioo_lintegral_sphere`.

## Implementation notes

* Design: `Sobolev/Design-Note/POLAR-COORDINATES-2026-11-26.md`. Both measures in
  `map_toSphere_volume` are finite, so it suffices to compare integrals of bounded continuous
  functions (`ext_of_forall_integral_eq_of_IsFiniteMeasure`), and by uniform approximation on the
  sphere (`exists_contDiff_near_real`) integrals of `C¹` functions `G`.
* For `C¹` `G` the divergence theorem on the unit ball (`setIntegral_divergence_ball_eq`) applied
  to `V x = G x • x` gives `∫_{S} G dμHE[n - 1] = ∫_B (n G + DG(x) x) dx`. In polar coordinates
  (`integral_eq_integral_toSphere_integral_Ioi`) the inner radial integral is
  `∫₀¹ (d/dr) (rⁿ G(r ω)) dr = G(ω)`, so the volume side is `∫_S G d(volume.toSphere)`. No cutoff
  near the origin is needed, since `G x • x` is `C¹` on all of `E`.
-/

open MeasureTheory Measure Set Metric Module
open scoped ENNReal RealInnerProductSpace ContDiff BoundedContinuousFunction

noncomputable section

namespace PDEResLib

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- The boundary measure of a ball is the surface measure of its sphere. -/
theorem boundaryMeasure_ball [NormedSpace ℝ E] (c : E) {r : ℝ} (hr : r ≠ 0) :
    boundaryMeasure (ball c r) = (μHE[finrank ℝ E - 1] : Measure E).restrict (sphere c r) := by
  rw [boundaryMeasure, frontier_ball c hr]

/-! ### The identification `volume.toSphere = μHE[n - 1]` on the unit sphere -/

omit [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `div (φ x • x) = n φ x + Dφ(x) x`. -/
private theorem trace_fderiv_smul_self [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → ℝ} {x : E} (hφ : DifferentiableAt ℝ φ x) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ φ y • y) x : E →ₗ[ℝ] E) =
      finrank ℝ E * φ x + fderiv ℝ φ x x := by
  have hd : HasFDerivAt (fun y ↦ φ y • y)
      (φ x • ContinuousLinearMap.id ℝ E + (fderiv ℝ φ x).smulRight (id x)) x :=
    hφ.hasFDerivAt.smul (hasFDerivAt_id x)
  rw [hd.fderiv]
  have : ((φ x • ContinuousLinearMap.id ℝ E + (fderiv ℝ φ x).smulRight (id x) :
      E →L[ℝ] E) : E →ₗ[ℝ] E) = φ x • LinearMap.id + (fderiv ℝ φ x : E →ₗ[ℝ] ℝ).smulRight x := by
    ext; simp
  rw [this, map_add, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight, smul_eq_mul,
    mul_comm]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- The radial fundamental theorem of calculus:
`∫₀¹ rⁿ⁻¹ (n G(r y) + DG(r y)(r y)) dr = G(y)` for `n ≠ 0`. -/
private theorem integral_radial_div [NormedSpace ℝ E]
    {G : E → ℝ} (hG : ContDiff ℝ 1 G) {n : ℕ} (hn : n ≠ 0)
    (y : E) :
    ∫ r in Ioo (0 : ℝ) 1, r ^ (n - 1) * (n * G (r • y) + fderiv ℝ G (r • y) (r • y)) = G y := by
  have hderiv : ∀ r : ℝ, HasDerivAt (fun r : ℝ ↦ r ^ n * G (r • y))
      (r ^ (n - 1) * (n * G (r • y) + fderiv ℝ G (r • y) (r • y))) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ ↦ G (r • y)) (fderiv ℝ G (r • y) y) r := by
      have := ((hG.differentiable one_ne_zero) (r • y)).hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_id r).smul_const y)
      simpa only [Function.comp_def, id, one_smul] using this
    refine ((hasDerivAt_pow n r).mul h1).congr_deriv ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [map_smul, smul_eq_mul, Nat.succ_sub_one, pow_succ]
    push_cast
    ring
  have hcont : Continuous fun r : ℝ ↦
      r ^ (n - 1) * (n * G (r • y) + fderiv ℝ G (r • y) (r • y)) := by
    have := hG.continuous_fderiv one_ne_zero
    fun_prop
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
      (hcont.intervalIntegrable 0 1)]
  simp [hn]

/-- For a `C¹` function `G`, the surface integral of `G` over the unit sphere is its integral
against `volume.toSphere`: the divergence theorem for `G x • x` on the unit ball, read in polar
coordinates. -/
private theorem setIntegral_sphere_eq_integral_toSphere_of_contDiff [Nontrivial E] {G : E → ℝ}
    (hG : ContDiff ℝ 1 G) :
    ∫ x in sphere (0 : E) 1, G x ∂μHE[finrank ℝ E - 1] =
      ∫ y : sphere (0 : E) 1, G y ∂(volume : Measure E).toSphere := by
  set n := finrank ℝ E with hn_def
  have hn : n ≠ 0 := finrank_pos.ne'
  set h : E → ℝ := fun x ↦ n * G x + fderiv ℝ G x x with hh
  have hdiv := setIntegral_divergence_ball_eq (c := (0 : E)) one_pos isOpen_univ (subset_univ _)
    (V := fun x ↦ G x • x) (hG.smul contDiff_id).contDiffOn
  rw [boundaryMeasure_ball _ one_ne_zero] at hdiv
  have hL : ∫ x in sphere (0 : E) 1, G x ∂μHE[n - 1] = ∫ x in ball (0 : E) 1, h x := by
    rw [setIntegral_congr_fun measurableSet_ball fun x _ ↦
      trace_fderiv_smul_self ((hG.differentiable one_ne_zero) x)] at hdiv
    rw [hdiv]
    refine setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ ?_
    rw [mem_sphere_zero_iff_norm] at hx
    simp [inner_smul_left, hx]
  have hhc : Continuous h := by
    have := hG.continuous_fderiv one_ne_zero
    have := hG.continuous
    fun_prop
  have hint : Integrable ((ball (0 : E) 1).indicator h) volume :=
    (integrable_indicator_iff measurableSet_ball).2
      ((hhc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
        ball_subset_closedBall)
  rw [hL, ← integral_indicator measurableSet_ball,
    integral_eq_integral_toSphere_integral_Ioi volume hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hy : ‖(y : E)‖ = 1 := by simp
  dsimp only
  rw [setIntegral_congr_fun (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (g := (Iio (1 : ℝ)).indicator fun r ↦
      r ^ (n - 1) * h (r • (y : E))) fun r (hr : r ∈ Ioi (0 : ℝ)) ↦ ?_]
  · rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi]
    exact integral_radial_div hG hn y
  · have hmem : r • (y : E) ∈ ball (0 : E) 1 ↔ r < 1 := by
      rw [mem_ball_zero_iff, norm_smul, hy, Real.norm_of_nonneg hr.le, mul_one]
    by_cases h1 : r < 1
    · simp [indicator_of_mem (hmem.2 h1), h1, smul_eq_mul, hn_def]
    · simp [indicator_of_notMem (mt hmem.1 h1), h1]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Integrals of a bounded continuous `f` and of a continuous `G` that is `ε`-close to `f` on the
unit sphere differ by at most `ε ν(E)`, for a finite measure `ν` carried by the sphere. -/
private theorem norm_integral_sub_le_of_sphere {ν : Measure E} [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ sphere (0 : E) 1) (f : E →ᵇ ℝ) {G : E → ℝ} (hG : Continuous G) {ε : ℝ}
    (hGf : ∀ x ∈ sphere (0 : E) 1, ‖G x - f x‖ < ε) :
    ‖∫ x, f x ∂ν - ∫ x, G x ∂ν‖ ≤ ε * ν.real univ := by
  have hb : ∀ᵐ x ∂ν, ‖G x - f x‖ ≤ ε := hν.mono fun x hx ↦ (hGf x hx).le
  have hi : Integrable (fun x ↦ G x - f x) ν :=
    Integrable.of_bound (hG.sub f.continuous).aestronglyMeasurable ε hb
  have hG' : (fun x ↦ G x) = fun x ↦ f x + (G x - f x) := by ext x; ring
  rw [hG', integral_add (f.integrable ν) hi, sub_add_cancel_left, norm_neg]
  exact norm_integral_le_of_norm_le_const hb

/-- **`volume.toSphere` is the surface measure of the unit sphere**:
`volume.toSphere.map (↑) = μHE[n - 1].restrict (sphere 0 1)`, `n = finrank ℝ E`. -/
theorem map_toSphere_volume :
    (volume : Measure E).toSphere.map ((↑) : sphere (0 : E) 1 → E) =
      (μHE[finrank ℝ E - 1] : Measure E).restrict (sphere 0 1) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hS : sphere (0 : E) 1 = ∅ := by
      ext x; simp [Subsingleton.elim x 0]
    rw [(toSphere_eq_zero_iff _).2 hE, Measure.map_zero, hS, Measure.restrict_empty]
  set σ := (volume : Measure E).toSphere.map ((↑) : sphere (0 : E) 1 → E)
  set τ := (μHE[finrank ℝ E - 1] : Measure E).restrict (sphere 0 1)
  have : IsFiniteMeasure τ := by
    have := ((hasCkBoundary_ball (0 : E) 1 1).hasLipschitzBoundary le_rfl
      ).isFiniteMeasure_boundaryMeasure isBounded_ball
    rwa [boundaryMeasure_ball _ one_ne_zero] at this
  have hσ : ∀ᵐ x ∂σ, x ∈ sphere (0 : E) 1 :=
    (ae_map_iff (by fun_prop) isClosed_sphere.measurableSet).2 (ae_of_all _ fun y ↦ y.property)
  have hτ : ∀ᵐ x ∂τ, x ∈ sphere (0 : E) 1 := ae_restrict_mem isClosed_sphere.measurableSet
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦
    eq_of_forall_dist_le fun ε hε ↦ ?_
  set C := σ.real univ + τ.real univ + 1
  have hC : 0 < C := by positivity
  obtain ⟨G, hG, hGf⟩ := exists_contDiff_near_real (isCompact_sphere (0 : E) 1)
    f.continuous.continuousOn (div_pos hε hC)
  have hGG : ∫ x, G x ∂σ = ∫ x, G x ∂τ := by
    rw [integral_map (by fun_prop) hG.continuous.aestronglyMeasurable,
      setIntegral_sphere_eq_integral_toSphere_of_contDiff (hG.of_le (by norm_num))]
  have h1 := norm_integral_sub_le_of_sphere hσ f hG.continuous hGf
  have h2 := norm_integral_sub_le_of_sphere hτ f hG.continuous hGf
  rw [Real.dist_eq]
  calc |∫ x, f x ∂σ - ∫ x, f x ∂τ|
      = ‖(∫ x, f x ∂σ - ∫ x, G x ∂σ) - (∫ x, f x ∂τ - ∫ x, G x ∂τ)‖ := by
        rw [hGG, Real.norm_eq_abs]; congr 1; ring
    _ ≤ ε / C * σ.real univ + ε / C * τ.real univ := (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ ≤ ε := by
        rw [← mul_add, div_mul_eq_mul_div, div_le_iff₀ hC]
        nlinarith [measureReal_nonneg (μ := σ) (s := univ), measureReal_nonneg (μ := τ) (s := univ)]

/-- Integrals against `volume.toSphere` are surface integrals over the unit sphere. -/
theorem integral_toSphere_eq_setIntegral_sphere (f : E → F) :
    ∫ y : sphere (0 : E) 1, f y ∂(volume : Measure E).toSphere =
      ∫ x in sphere (0 : E) 1, f x ∂μHE[finrank ℝ E - 1] := by
  rw [← map_toSphere_volume,
    (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).integral_map]

/-- Lower integrals against `volume.toSphere` are surface integrals over the unit sphere. -/
theorem lintegral_toSphere_eq_setLIntegral_sphere (f : E → ℝ≥0∞) :
    ∫⁻ y : sphere (0 : E) 1, f y ∂(volume : Measure E).toSphere =
      ∫⁻ x in sphere (0 : E) 1, f x ∂μHE[finrank ℝ E - 1] := by
  rw [← map_toSphere_volume,
    (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).lintegral_map]

/-- **The area of a sphere**: `μHE[n - 1] (sphere c r) = rⁿ⁻¹ · n · vol (ball 0 1)` for `r > 0`. -/
theorem euclideanHausdorffMeasure_sphere (c : E) {r : ℝ} (hr : 0 < r) :
    (μHE[finrank ℝ E - 1] : Measure E) (sphere c r) =
      ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * (finrank ℝ E * volume (ball (0 : E) 1)) := by
  rw [← Measure.restrict_apply_univ, euclideanHausdorffMeasure_restrict_sphere _ c hr,
    smul_apply, map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, ← Measure.restrict_apply_univ, ← map_toSphere_volume,
    map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ, toSphere_apply_univ,
    smul_eq_mul]

/-- Spheres have finite surface measure. -/
theorem euclideanHausdorffMeasure_sphere_lt_top (c : E) {r : ℝ} (hr : 0 < r) :
    (μHE[finrank ℝ E - 1] : Measure E) (sphere c r) < ⊤ := by
  rw [euclideanHausdorffMeasure_sphere c hr]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top)

/-- The surface measure of a sphere is a finite measure. -/
theorem isFiniteMeasure_restrict_sphere (c : E) {r : ℝ} (hr : 0 < r) :
    IsFiniteMeasure ((μHE[finrank ℝ E - 1] : Measure E).restrict (sphere c r)) :=
  isFiniteMeasure_restrict.2 (euclideanHausdorffMeasure_sphere_lt_top c hr).ne

/-- Spheres of positive radius have positive surface measure. -/
theorem euclideanHausdorffMeasure_sphere_pos [Nontrivial E] (c : E) {r : ℝ} (hr : 0 < r) :
    0 < (μHE[finrank ℝ E - 1] : Measure E) (sphere c r) := by
  rw [euclideanHausdorffMeasure_sphere c hr]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.2 (pow_pos hr _)).ne'
    (ENNReal.mul_pos (by exact_mod_cast finrank_pos.ne') (measure_ball_pos _ _ one_pos).ne').ne'

/-- Spheres of positive radius have positive surface measure, real form. -/
theorem measureReal_sphere_pos [Nontrivial E] (c : E) {r : ℝ} (hr : 0 < r) :
    0 < (μHE[finrank ℝ E - 1] : Measure E).real (sphere c r) :=
  ENNReal.toReal_pos (euclideanHausdorffMeasure_sphere_pos c hr).ne'
    (euclideanHausdorffMeasure_sphere_lt_top c hr).ne

omit [NormedSpace ℝ F] in
/-- A function continuous on a sphere is integrable for the surface measure. -/
theorem integrableOn_sphere_of_continuousOn (c : E) {r : ℝ} (hr : 0 < r) {f : E → F}
    (hf : ContinuousOn f (sphere c r)) : IntegrableOn f (sphere c r) μHE[finrank ℝ E - 1] := by
  obtain ⟨C, hC⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hf
  exact ⟨hf.aestronglyMeasurable isClosed_sphere.measurableSet,
    .restrict_of_bounded (C := C) (euclideanHausdorffMeasure_sphere_lt_top c hr)
      (ae_restrict_of_forall_mem isClosed_sphere.measurableSet hC)⟩

/-- **Volume of a ball versus area of its sphere**: `n vol (ball c r) = r μHE[n - 1] (sphere c r)`
for `r > 0`, `n = finrank ℝ E`. -/
theorem finrank_mul_measureReal_ball (c : E) {r : ℝ} (hr : 0 < r) :
    finrank ℝ E * (volume : Measure E).real (ball c r) =
      r * (μHE[finrank ℝ E - 1] : Measure E).real (sphere c r) := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos _ _ hr,
    euclideanHausdorffMeasure_sphere c hr, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast]
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h | h
  · simp [h]
  · rw [show r ^ finrank ℝ E = r * r ^ (finrank ℝ E - 1) by
      rw [← pow_succ', Nat.sub_add_cancel h]]
    ring

/-! ### Polar coordinates with the surface measure -/

/-- **Polar coordinates**: for integrable `f` and any centre `c`,
`∫ f = ∫_{(0,∞)} ∫_{sphere c r} f dμHE[n - 1] dr`. -/
theorem integral_eq_integral_Ioi_integral_sphere [Nontrivial E] (c : E) {f : E → F}
    (hf : Integrable f) :
    ∫ x, f x = ∫ r in Ioi (0 : ℝ), ∫ x in sphere c r, f x ∂μHE[finrank ℝ E - 1] := by
  rw [← integral_add_left_eq_self (μ := volume) f c,
    integral_eq_integral_Ioi_integral_toSphere volume (hf.comp_add_left c)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  rw [setIntegral_sphere_eq_smul _ c hr,
    integral_toSphere_eq_setIntegral_sphere fun x ↦ f (c + r • x)]

/-- **Polar coordinates for lower integrals**: for measurable `f` and any centre `c`,
`∫⁻ f = ∫⁻_{(0,∞)} ∫⁻_{sphere c r} f dμHE[n - 1] dr`. -/
theorem lintegral_eq_lintegral_Ioi_lintegral_sphere [Nontrivial E] (c : E) {f : E → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x in sphere c r, f x ∂μHE[finrank ℝ E - 1] := by
  rw [← lintegral_add_left_eq_self (μ := volume) f c,
    lintegral_eq_lintegral_Ioi_lintegral_toSphere volume
      (by fun_prop : Measurable fun x ↦ f (c + x))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  rw [setLIntegral_sphere_eq_mul _ c hr,
    lintegral_toSphere_eq_setLIntegral_sphere fun x ↦ f (c + r • x)]

/-- **Polar coordinates on a ball**: for `f` integrable on `ball c R`,
`∫_{ball c R} f = ∫_{(0,R)} ∫_{sphere c r} f dμHE[n - 1] dr`. -/
theorem setIntegral_ball_eq_integral_Ioo_integral_sphere [Nontrivial E] (c : E) {R : ℝ}
    {f : E → F} (hf : IntegrableOn f (ball c R)) :
    ∫ x in ball c R, f x =
      ∫ r in Ioo (0 : ℝ) R, ∫ x in sphere c r, f x ∂μHE[finrank ℝ E - 1] := by
  rw [← integral_indicator measurableSet_ball,
    integral_eq_integral_Ioi_integral_sphere c (hf.integrable_indicator measurableSet_ball),
    ← Iio_inter_Ioi, ← Measure.restrict_restrict measurableSet_Iio,
    ← integral_indicator measurableSet_Iio]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  by_cases hrR : r < R
  · rw [indicator_of_mem (show r ∈ Iio R from hrR)]
    refine setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ ?_
    exact indicator_of_mem (mem_ball.2 (by rw [mem_sphere.1 hx]; exact hrR)) f
  · rw [indicator_of_notMem (show r ∉ Iio R from hrR)]
    refine (setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ ?_).trans
      (integral_zero _ _)
    exact indicator_of_notMem (fun h ↦ hrR (by rw [← mem_sphere.1 hx]; exact mem_ball.1 h)) f

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- **Polar coordinates on a ball for lower integrals**: for measurable `f`,
`∫⁻_{ball c R} f = ∫⁻_{(0,R)} ∫⁻_{sphere c r} f dμHE[n - 1] dr`. -/
theorem setLIntegral_ball_eq_lintegral_Ioo_lintegral_sphere [Nontrivial E] (c : E) {R : ℝ}
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in ball c R, f x =
      ∫⁻ r in Ioo (0 : ℝ) R, ∫⁻ x in sphere c r, f x ∂μHE[finrank ℝ E - 1] := by
  rw [← lintegral_indicator measurableSet_ball,
    lintegral_eq_lintegral_Ioi_lintegral_sphere c (hf.indicator measurableSet_ball),
    ← Iio_inter_Ioi, ← Measure.restrict_restrict measurableSet_Iio,
    ← lintegral_indicator measurableSet_Iio]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  by_cases hrR : r < R
  · rw [indicator_of_mem (show r ∈ Iio R from hrR)]
    refine setLIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ ?_
    exact indicator_of_mem (mem_ball.2 (by rw [mem_sphere.1 hx]; exact hrR)) f
  · rw [indicator_of_notMem (show r ∉ Iio R from hrR)]
    refine (setLIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ ?_).trans
      (lintegral_zero)
    exact indicator_of_notMem (fun h ↦ hrR (by rw [← mem_sphere.1 hx]; exact mem_ball.1 h)) f

end PDEResLib
