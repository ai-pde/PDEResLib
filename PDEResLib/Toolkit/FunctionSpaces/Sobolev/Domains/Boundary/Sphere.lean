import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Ball
import PDEResLib.Toolkit.MeasureTheory.Integrals.PolarCoordinates
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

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
  `map_toSphere_volume` are finite, so it suffices to compare their characteristic functions
  (`Measure.ext_of_charFun`), that is, integrals of `C¹` functions `G`.
* For `C¹` `G` the divergence theorem on the unit ball (`setIntegral_divergence_ball_eq`) applied
  to `V x = G x • x` gives `∫_{S} G dμHE[n - 1] = ∫_B (n G + DG(x) x) dx`. In polar coordinates
  (`integral_eq_integral_toSphere_integral_Ioi`) the inner radial integral is
  `∫₀¹ (d/dr) (rⁿ G(r ω)) dr = G(ω)`, so the volume side is `∫_S G d(volume.toSphere)`. No cutoff
  near the origin is needed, since `G x • x` is `C¹` on all of `E`.
-/

open MeasureTheory Measure Set Metric Module
open scoped ENNReal RealInnerProductSpace ContDiff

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
    linarith
  have hcont : Continuous fun r : ℝ ↦
      r ^ (n - 1) * (n * G (r • y) + fderiv ℝ G (r • y) (r • y)) := by fun_prop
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
  set n := finrank ℝ E
  set h : E → ℝ := fun x ↦ n * G x + fderiv ℝ G x x
  have hhc : Continuous h := by fun_prop
  have hdiv := setIntegral_divergence_ball_eq (c := (0 : E)) one_pos isOpen_univ (subset_univ _)
    (V := fun x ↦ G x • x) (hG.smul contDiff_id).contDiffOn
  rw [boundaryMeasure_ball _ one_ne_zero, setIntegral_congr_fun measurableSet_ball fun x _ ↦
    trace_fderiv_smul_self ((hG.differentiable one_ne_zero) x)] at hdiv
  calc _ = ∫ x in ball (0 : E) 1, h x := by
        rw [hdiv]
        refine setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ ?_
        rw [mem_sphere_zero_iff_norm] at hx
        simp [inner_smul_left, hx]
    _ = _ := by
        rw [← integral_indicator measurableSet_ball, integral_eq_integral_toSphere_integral_Ioi
          volume ((hhc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
            ball_subset_closedBall |>.integrable_indicator measurableSet_ball)]
        congr 1 with y
        rw [← integral_radial_div hG (n := n) finrank_pos.ne' y, ← Ioi_inter_Iio,
          ← setIntegral_indicator measurableSet_Iio]
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        have hmem : r • (y : E) ∈ ball (0 : E) 1 ↔ r < 1 := by
          simp [norm_smul, abs_of_pos (mem_Ioi.1 hr)]
        by_cases h1 : r < 1 <;> simp [indicator, hmem, h1, h, n]

/-- **`volume.toSphere` is the surface measure of the unit sphere**:
`volume.toSphere.map (↑) = μHE[n - 1].restrict (sphere 0 1)`, `n = finrank ℝ E`. -/
theorem map_toSphere_volume :
    (volume : Measure E).toSphere.map ((↑) : sphere (0 : E) 1 → E) =
      (μHE[finrank ℝ E - 1] : Measure E).restrict (sphere 0 1) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hS : sphere (0 : E) 1 = ∅ := by
      ext x; simp [Subsingleton.elim x 0]
    rw [(toSphere_eq_zero_iff _).2 hE, Measure.map_zero, hS, Measure.restrict_empty]
  have : IsFiniteMeasure ((μHE[finrank ℝ E - 1] : Measure E).restrict (sphere 0 1)) := by
    rw [← boundaryMeasure_ball _ one_ne_zero]
    exact ((hasCkBoundary_ball (0 : E) 1 1).hasLipschitzBoundary le_rfl
      ).isFiniteMeasure_boundaryMeasure isBounded_ball
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hf : ContDiff ℝ 1 fun x : E ↦ Complex.exp (⟪x, t⟫ * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)).mul contDiff_const).cexp
  have hi (ν : Measure E) [IsFiniteMeasure ν] :
      Integrable (fun x : E ↦ Complex.exp (⟪x, t⟫ * Complex.I)) ν :=
    .of_bound hf.continuous.aestronglyMeasurable 1 (.of_forall fun x ↦ by simp)
  rw [charFun_apply, charFun_apply, ← integral_re_add_im (hi _), ← integral_re_add_im (hi _)]
  have hre {G : E → ℝ} (hG : ContDiff ℝ 1 G) := (integral_map (by fun_prop)
    hG.continuous.aestronglyMeasurable).trans
      (setIntegral_sphere_eq_integral_toSphere_of_contDiff hG).symm
  have h1 := hre (Complex.reCLM.contDiff.comp hf)
  have h2 := hre (Complex.imCLM.contDiff.comp hf)
  exact congr(($h1 : ℂ) + ($h2 : ℂ) * Complex.I)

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
