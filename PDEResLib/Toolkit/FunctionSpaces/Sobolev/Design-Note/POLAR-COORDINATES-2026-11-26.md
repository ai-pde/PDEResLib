# Polar coordinates and surface measure on spheres in a general `E` (design note, 2026-11-26)

Status: **approved 2026-11-26; pilot DONE 2026-11-26** (no sorry, full build green, 10435 jobs; see
"Pilot outcome" at the end). Part of the approved Laplace consolidation (batch B2), which
moves `Toolkit/PDE/ClassicalPDE/Elliptic/Laplace/` to a finite-dimensional real inner product space `E`
with Mathlib's `Δ`.

## Problem

The mean value theory and six other Laplace files use polar coordinates with the surface measure of
spheres. Today this lives only in the `EN m` setting (`Toolkit/Calculus/Integration/PolarIntegration`,
1,581 lines, proved through hemisphere graphs). On a general `E` nothing exists.

## What Mathlib provides

- `Measure.toSphere μ` (`MeasureTheory/Constructions/HaarToSphere`): a finite measure on
  `sphere (0 : E) 1` with `toSphere univ = dim E * μ (ball 0 1)`, and
  `measurePreserving_homeomorphUnitSphereProd` (`{0}ᶜ ≃ sphere × Ioi 0`, radial density `r ^ (d - 1)`).
  Only radial functions are integrated explicitly (`integral_fun_norm_addHaar`); there is no general
  polar Fubini formula.
- `μHE[d]` (`Geometry/Euclidean/Volume/Measure`): Euclidean-normalised Hausdorff measure, with
  `μHE[finrank] = volume`, scaling `euclideanHausdorffMeasure_smul₀`, isometry invariance.
- **Missing:** any link between `toSphere` and `μHE[d - 1]` on spheres; sphere areas; uniqueness of
  rotation-invariant measures; coarea; spherical averages beyond `circleAverage` on `ℂ`.

## Decisions proposed

1. **Standard surface measure:** `μHE[finrank ℝ E - 1].restrict (sphere c r)`. It equals
   `boundaryMeasure (ball c r)` (by `frontier_ball`), so it is the measure the new divergence theorem
   already uses. No new measure is defined; averages are written with Mathlib's `⨍ … ∂μHE[…]`.
   (`boundaryMeasure` uses `μHE`, not bare `μH`; the two differ by a constant Mathlib has not proved.)
2. **`toSphere` stays a computational device**, connected by one identification theorem
   `map_toSphere_volume : volume.toSphere.map (↑) = μHE[finrank ℝ E - 1].restrict (sphere 0 1)`
   (the constant is exactly 1). Existing `toSphere` users (Boltzmann `sphereMeasure`,
   `UnitSphereArea`, Calderón–Zygmund, Fourier radial files) get a bridge, not a rewrite.
3. **Route for the identification: the divergence theorem on the unit ball.** For smooth `g`, apply
   `setIntegral_divergence_ball_eq` to `V x = ψ(‖x‖) g(x / ‖x‖) • x` with a cutoff `ψ` vanishing near
   0 and `ψ 1 = 1`. The boundary side is `∫_S g dμHE`; the volume side, by the `toSphere` Fubini
   formula and the fundamental theorem of calculus, is `∫_S g d toSphere`. Conclude by uniform
   density of smooth functions on the sphere and `ext_of_forall_integral_eq_of_IsFiniteMeasure`.
   Rejected: uniqueness of rotation-invariant measures (not in Mathlib, heavy); the hemisphere-graph
   area formula (re-creates the 1,581-line EN proof). Fallback: homogeneous polynomial fields
   `V = g • x` and Stone–Weierstrass.
4. **The mean value property does not need polar coordinates.** The ball-average form
   `u c = ⨍ x in ball c r, u x` (and monotonicity of ball means for subharmonic `u`) follows from the
   divergence theorem alone, using `W z = ((‖z‖² - 1) / 2) • ∇u(c + r z)`. Prove it first; derive
   the sphere forms afterwards from the identification. Polar coordinates are still needed by
   MeanValueSmoothnessND, RepresentationFormulaND, RellichPohozaevND, HarmonicEstimatesND,
   SubharmonicMeanValueND and LogPotential2D.

## Placement

| File | Content | Imports |
|---|---|---|
| `Toolkit/MeasureTheory/Integrals/PolarCoordinates.lean` | `toSphere` Fubini formula (integral, lintegral, integrable); sphere scaling `μHE[d].restrict (sphere c r) = r ^ d • map (c + r • ·) (μHE[d].restrict (sphere 0 1))` | Mathlib only (upstreamable) |
| `Sobolev/Domains/Boundary/Sphere.lean` | `map_toSphere_volume`; polar formula with `μHE` (whole space, ball, lintegral, integrable); sphere area `= d * vol (ball)` | the divergence theorem (`Boundary/Ball`) |

The smooth-approximation lemma `exists_contDiff_near_real`, now under
`Toolkit/FunctionalAnalysis/FixedPoint/Brouwer/SmoothApprox.lean`, moves to a general Toolkit location.

## Pilot (first step)

Statements (all typecheck with `sorry` in a scratch file; the sphere scaling lemma is already proved,
about 25 lines):

```lean
theorem integral_eq_integral_toSphere_integral_Ioi [Nontrivial E] {f : E → F} (hf : Integrable f) :
    ∫ x, f x = ∫ ω : sphere (0 : E) 1,
      (∫ r in Ioi (0 : ℝ), r ^ (finrank ℝ E - 1) • f (r • (ω : E))) ∂(volume : Measure E).toSphere

theorem euclideanHausdorffMeasure_restrict_sphere (d : ℕ) (c : E) {r : ℝ} (hr : 0 < r) :
    (μHE[d] : Measure E).restrict (sphere c r) =
      ENNReal.ofReal (r ^ d) • ((μHE[d] : Measure E).restrict (sphere 0 1)).map (fun ω => c + r • ω)

theorem map_toSphere_volume :
    (volume : Measure E).toSphere.map (↑) = (μHE[finrank ℝ E - 1] : Measure E).restrict (sphere 0 1)

theorem integral_eq_integral_Ioi_integral_sphere (c : E) {f : E → F} (hf : Integrable f) :
    ∫ x, f x = ∫ r in Ioi (0 : ℝ), ∫ x in sphere c r, f x ∂μHE[finrank ℝ E - 1]
```

Success criterion: `map_toSphere_volume` proved without `sorry` (the only real risk: smoothness of
the cutoff field and the density step).

## Effort

About 430 lines bottom-up for everything above (pilot about 250–300), **650–820 calibrated**. The mean
value batch is extra.

## What becomes obsolete

After the mean value batch moves to `E`: `PolarIntegration.lean` (1,581 lines; its only PDEResLib
importer is `MeanValuePropertyND`) and `GraphHausdorffMeasure/SurfaceIntegration.lean` (247 lines).
`RnGraphHausdorffMeasure*` (2,366 lines) and `BallBoundaryND` (473) stay until the `EN` divergence
framework is retired. `RadialSymmetryFourierInverse.integral_eq_toSphere_mul` and the inline polar
computation in `SingularIntegralHolderWholeSpace` can be refactored onto the new Fubini formula.

## Pilot outcome (2026-11-26)

- Files: `Toolkit/MeasureTheory/Integrals/PolarCoordinates.lean` (200 lines, Mathlib imports only) and
  `Sobolev/Domains/Boundary/Sphere.lean` (265 lines). `exists_contDiff_near_real` and its file
  moved to `Toolkit/Calculus/Cutoffs/SmoothApprox.lean` (namespace now `PDEResLib`).
- §3 simplified: no cutoff `ψ` and no normalisation `x / ‖x‖` were needed. `V x = G x • x` is `C¹`
  on `E`, `div V = n G + DG(x) x`, and the radial integrand is `(d/dr)(rⁿ G(rω))`; the fundamental
  theorem of calculus on `[0, 1]` gives `G ω`. The Stone–Weierstrass fallback was not needed.
- Statement changes from the draft: P4 (`integral_eq_integral_Ioi_integral_sphere`) needs
  `[Nontrivial E]` (the draft is false for `E = 0`: spheres of radius `r > 0` are empty); P1 holds for
  any additive Haar measure on a finite-dimensional normed space; the sphere scaling lemma takes a
  general `d`.
- Extras done: lintegral versions, integrability iff, `boundaryMeasure_ball`, `toSphere` bridges,
  sphere area `μHE[d-1](sphere c r) = r^(d-1) · d · vol(ball 0 1)`, ball version on `Ioo 0 R`.
- Size: 465 lines for nearly the whole scope above (estimate 430 bottom-up / 650–820 calibrated).
- Next: the mean value batch (B3) on `E`; then `PolarIntegration.lean` and
  `GraphHausdorffMeasure/SurfaceIntegration.lean` become obsolete.
