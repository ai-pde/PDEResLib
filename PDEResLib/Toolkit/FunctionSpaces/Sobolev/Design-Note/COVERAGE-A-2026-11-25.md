# Sobolev Core coverage audit, part A (25 November 2026)

Scope: the headline (`Y`) and definition (`def`) rows of `tools/sobolev-coverage.tsv` whose old
folder is `Fractional/`, `Embeddings/`, `Traces/` or `Extension/` (841 rows), checked against
everything under `Core/`. The row-by-row result is `COVERAGE-A-2026-11-25.tsv` (same folder).
Read-only audit: no Lean file and no ledger row was changed, nothing was built.

Statuses: `covered` (Core has the same or a more general statement), `covered-corollary` (a few
lines from Core results), `superseded` (old-convention plumbing, coordinate wrappers, proof
internals of a replaced route, generic helpers now in Mathlib), `deferred` (user-deferred items),
`missing`.

## 1. Counts

### By old folder

| Folder | Old lines (files) | Rows | covered | covered-corollary | superseded | deferred | missing |
|---|---|---|---|---|---|---|---|
| Fractional | 20,428 (60) | 344 | 218 | 8 | 74 | 0 | 44 |
| Embeddings | 16,240 (42) | 280 | 119 | 11 | 126 | 0 | 24 |
| Traces | 6,923 (23) | 119 | 16 | 7 | 26 | 0 | 70 |
| Extension | 5,231 (8) | 98 | 16 | 4 | 8 | 0 | 70 |
| **Total** | **48,822 (133)** | **841** | **369** | **30** | **234** | **0** | **208** |

By row kind: headline theorems (`Y`, 585 rows): 295 covered, 29 covered-corollary, 132
superseded, 129 missing. Definitions (`def`, 256 rows): 74 covered, 1 covered-corollary, 102
superseded, 79 missing (almost all of these are internals of the missing extension and trace
operators).

No row is `deferred`: none of the four folders contains TimeDependent (R13) or H^{s,p}, p ≠ 2
(R14) material, and the old layer never had the sharp measure-density fractional extension (its
Lipschitz-domain extension is covered by `WspSpace.exists_extension_of_hasLipschitzBoundary`).

### By old file

Columns: old file, old lines (`wc -l`), audited rows, covered, covered-corollary, superseded,
missing. Files with no `Y`/`def` rows: `Fractional/All.lean` (16 lines), `Traces/ZeroTraceSpaces.lean`
(9), and `Traces/TraceInequalityDivergence.lean` (387; all 15 rows flagged `N`, see §3).

| File | Lines | Rows | cov | cor | sup | miss |
|---|---|---|---|---|---|---|
| Embeddings/ConeAveragingEmbedding.lean | 848 | 4 | 4 | 0 | 0 | 0 |
| Embeddings/ConeAveragingEmbeddingHolder.lean | 648 | 6 | 4 | 0 | 2 | 0 |
| Embeddings/ConeAveragingEmbeddingLp.lean | 800 | 16 | 6 | 0 | 10 | 0 |
| Embeddings/ContinuousWeakDerivativesCkRep.lean | 375 | 1 | 1 | 0 | 0 | 0 |
| Embeddings/DifferentiableAEW1p.lean | 517 | 1 | 1 | 0 | 0 | 0 |
| Embeddings/GagliardoNirenbergSobolev.lean | 390 | 11 | 7 | 0 | 4 | 0 |
| Embeddings/GagliardoNirenbergSobolevEndpoint.lean | 191 | 4 | 4 | 0 | 0 | 0 |
| Embeddings/GagliardoNirenbergSobolevPlane.lean | 334 | 10 | 9 | 0 | 1 | 0 |
| Embeddings/GagliardoNirenbergSobolevWkp.lean | 368 | 8 | 7 | 0 | 1 | 0 |
| Embeddings/GeneralSobolevEmbeddingC1Domain.lean | 580 | 2 | 0 | 0 | 0 | 2 |
| Embeddings/GradientInterpolationH2.lean | 475 | 7 | 3 | 0 | 4 | 0 |
| Embeddings/GradientInterpolationLp.lean | 686 | 13 | 3 | 0 | 9 | 1 |
| Embeddings/GradientInterpolationLpClassical.lean | 732 | 17 | 7 | 0 | 10 | 0 |
| Embeddings/H1LinftyOneDim.lean | 223 | 2 | 2 | 0 | 0 | 0 |
| Embeddings/HardyInequalityBall.lean | 485 | 6 | 2 | 0 | 4 | 0 |
| Embeddings/HardyInequalityBallH1.lean | 659 | 6 | 0 | 0 | 0 | 6 |
| Embeddings/HardyInequalityWholeSpace.lean | 170 | 1 | 1 | 0 | 0 | 0 |
| Embeddings/HolderSobolevPairing.lean | 318 | 10 | 6 | 0 | 4 | 0 |
| Embeddings/L1EmbeddingFiniteMeasure.lean | 129 | 8 | 0 | 0 | 8 | 0 |
| Embeddings/LipschitzInW12Ball.lean | 266 | 2 | 0 | 1 | 0 | 1 |
| Embeddings/LipschitzRepresentativeC1Domain.lean | 150 | 6 | 0 | 2 | 4 | 0 |
| Embeddings/LipschitzRepresentativeLipschitzDomain.lean | 114 | 1 | 1 | 0 | 0 | 0 |
| Embeddings/LipschitzRepresentativeWinfty.lean | 217 | 7 | 2 | 1 | 4 | 0 |
| Embeddings/LipschitzW1inftyC1Domain.lean | 239 | 4 | 0 | 0 | 1 | 3 |
| Embeddings/LogLogSobolevC1Domain.lean | 136 | 9 | 4 | 1 | 4 | 0 |
| Embeddings/LogLogSobolevCounterexample.lean | 863 | 21 | 8 | 0 | 13 | 0 |
| Embeddings/LowerOrderInclusion.lean | 379 | 13 | 4 | 0 | 9 | 0 |
| Embeddings/MorreyEstimateC1Domain.lean | 469 | 4 | 3 | 0 | 0 | 1 |
| Embeddings/MorreyHolderEstimate.lean | 665 | 4 | 3 | 0 | 1 | 0 |
| Embeddings/MorreyInequalityCc.lean | 218 | 1 | 1 | 0 | 0 | 0 |
| Embeddings/MorreyInequalityWkp.lean | 251 | 5 | 4 | 0 | 1 | 0 |
| Embeddings/MorreyInequalityWkpEuclidean.lean | 127 | 4 | 1 | 1 | 2 | 0 |
| Embeddings/MorreyLittleOSecondDifference.lean | 476 | 9 | 4 | 1 | 3 | 1 |
| Embeddings/MorreyLocalEstimate.lean | 439 | 1 | 1 | 0 | 0 | 0 |
| Embeddings/MorreyLocalEstimateWkp.lean | 475 | 7 | 3 | 0 | 4 | 0 |
| Embeddings/RieszPotentialEstimateBall.lean | 313 | 4 | 2 | 0 | 2 | 0 |
| Embeddings/SegmentLipschitzRepresentativeWinfty.lean | 201 | 3 | 3 | 0 | 0 | 0 |
| Embeddings/SobolevEmbeddingC0C1Domain.lean | 208 | 6 | 2 | 0 | 1 | 3 |
| Embeddings/SobolevEmbeddingDomainEN.lean | 161 | 5 | 0 | 1 | 2 | 2 |
| Embeddings/SobolevEmbeddingEuclideanBall.lean | 361 | 10 | 2 | 2 | 2 | 4 |
| Embeddings/SobolevLineBridge.lean | 201 | 9 | 1 | 0 | 8 | 0 |
| Embeddings/SobolevOneDim.lean | 383 | 12 | 3 | 1 | 8 | 0 |
| Extension/CompactSupportInW0.lean | 213 | 6 | 4 | 1 | 1 | 0 |
| Extension/ExtensionGluing.lean | 103 | 3 | 0 | 0 | 1 | 2 |
| Extension/HalfSpaceHigherReflection.lean | 863 | 19 | 0 | 0 | 0 | 19 |
| Extension/HkExtensionOperatorSmoothDomain.lean | 873 | 20 | 0 | 0 | 0 | 20 |
| Extension/ReflectionExtensionElem.lean | 379 | 11 | 0 | 0 | 0 | 11 |
| Extension/SobolevExtensionBall.lean | 1779 | 16 | 6 | 0 | 3 | 7 |
| Extension/SobolevExtensionC1Domain.lean | 760 | 14 | 1 | 2 | 0 | 11 |
| Extension/ZeroExtensionW0.lean | 261 | 9 | 5 | 1 | 3 | 0 |
| Fractional/Basic.lean | 336 | 20 | 19 | 0 | 1 | 0 |
| Fractional/ConcentratingBumpSobolev.lean | 158 | 7 | 4 | 2 | 1 | 0 |
| Fractional/Density.lean | 407 | 7 | 5 | 0 | 2 | 0 |
| Fractional/Domain.lean | 374 | 19 | 18 | 0 | 1 | 0 |
| Fractional/FractionalEmbeddingContinuousRep.lean | 361 | 5 | 4 | 0 | 0 | 1 |
| Fractional/FractionalEmbeddingIntegerOrderFractionalGain.lean | 238 | 2 | 0 | 0 | 1 | 1 |
| Fractional/FractionalEmbeddingIntegerOrderHighExponent.lean | 212 | 6 | 0 | 0 | 4 | 2 |
| Fractional/FractionalEmbeddingIntegerOrderLowExponent.lean | 149 | 5 | 2 | 0 | 2 | 1 |
| Fractional/FractionalEmbeddingIntegerOrderMultiDerivative.lean | 252 | 8 | 0 | 0 | 6 | 2 |
| Fractional/FractionalEmbeddingLowOrderLinfty.lean | 303 | 5 | 2 | 0 | 0 | 3 |
| Fractional/FractionalEmbeddingSharpSlobodeckij.lean | 373 | 7 | 1 | 0 | 4 | 2 |
| Fractional/FractionalEmbeddingTopOrderH1.lean | 126 | 2 | 0 | 0 | 1 | 1 |
| Fractional/FractionalEmbeddingTopOrderHolder.lean | 429 | 4 | 1 | 1 | 0 | 2 |
| Fractional/FractionalEmbeddingTopOrderHolderGain.lean | 690 | 6 | 0 | 0 | 0 | 6 |
| Fractional/FractionalEmbeddingTopOrderL2.lean | 171 | 4 | 1 | 0 | 2 | 1 |
| Fractional/FractionalEmbeddingTopOrderLinfty.lean | 634 | 5 | 1 | 0 | 0 | 4 |
| Fractional/FractionalEmbeddingTopOrderLq.lean | 468 | 4 | 0 | 0 | 2 | 2 |
| Fractional/FractionalEmbeddingW1qSlobodeckij.lean | 217 | 4 | 0 | 0 | 1 | 3 |
| Fractional/FractionalHolderLipschitz.lean | 467 | 3 | 0 | 0 | 0 | 3 |
| Fractional/FractionalRellichLipschitz.lean | 120 | 2 | 2 | 0 | 0 | 0 |
| Fractional/FractionalRellichLipschitzShift.lean | 279 | 5 | 3 | 0 | 2 | 0 |
| Fractional/FractionalRellichMollification.lean | 572 | 6 | 3 | 0 | 3 | 0 |
| Fractional/FractionalSourceLinftyLipschitz.lean | 447 | 3 | 2 | 1 | 0 | 0 |
| Fractional/FractionalSourceLqLipschitz.lean | 201 | 3 | 2 | 0 | 1 | 0 |
| Fractional/FractionalSourceSlobodeckijLipschitz.lean | 724 | 5 | 2 | 0 | 0 | 3 |
| Fractional/H1LqLipschitz.lean | 99 | 1 | 1 | 0 | 0 | 0 |
| Fractional/H1SlobodeckijLipschitz.lean | 669 | 2 | 1 | 1 | 0 | 0 |
| Fractional/H2LqLipschitz.lean | 170 | 2 | 0 | 0 | 1 | 1 |
| Fractional/HarmonicExtension/FourierRep.lean | 338 | 4 | 4 | 0 | 0 | 0 |
| Fractional/HarmonicExtension/HarmonicExtension.lean | 345 | 5 | 4 | 0 | 1 | 0 |
| Fractional/HarmonicExtension/Prelim.lean | 194 | 7 | 7 | 0 | 0 | 0 |
| Fractional/HarmonicExtension/Slices.lean | 351 | 7 | 7 | 0 | 0 | 0 |
| Fractional/HkLqLipschitz.lean | 270 | 3 | 1 | 0 | 1 | 1 |
| Fractional/Indicator.lean | 338 | 5 | 4 | 0 | 1 | 0 |
| Fractional/Interpolation.lean | 309 | 6 | 5 | 0 | 1 | 0 |
| Fractional/L2.lean | 382 | 8 | 7 | 0 | 1 | 0 |
| Fractional/LipschitzExtension/LipschitzExtension.lean | 116 | 3 | 3 | 0 | 0 | 0 |
| Fractional/LipschitzExtension/Pullback.lean | 290 | 5 | 5 | 0 | 0 | 0 |
| Fractional/LipschitzExtension/Reflection.lean | 253 | 5 | 1 | 0 | 4 | 0 |
| Fractional/Localization.lean | 351 | 6 | 6 | 0 | 0 | 0 |
| Fractional/PoissonExtension/PoissonExtension.lean | 752 | 16 | 16 | 0 | 0 | 0 |
| Fractional/SlobodeckijBanach.lean | 406 | 19 | 17 | 0 | 2 | 0 |
| Fractional/SlobodeckijBumpFinite.lean | 310 | 4 | 2 | 0 | 2 | 0 |
| Fractional/SlobodeckijDomain.lean | 186 | 9 | 4 | 0 | 5 | 0 |
| Fractional/SlobodeckijL2Interpolation.lean | 318 | 5 | 5 | 0 | 0 | 0 |
| Fractional/SlobodeckijLipschitzBound.lean | 302 | 6 | 1 | 1 | 4 | 0 |
| Fractional/SlobodeckijLipschitzMultiplier.lean | 252 | 4 | 4 | 0 | 0 | 0 |
| Fractional/SlobodeckijLowerExponent.lean | 381 | 6 | 3 | 1 | 2 | 0 |
| Fractional/SlobodeckijMeasurePreservingPullback.lean | 172 | 3 | 2 | 0 | 1 | 0 |
| Fractional/SlobodeckijNearPartAbstract.lean | 218 | 1 | 1 | 0 | 0 | 0 |
| Fractional/SlobodeckijNearPartBallRoom.lean | 464 | 2 | 0 | 0 | 0 | 2 |
| Fractional/SlobodeckijScaling.lean | 158 | 4 | 4 | 0 | 0 | 0 |
| Fractional/SlobodeckijSeminormFourier.lean | 479 | 11 | 9 | 0 | 2 | 0 |
| Fractional/SlobodeckijSmoothMultiplier.lean | 254 | 8 | 5 | 1 | 2 | 0 |
| Fractional/SlobodeckijTranslationEstimate.lean | 315 | 3 | 3 | 0 | 0 | 0 |
| Fractional/SobolevInequality.lean | 595 | 13 | 10 | 0 | 3 | 0 |
| Fractional/W1pLinftyLipschitz.lean | 335 | 3 | 2 | 0 | 0 | 1 |
| Fractional/W1pSlobodeckijLipschitz.lean | 857 | 2 | 2 | 0 | 0 | 0 |
| Fractional/WkpLqLipschitz.lean | 475 | 9 | 0 | 0 | 7 | 2 |
| Traces/FlatTraceDomainsEN.lean | 215 | 10 | 0 | 0 | 0 | 10 |
| Traces/HalfLineTraceInequality.lean | 191 | 5 | 5 | 0 | 0 | 0 |
| Traces/NormalDerivativeTraceEN.lean | 135 | 4 | 0 | 0 | 1 | 3 |
| Traces/TraceGreenFormulaEN.lean | 304 | 5 | 0 | 0 | 0 | 5 |
| Traces/TraceInequality.lean | 580 | 1 | 0 | 0 | 1 | 0 |
| Traces/TraceInequalityBall.lean | 252 | 1 | 0 | 0 | 0 | 1 |
| Traces/TraceInequalityCylinder.lean | 149 | 2 | 0 | 0 | 1 | 1 |
| Traces/TraceInequalityCylinderEN.lean | 203 | 3 | 0 | 0 | 1 | 2 |
| Traces/TraceInequalityLp.lean | 685 | 4 | 3 | 0 | 0 | 1 |
| Traces/TraceIntegrationByPartsLp.lean | 443 | 9 | 0 | 0 | 5 | 4 |
| Traces/TraceOperatorEN.lean | 460 | 26 | 0 | 0 | 7 | 19 |
| Traces/TraceOperatorH1Full.lean | 79 | 5 | 0 | 0 | 1 | 4 |
| Traces/TraceOperatorLpC1Domain.lean | 375 | 4 | 0 | 0 | 0 | 4 |
| Traces/TracePairingVolumeEN.lean | 627 | 8 | 1 | 0 | 2 | 5 |
| Traces/TracePoincareCompactEmbedding.lean | 356 | 5 | 4 | 1 | 0 | 0 |
| Traces/TracePoincareDivergence.lean | 255 | 5 | 0 | 0 | 0 | 5 |
| Traces/TraceZeroPoincareLipschitzDomain.lean | 104 | 4 | 0 | 1 | 0 | 3 |
| Traces/TraceZeroPoincareLp.lean | 173 | 3 | 0 | 1 | 2 | 0 |
| Traces/TraceZeroW0LpC1Domain.lean | 428 | 3 | 0 | 0 | 0 | 3 |
| Traces/ZeroTraceContinuousRep1D.lean | 248 | 7 | 2 | 1 | 4 | 0 |
| Traces/ZeroTraceGradientH2.lean | 265 | 5 | 1 | 3 | 1 | 0 |

## 2. Missing items, by theme

"Old lines" is the size of the old code that would have to be ported (whole files where the file
is missing, estimated parts otherwise). Port ratio so far has been about 1.0 and Core already has
much of the generic machinery, so the new code should be 0.6–1.0× the old lines; by the
calibration rule (bottom-up estimates ran 1.5–1.9× low) budget toward the upper end.

| # | Theme | Rows | Old lines | New lines (bottom-up → calibrated) |
|---|---|---|---|---|
| T | Traces on C¹/Lipschitz domains | 70 | ≈ 5.7k | 3.5–5k → 5–8k |
| E2 | W^{1,p} and Hᵏ extension operators | 71 | ≈ 4.5k | 2.5–3.5k → 4–6k |
| L2 | Compact embedding H^t(Ω) ⋐ W^{s,q}(Ω) and its regimes | 36 | ≈ 5.2k | 2–3k → 3–5k |
| D | Higher-order (k ≥ 2) integer embeddings on domains | 7 | ≈ 1.6k | 0.4–0.7k → 0.6–1.2k |
| H | Hölder / continuity up to the boundary on domains | 7 | ≈ 0.9k | 0.5–0.8k → 0.8–1.4k |
| F | Lipschitz ⇒ W^{1,∞} | 4 | ≈ 0.5k | 0.15–0.25k → 0.25–0.45k |
| G | Hardy inequality on a ball without support condition | 6 | ≈ 0.66k | 0.4–0.5k → 0.6–0.9k |
| P | Lᵖ gradient interpolation on W^{2,p} ∩ W₀^{1,p}, p > 2 | 1 | ≈ 0.3k | 0.2–0.3k → 0.3–0.5k |
| B | Boundary C² representative gluing | 2 | ≈ 0.15k (+ part B) | 0.1–0.2k |
| X | Exercise-level singular lower bounds on the ball | 4 | ≈ 0.15k | 0.1–0.15k |
| | **Total** | **208 rows** | **≈ 19.7k** | **≈ 10–14k → 15–24k** |


### T. Traces (needs the trace design note; R1/Q6 deferred Lipschitz traces)

Nothing of the trace operator exists in Core; only the half-line inequalities
(`Fractional/Extension/Slices.lean`) and the H^{1/2} half-space trace
(`homogeneousSobolevENorm_trace_sq_le`) are there.
- Flat model: cylinder and half-ball domains, flat restriction, flat trace of continuous
  functions, cylinder trace inequality without compact support (`FlatTraceDomainsEN`,
  `TraceInequalityCylinder(EN)`; ≈ 0.6k).
- Trace inequalities (L², Lᵖ, half-space, chart, sphere, divergence-based): `TraceInequality`,
  `TraceInequalityLp`, `TraceInequalityBall`, `TraceInequalityDivergence` (≈ 1.9k). Their
  theorems are flagged `N` in the ledger (rows 4936–5029), so the ledger under-counts this theme.
- Operators: H¹ trace on C¹ domains (`TraceOperatorEN`, `TraceOperatorH1Full`), W^{1,p} trace
  theorem (Evans 5.5 Thm 1, `TraceOperatorLpC1Domain`), W₀^{1,p} = ker(trace) (Evans 5.5 Thm 2,
  `TraceZeroW0LpC1Domain`), normal-derivative trace on H² (`NormalDerivativeTraceEN`) (≈ 1.8k).
- Gauss–Green and integration by parts with traces, boundary pairing, volume form, unit
  transversal field on C² domains, surface Jacobian (`TraceIntegrationByPartsLp`,
  `TraceGreenFormulaEN`, `TracePairingVolumeEN`; ≈ 1.4k).
- Trace Poincaré (divergence identity) and Poincaré with zero trace on a boundary part of positive
  measure on Lipschitz domains (`TracePoincareDivergence`, row 5171; ≈ 0.35k).
- Prerequisite not in Core: surface measure on graph boundaries (Hausdorff measure, area formula
  for Lipschitz/C¹ graphs) and the divergence theorem on C¹ domains.

### E2. Extension operators (only the fractional 0 < s < 1 Lipschitz extension exists)

- W^{1,p} extension on bounded C¹ domains with support in a given V ⊇ Ω̄ (Evans 5.4,
  `SobolevExtensionC1Domain.exists_extension_operator`) and its boundary pieces (≈ 0.65k).
- Flat W^{1,p} even reflection across a hyperplane (`ReflectionExtensionElem`, ≈ 0.38k) and
  gluing of local extension pieces (`ExtensionGluing`, ≈ 0.1k).
- Extension from the unit cube and from the unit ball (`SobolevExtensionBall`, ≈ 1.5k of 1.8k;
  also needed by `MorreyLittleOSecondDifference.exists_extension_W1p_ball`, row 2329).
- Hᵏ extension on smooth (target: `HasCkBoundary k`) bounded domains, via higher-order
  (Babich/Hestenes) reflection with Vandermonde coefficients (`HalfSpaceHigherReflection`,
  `HkExtensionOperatorSmoothDomain`; ≈ 1.7k), including C^N representatives up to a flat boundary
  (row 2841).
- Reusable in Core: `reflectAlong` (`Domains/Graph/Flatten.lean`), the atlas partition and `foldMap`
  of `Fractional/LipschitzExtension/Reflection.lean` (STATUS queue: move to `Domains/` when E2 is
  built), `Calculus/Approximation/SegmentCondition.lean` (density up to the boundary).

### L2. Compact embedding H^t(Ω) ⋐ W^{s,q}(Ω) (Design-Note/FRACTIONAL-DESIGN.md wave L2, not started)

Core has W^{k+σ,p} ⋐ W^{k,p} (same p) on cone, Lipschitz and convex domains, the convergence
reductions (`Fractional/Convergence.lean`), interpolation and the Lyapunov L^∞ bound, but no
cross-exponent compact inclusion and no `WspSpace.isCompactOperator_inclusion`.
- The 13 regime files (`FractionalEmbedding{IntegerOrder*,LowOrderLinfty,SharpSlobodeckij,
  TopOrder*,W1qSlobodeckij}`; 4.26k): rows 3662, 3670–3671, 3676, 3685–3686, 3690, 3692–3693,
  3700, 3702, 3704, 3710–3718, 3722, 3725–3728, 3737–3738, 3740–3742, 4140. Their
  `TendstoWsq` form is gone (R6), so they become one compact-operator theorem plus regime lemmas.
- Lyapunov embedding W^{θ,p} ∩ L^{q₂} ⊂ W^{σ,q} on Lipschitz domains and the cone-cover near part
  from a ball translation estimate (rows 3795, 3798, 3800, 4022, 4023; ≈ 0.9k). Core has
  `HasBallTranslationEstimate.interp` and the shift-cover near part only.
- Overlaps D and H (the regime files contain W^{k,p} ⊂ L^∞ and Morrey W^{K,p} ⊂ C^{0,α} on
  Lipschitz domains, rows 3713, 3714, 3725).

### D. Higher-order integer embeddings on domains

Core's domain embeddings (`HasConeCondition.exists_eLpNorm_le(_enorm)`, `…_top_le`,
`…_sobolevConjugate_le`) are first order (k = 1) only.
- W^{k,p}(Ω) ⊂ L^q for k ≥ 2 on bounded Lipschitz/cone Ω (rows 3814, 3819, 4139, 1875), incl.
  W^{2,2} ⊂ L^∞ for n ≤ 3 (row 4108) and W^{k,p} ⊂ L^∞ for kp > n (row 3725, counted under L2).
- W^{k,p}(Ω) ⊂ W^{1,q}(Ω) bootstrapping (row 2360) and W^{k-1,p*} membership.
- General supercritical embedding W^{k,p}(Ω) ⊂ C^{k−⌊n/p⌋−1,γ}(Ω̄) (row 1881; whole space done:
  `MemWkp.exists_contDiff_holder`).
- Natural home: `Core/Embeddings/ConeHigherOrder.lean` (iterate the k = 1 cone embedding on
  `weakIteratedFDeriv`); the Lipschitz forms are 2-line wrappers.

### H. Hölder and continuity up to the boundary

Core has the local results (`MemWkp.exists_continuousOn_ae_eq`, local Hölder on balls), Lipschitz
representatives on Lipschitz domains for p = ∞, and the L^∞ bounds; it has no Hölder norm bound
on Ω̄ for p < ∞.
- Morrey on bounded C¹/Lipschitz domains with Hölder-norm bound (row 2267) and continuous
  representative on E for W^{1,q}, q > n (row 2361).
- Hᵣ(Ω), 2r > n, continuous representative (row 2362; consumers include
  `PDE/Equations/Elliptic/NeumannHsProblem.lean` and
  `PDE/Regularity/Elliptic/DirichletLaplaceLinftyLowDim.lean`), and its fractional form
  W^{r,2}(Ω) ⊂ C⁰ (row 3660).
- Fractional Hölder embedding W^{θ,p}(Ω) ⊂ C^{0,θ−n/p} on cone/Lipschitz domains (rows
  3744–3746; Design-Note/FRACTIONAL-DESIGN.md §9 status table: "Hölder — to do").

### F. Lipschitz ⇒ W^{1,∞}

No Core statement that a Lipschitz function on an open set lies in W^{1,∞} (or W^{1,p} on bounded
sets). Rows 2088, 2109, 2110, 2111 (the converse half of 2111 is
`exists_lipschitzOnWith_ae_eq_top`). Consumers: `Problems/GraduateTrain/Problem467.lean`
(through `LipschitzInW12Ball`), the Evans chapter-5 index. Natural home:
`Core/Embeddings/Representatives/Lipschitz.lean` (Rademacher from Mathlib plus integration by parts).

### G. Hardy on a ball without a support condition (REVIEW §5 item 5)

Rows 2045, 2047–2049, 2051, 2053 (`HardyInequalityBallH1`; consumer Problem1352). Needs the
divergence theorem on balls. Core has the whole-space and compact-support-in-ball forms.

### P. Lᵖ gradient interpolation for p > 2 (REVIEW §5 item 4)

Row 1958. Core's `MemWkpZero.eLpNorm_weakFDeriv_le` assumes u ∈ W₀^{2,p}, stronger than the
old W^{2,p} ∩ W₀^{1,p}. The old p > 2 result was itself conditional on the unproved
`PowerFieldWeakDivergence` hypothesis, so only the p = 2 case (covered) was ever unconditional.

### B. Boundary C² representative gluing

Rows 2367, 2368 (`SobolevEmbeddingDomainEN`): a C² representative on Ω̄ from local boundary C²
representatives. Used by old `Domains/BoundaryC2Representative.lean` (part B of the audit).

### X. Exercise-level singular lower bounds on the ball

Rows 2384, 2386, 2387, 2389 (`SobolevEmbeddingEuclideanBall`): second-difference inequality for
|x|^b and "W^{1,p}(B) contains no function ≥ c|x − y|^{−a} unless a < n/p − 1" (consumer
Problem1348). Small; could also stay with the problem file as a local lemma.

## 3. Surprises and remarks

1. **No contradiction found** between the status documents and Core: every result that
   `STATUS-2026-11-22.md`, `REVIEW-2026-11-24.md` and the Fractional §9 status table call done
   was found (cone and Lipschitz Rellich, HLS and the critical cone embedding, fractional cone
   embedding including q = ∞, Lipschitz fractional extension and density, W^{1,p} ⊂ W^{σ,p} on
   Lipschitz domains, the log-log counterexample, the local Morrey results, the Lipschitz
   representative on Lipschitz domains). The two items they list as open (Hardy on a ball
   without support, Lᵖ gradient interpolation p > 2) are indeed open.
2. **Domain embeddings stop at first order.** The cone-condition embeddings are for W^{1,p}
   only; every k ≥ 2 domain embedding of the old layer (theme D) and all Hölder bounds up to
   the boundary (theme H) are missing. The `exists_continuous_rep_of_mem_Hk` row alone has
   consumers in `PDE/Equations` and `PDE/Regularity`.
3. **`HasCkBoundary` is used only for density.** No extension, trace or regularity theorem in
   Core is stated for C¹ or Cᵏ domains yet; all old C¹-domain results outside density are
   missing (themes T, E2, H).
4. **Lipschitz ⇒ W^{1,∞} is absent** although its converse
   (`exists_lipschitzOnWith_ae_eq_top`) is in Core.
5. **Ledger headline flags under-count traces.** The main trace inequalities
   (`TraceInequality`, `TraceInequalityLp`, `TraceInequalityBall`, `TraceInequalityDivergence`,
   about 1.9k lines) are flagged `N`; they are needed for theme T and are included in its size.
6. **The fractional space is narrower in one respect (by decision R6).** Old `WOn` lived on any
   measurable set, Core's `WspSpace` on `Opens` (the seminorm `fracDiffENorm` still takes any
   `Set`). Recorded as covered; consumers that used `WOn` on non-open sets
   (`CV2010_GPT/Drift` uses `WOn.seminormOn_lt_top`) should be checked at migration.
7. **Old `TendstoWsq` assembly (theme L2) is the largest single gap in Fractional.** About
   two thirds of the remaining Fractional rows are L2 regime lemmas; ported as one compact
   operator theorem they should shrink considerably.
8. **Abstract hypotheses replaced by concrete domain classes.** Old results stated under
   `CompactEmbeddingH1L2`/`CompactEmbeddingW1pLp` hypotheses (trace Poincaré) are covered by
   `Poincare/Compactness/Abstract.lean` plus the cone/Lipschitz Rellich theorems (R2 decision:
   `Abstract.lean` kept as an internal tool).
