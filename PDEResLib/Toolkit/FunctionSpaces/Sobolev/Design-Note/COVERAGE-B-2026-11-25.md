# Sobolev coverage audit, part B (25 November 2026)

Audit of the old Sobolev layer against `Sobolev/`, part B: the old folders `Approximation`, `Basic`, `Calculus`, `Classical`, `Compactness`, `DifferenceQuotients`, `Domains`, `Euclidean`, `FourierHs`, `Generalized`, `Poincare`, `SpectralBasis`, `TimeDependent`, `Torus`, `Weighted`, `WeakDerivatives`, plus the ledger rows with `source = Rev` (`Toolkit/RevFoundations`, `Toolkit/RevBasis`). Part A (`Fractional`, `Embeddings`, `Traces`, `Extension`) is audited separately.

Every ledger row of `tools/sobolev-coverage.tsv` in scope with `headline = Y` or `def` is classified in `COVERAGE-B-2026-11-25.tsv` (same folder; columns `id folder file name kind headline status core_names note`). Names are in namespace `PDEResLib` unless marked Mathlib. Statuses:

* **covered**: Core (or Mathlib, as used by Core) has the same or a more general statement;
* **covered-corollary**: follows in a line or two from the named Core results but is not stated;
* **superseded**: not needed in Core (old coordinates `EN m`/`toPi`/`Fin d → ℝ`, old duplicate definitions `WkpU`/`HkU`/`HsSpace`/`Hkw`/`HasBesselRep`, old chart structures, `dirDL`, convention bridges, proof internals of a replaced route);
* **deferred**: R13 (TimeDependent, and the time-dependent parabolic embedding in `Classical`), R14 (H^{s,p}, p ≠ 2: `BesselPotentialLp`, `BesselSpacesLp`);
* **missing**: none of the above.

Method: per old file, the headline statements were compared with Core declarations found by name and keyword search; hypotheses were compared where the match was not evident. For `Basic`, `WeakDerivatives`, `Classical` and `Euclidean` the `Y` rows start from `Core/MIGRATION-Basic-WeakDerivatives-Classical-Euclidean.md` (its "Superseded"/"Ported" → covered, "Bridge/convention" → superseded) and every row it lists as "Missing, deferred" or "Blocked" was re-checked against current Core; its `def` rows were classified here.

## 1. Totals

| | covered | covered-corollary | superseded | deferred | missing | total |
|---|---|---|---|---|---|---|
| headline `Y` | 659 | 53 | 162 | 54 | 29 | 957 |
| headline `def` | 159 | 6 | 388 | 30 | 10 | 593 |
| **all** | **818** | **59** | **550** | **84** | **39** | **1550** |

## 2. Counts per old folder

Old lines are `wc -l` of the old files that carry at least one audited row.

| folder | files | old lines | covered | covered-corollary | superseded | deferred | missing | total |
|---|---|---|---|---|---|---|---|---|
| `Approximation` | 21 | 6,676 | 59 | 7 | 31 | 0 | 0 | 97 |
| `Basic` | 14 | 4,621 | 59 | 3 | 104 | 4 | 3 | 173 |
| `Calculus` | 18 | 5,156 | 71 | 12 | 51 | 0 | 0 | 134 |
| `Classical` | 15 | 3,611 | 38 | 0 | 36 | 2 | 0 | 76 |
| `Compactness` | 20 | 5,969 | 58 | 10 | 16 | 0 | 9 | 93 |
| `DifferenceQuotients` | 3 | 1,644 | 9 | 0 | 9 | 0 | 0 | 18 |
| `Domains` | 19 | 6,543 | 38 | 11 | 96 | 0 | 14 | 159 |
| `Euclidean` | 10 | 3,321 | 119 | 0 | 18 | 0 | 0 | 137 |
| `FourierHs` | 20 | 5,573 | 92 | 5 | 58 | 24 | 8 | 187 |
| `Generalized` | 3 | 1,471 | 19 | 0 | 13 | 0 | 0 | 32 |
| `Poincare` | 9 | 2,594 | 25 | 9 | 8 | 0 | 1 | 43 |
| `Rev/RevBasis` | 2 | 1,679 | 9 | 0 | 4 | 0 | 0 | 13 |
| `Rev/RevFoundations` | 4 | 1,703 | 15 | 0 | 50 | 0 | 0 | 65 |
| `SpectralBasis` | 3 | 593 | 8 | 0 | 2 | 0 | 0 | 10 |
| `TimeDependent` | 12 | 3,026 | 0 | 0 | 0 | 54 | 0 | 54 |
| `Torus` | 9 | 3,061 | 125 | 1 | 2 | 0 | 0 | 128 |
| `WeakDerivatives` | 20 | 3,845 | 49 | 0 | 28 | 0 | 4 | 81 |
| `Weighted` | 6 | 1,602 | 25 | 1 | 24 | 0 | 0 | 50 |
| **all** | 208 | 62,688 | 818 | 59 | 550 | 84 | 39 | 1550 |

## 3. Counts per old file

Columns: covered (C), covered-corollary (CC), superseded (S), deferred (D), missing (M).

| old file | lines | C | CC | S | D | M |
|---|---|---|---|---|---|---|
| `Approximation/ContDiffCompactSupportWkp.lean` | 130 | 2 | 0 | 1 | 0 | 0 |
| `Approximation/ContDiffCompactSupportWkpU.lean` | 52 | 0 | 1 | 2 | 0 | 0 |
| `Approximation/DilationDensityStarShaped.lean` | 531 | 4 | 0 | 1 | 0 | 0 |
| `Approximation/ExponentLoweringWkpU.lean` | 125 | 1 | 2 | 4 | 0 | 0 |
| `Approximation/H1BarDenseC1Domain.lean` | 74 | 2 | 0 | 0 | 0 | 0 |
| `Approximation/InteriorSmoothApproximation.lean` | 171 | 3 | 1 | 0 | 0 | 0 |
| `Approximation/InteriorSmoothRepresentative.lean` | 158 | 3 | 1 | 0 | 0 | 0 |
| `Approximation/MeyersSerrinWkp.lean` | 574 | 4 | 0 | 2 | 0 | 0 |
| `Approximation/Mollification.lean` | 72 | 1 | 0 | 0 | 0 | 0 |
| `Approximation/MollificationConvergence.lean` | 451 | 5 | 0 | 0 | 0 | 0 |
| `Approximation/MollificationCore.lean` | 978 | 2 | 2 | 2 | 0 | 0 |
| `Approximation/SegmentTranslationEstimateH1.lean` | 479 | 6 | 0 | 1 | 0 | 0 |
| `Approximation/SegmentTranslationEstimateW1p.lean` | 491 | 5 | 0 | 2 | 0 | 0 |
| `Approximation/ShiftedMollification.lean` | 326 | 4 | 0 | 1 | 0 | 0 |
| `Approximation/SmoothApproximationBall.lean` | 95 | 1 | 0 | 4 | 0 | 0 |
| `Approximation/SmoothApproximationC1Domain.lean` | 102 | 3 | 0 | 1 | 0 | 0 |
| `Approximation/SmoothApproximationEball.lean` | 51 | 1 | 0 | 0 | 0 | 0 |
| `Approximation/SmoothApproximationUpToBoundaryWkp.lean` | 806 | 4 | 0 | 1 | 0 | 0 |
| `Approximation/TestFunctionsDenseWkp.lean` | 543 | 2 | 0 | 6 | 0 | 0 |
| `Approximation/TestFunctionsDenseWkpExplicit.lean` | 155 | 3 | 0 | 1 | 0 | 0 |
| `Approximation/TranslationContinuity.lean` | 312 | 3 | 0 | 2 | 0 | 0 |
| `Basic/ContDiffOnClosureSobolev.lean` | 353 | 6 | 0 | 8 | 0 | 1 |
| `Basic/HkMultiIndexInner.lean` | 288 | 9 | 0 | 10 | 0 | 0 |
| `Basic/HkSpaces.lean` | 692 | 0 | 3 | 31 | 4 | 2 |
| `Basic/LocalSobolevFunctions.lean` | 266 | 3 | 0 | 6 | 0 | 0 |
| `Basic/LpFunctionSpaces.lean` | 97 | 0 | 0 | 5 | 0 | 0 |
| `Basic/NormEquivalence.lean` | 260 | 7 | 0 | 3 | 0 | 0 |
| `Basic/RadialPowerSeriesSobolev.lean` | 447 | 6 | 0 | 8 | 0 | 0 |
| `Basic/RadialPowerSobolevLp.lean` | 526 | 9 | 0 | 7 | 0 | 0 |
| `Basic/SmoothClassNorms.lean` | 66 | 3 | 0 | 0 | 0 | 0 |
| `Basic/SobolevSpaces.lean` | 1021 | 0 | 0 | 17 | 0 | 0 |
| `Basic/W1pNormExplicit.lean` | 72 | 1 | 0 | 1 | 0 | 0 |
| `Basic/WkinftyMultiIndexNorm.lean` | 244 | 10 | 0 | 5 | 0 | 0 |
| `Basic/WkpUComponentBookkeeping.lean` | 187 | 0 | 0 | 3 | 0 | 0 |
| `Basic/WkpUSuccInduction.lean` | 102 | 5 | 0 | 0 | 0 | 0 |
| `Calculus/ChainRuleLipschitz.lean` | 661 | 6 | 0 | 5 | 0 | 0 |
| `Calculus/ContDiffMultiplierHk.lean` | 119 | 2 | 0 | 0 | 0 | 0 |
| `Calculus/H1U0Lattice.lean` | 513 | 6 | 1 | 5 | 0 | 0 |
| `Calculus/IntegrationByPartsH1.lean` | 200 | 3 | 0 | 4 | 0 | 0 |
| `Calculus/IntegrationByPartsH1Line.lean` | 90 | 2 | 0 | 0 | 0 | 0 |
| `Calculus/LatticeWeakGradient.lean` | 94 | 2 | 0 | 0 | 0 | 0 |
| `Calculus/PositivePart.lean` | 563 | 7 | 0 | 6 | 0 | 0 |
| `Calculus/ProductRuleSobolev.lean` | 439 | 3 | 1 | 2 | 0 | 0 |
| `Calculus/ProductRuleSobolevLr.lean` | 153 | 6 | 0 | 0 | 0 | 0 |
| `Calculus/ProductRuleWinfty.lean` | 458 | 3 | 1 | 5 | 0 | 0 |
| `Calculus/SmoothCutoffEuclidBallRadii.lean` | 256 | 1 | 0 | 3 | 0 | 0 |
| `Calculus/SmoothCutoffExistence.lean` | 76 | 1 | 0 | 0 | 0 | 0 |
| `Calculus/SmoothCutoffLeibniz.lean` | 371 | 4 | 0 | 9 | 0 | 0 |
| `Calculus/SmoothCutoffProduct.lean` | 129 | 2 | 0 | 3 | 0 | 0 |
| `Calculus/SmoothCutoffProductHk.lean` | 277 | 4 | 0 | 3 | 0 | 0 |
| `Calculus/SmoothCutoffTranslation.lean` | 50 | 1 | 0 | 2 | 0 | 0 |
| `Calculus/SmoothMultiplierH2.lean` | 319 | 7 | 9 | 1 | 0 | 0 |
| `Calculus/WkpURestrictMul.lean` | 388 | 11 | 0 | 3 | 0 | 0 |
| `Classical/Basic.lean` | 99 | 6 | 0 | 0 | 0 | 0 |
| `Classical/Bridge/Conventions.lean` | 340 | 0 | 0 | 11 | 0 | 0 |
| `Classical/Bridge/ConventionsLp.lean` | 122 | 0 | 0 | 3 | 0 | 0 |
| `Classical/Bridge/Fractional.lean` | 57 | 0 | 0 | 4 | 0 | 0 |
| `Classical/Bridge/L2.lean` | 185 | 0 | 0 | 6 | 0 | 0 |
| `Classical/Bridge/Tempered.lean` | 176 | 0 | 0 | 5 | 0 | 0 |
| `Classical/Bridge/WeakDeriv.lean` | 558 | 2 | 0 | 6 | 0 | 0 |
| `Classical/Isoperimetric.lean` | 166 | 4 | 0 | 0 | 0 | 0 |
| `Classical/ParabolicEmbedding.lean` | 426 | 2 | 0 | 0 | 2 | 0 |
| `Classical/Poincare.lean` | 243 | 5 | 0 | 0 | 0 | 0 |
| `Classical/Poincare/SmoothPotential.lean` | 212 | 1 | 0 | 0 | 0 | 0 |
| `Classical/Poincare/SobolevPotential.lean` | 382 | 2 | 0 | 1 | 0 | 0 |
| `Classical/RieszPotential.lean` | 254 | 7 | 0 | 0 | 0 | 0 |
| `Classical/Sobolev.lean` | 295 | 4 | 0 | 0 | 0 | 0 |
| `Classical/Truncation.lean` | 96 | 5 | 0 | 0 | 0 | 0 |
| `Compactness/CompactEmbeddingLinftyOfRepresentatives.lean` | 192 | 1 | 0 | 0 | 0 | 0 |
| `Compactness/CompactEmbeddingLp.lean` | 32 | 0 | 0 | 2 | 0 | 0 |
| `Compactness/H2CompactH1Ehrling.lean` | 236 | 4 | 0 | 1 | 0 | 0 |
| `Compactness/HkCompactLowerOrder.lean` | 181 | 4 | 0 | 2 | 0 | 0 |
| `Compactness/HkCompactLowerOrderGeneral.lean` | 61 | 2 | 1 | 0 | 0 | 0 |
| `Compactness/LionsVanishingLemma.lean` | 247 | 8 | 0 | 0 | 0 | 0 |
| `Compactness/PoincareCompactEmbedding.lean` | 351 | 5 | 0 | 1 | 0 | 0 |
| `Compactness/RadialCompactEmbedding.lean` | 346 | 5 | 0 | 0 | 0 | 0 |
| `Compactness/RellichKondrachov.lean` | 695 | 1 | 0 | 1 | 0 | 0 |
| `Compactness/RellichKondrachovBall.lean` | 423 | 4 | 0 | 0 | 0 | 0 |
| `Compactness/RellichKondrachovC1Domain.lean` | 65 | 0 | 3 | 0 | 0 | 1 |
| `Compactness/RellichKondrachovC1DomainLp.lean` | 105 | 0 | 2 | 0 | 0 | 0 |
| `Compactness/RellichKondrachovC1DomainSubcritical.lean` | 164 | 0 | 2 | 0 | 0 | 0 |
| `Compactness/RellichKondrachovFromExtension.lean` | 96 | 1 | 0 | 2 | 0 | 0 |
| `Compactness/RellichKondrachovGeneralBall.lean` | 416 | 8 | 0 | 3 | 0 | 0 |
| `Compactness/RellichKondrachovLipschitzDomain.lean` | 569 | 1 | 1 | 0 | 0 | 6 |
| `Compactness/RellichKondrachovLipschitzDomainAll.lean` | 85 | 2 | 0 | 2 | 0 | 0 |
| `Compactness/RellichKondrachovLipschitzDomainLp.lean` | 384 | 3 | 0 | 0 | 0 | 2 |
| `Compactness/RellichKondrachovLp.lean` | 1065 | 4 | 1 | 1 | 0 | 0 |
| `Compactness/W1pWeakCompactness.lean` | 256 | 5 | 0 | 1 | 0 | 0 |
| `DifferenceQuotients/DifferenceQuotientEstimates.lean` | 884 | 5 | 0 | 5 | 0 | 0 |
| `DifferenceQuotients/DifferenceQuotientLp.lean` | 609 | 2 | 0 | 0 | 0 | 0 |
| `DifferenceQuotients/DifferenceQuotients.lean` | 151 | 2 | 0 | 4 | 0 | 0 |
| `Domains/BoundaryC2Representative.lean` | 218 | 0 | 0 | 0 | 0 | 3 |
| `Domains/BoundedDomainElementsLp.lean` | 116 | 2 | 0 | 2 | 0 | 0 |
| `Domains/BoundedDomainSmoothElements.lean` | 259 | 2 | 1 | 7 | 0 | 0 |
| `Domains/C1DiffeoPullback.lean` | 603 | 7 | 0 | 7 | 0 | 0 |
| `Domains/ChartFlatteningGeometry.lean` | 292 | 0 | 0 | 18 | 0 | 0 |
| `Domains/ChartVolDiffeo.lean` | 462 | 0 | 0 | 19 | 0 | 0 |
| `Domains/DiffeoPullback.lean` | 718 | 8 | 1 | 8 | 0 | 0 |
| `Domains/DiffeoPullbackHigher.lean` | 135 | 2 | 0 | 0 | 0 | 0 |
| `Domains/EballGeometry.lean` | 232 | 2 | 0 | 9 | 0 | 0 |
| `Domains/H1DomainEN.lean` | 302 | 1 | 4 | 14 | 0 | 0 |
| `Domains/LipschitzBandEstimate.lean` | 382 | 0 | 1 | 0 | 0 | 4 |
| `Domains/LipschitzBandEstimateLp.lean` | 288 | 0 | 1 | 1 | 0 | 2 |
| `Domains/LipschitzBoundaryStrip.lean` | 493 | 0 | 0 | 2 | 0 | 3 |
| `Domains/LipschitzBoundaryStripLp.lean` | 353 | 0 | 1 | 1 | 0 | 1 |
| `Domains/LipschitzChartCones.lean` | 285 | 2 | 0 | 0 | 0 | 0 |
| `Domains/LipschitzChartConesClosure.lean` | 170 | 2 | 0 | 0 | 0 | 0 |
| `Domains/LipschitzChartPaths.lean` | 313 | 3 | 0 | 0 | 0 | 0 |
| `Domains/LipschitzChartPathsShift.lean` | 319 | 2 | 0 | 0 | 0 | 0 |
| `Domains/WkpUAffineInvariance.lean` | 603 | 5 | 2 | 8 | 0 | 1 |
| `Euclidean/BesovNorm.lean` | 202 | 1 | 0 | 0 | 0 | 0 |
| `Euclidean/Bracket.lean` | 400 | 9 | 0 | 1 | 0 | 0 |
| `Euclidean/Commutator.lean` | 189 | 4 | 0 | 0 | 0 | 0 |
| `Euclidean/Embedding.lean` | 215 | 9 | 0 | 1 | 0 | 0 |
| `Euclidean/Mollifier.lean` (deleted 2026-11-26) | 383 | 19 | 0 | 4 | 0 | 0 |
| `Euclidean/Multiplier.lean` | 366 | 19 | 0 | 0 | 0 | 0 |
| `Euclidean/PointwiseBound.lean` | 334 | 8 | 0 | 8 | 0 | 0 |
| `Euclidean/Product.lean` | 502 | 10 | 0 | 4 | 0 | 0 |
| `Euclidean/Representative.lean` | 163 | 5 | 0 | 0 | 0 | 0 |
| `Euclidean/VectorField.lean` | 567 | 35 | 0 | 0 | 0 | 0 |
| `FourierHs/BesselPotentialLp.lean` | 435 | 0 | 0 | 1 | 19 | 0 |
| `FourierHs/BesselSpacesLp.lean` | 147 | 0 | 0 | 0 | 5 | 0 |
| `FourierHs/EllipticRegularityFourier.lean` | 160 | 4 | 0 | 0 | 0 | 0 |
| `FourierHs/EllipticRegularityTempered.lean` | 91 | 1 | 0 | 1 | 0 | 0 |
| `FourierHs/FourierH1WeakGradient.lean` | 267 | 2 | 0 | 2 | 0 | 0 |
| `FourierHs/FourierLaplacianH2.lean` | 152 | 7 | 0 | 0 | 0 | 0 |
| `FourierHs/FourierSobolevL2.lean` | 404 | 9 | 1 | 3 | 0 | 0 |
| `FourierHs/HinvCharacterization.lean` | 233 | 3 | 0 | 1 | 0 | 0 |
| `FourierHs/HkFourierEmbedding.lean` | 654 | 8 | 0 | 6 | 0 | 0 |
| `FourierHs/HomogeneousSobolevFourierComplete.lean` | 384 | 1 | 0 | 1 | 0 | 8 |
| `FourierHs/HomogeneousSobolevL2.lean` | 232 | 6 | 2 | 4 | 0 | 0 |
| `FourierHs/HsMultiplicationBounded.lean` | 424 | 5 | 0 | 2 | 0 | 0 |
| `FourierHs/HsMultiplicationExtension.lean` | 199 | 6 | 0 | 2 | 0 | 0 |
| `FourierHs/HsSpace.lean` | 583 | 22 | 1 | 7 | 0 | 0 |
| `FourierHs/HsSpaceCkEmbedding.lean` | 155 | 4 | 0 | 0 | 0 | 0 |
| `FourierHs/HsUnitaryConvention.lean` | 363 | 0 | 0 | 14 | 0 | 0 |
| `FourierHs/HsUnitaryL2.lean` | 333 | 5 | 1 | 11 | 0 | 0 |
| `FourierHs/L2ToHinvWeakCompactness.lean` | 156 | 5 | 0 | 0 | 0 | 0 |
| `FourierHs/SchwartzHsNorm.lean` | 87 | 1 | 0 | 3 | 0 | 0 |
| `FourierHs/WeakLaplacianFourier.lean` | 114 | 3 | 0 | 0 | 0 | 0 |
| `Generalized/LpSpaces.lean` | 138 | 1 | 0 | 4 | 0 | 0 |
| `Generalized/WeakDerivatives.lean` | 354 | 12 | 0 | 7 | 0 | 0 |
| `Generalized/mollification.lean` | 979 | 6 | 0 | 2 | 0 | 0 |
| `Poincare/PoincareClosedSubspace.lean` | 240 | 1 | 0 | 1 | 0 | 0 |
| `Poincare/PoincareClosedSubspaceLp.lean` | 159 | 1 | 0 | 0 | 0 | 0 |
| `Poincare/PoincareInequalityL2.lean` | 375 | 5 | 0 | 0 | 0 | 0 |
| `Poincare/PoincareL1Ball.lean` | 369 | 5 | 0 | 1 | 0 | 0 |
| `Poincare/PoincareSobolevScaleInvariant.lean` | 351 | 5 | 1 | 1 | 0 | 0 |
| `Poincare/PoincareWirtingerC1Domain.lean` | 132 | 0 | 4 | 2 | 0 | 1 |
| `Poincare/PoincareWirtingerLinfty.lean` | 311 | 1 | 1 | 1 | 0 | 0 |
| `Poincare/PoincareWirtingerLp.lean` | 417 | 3 | 2 | 2 | 0 | 0 |
| `Poincare/ZeroSetPoincareBall.lean` | 240 | 4 | 1 | 0 | 0 | 0 |
| `RevBasis/Mollification.lean` | 974 | 6 | 0 | 2 | 0 | 0 |
| `RevBasis/Rellich.lean` | 705 | 3 | 0 | 2 | 0 | 0 |
| `RevFoundations/LpSpaces.lean` | 134 | 1 | 0 | 4 | 0 | 0 |
| `RevFoundations/Sobolev.lean` | 883 | 1 | 0 | 16 | 0 | 0 |
| `RevFoundations/WeakDerivatives.lean` | 350 | 12 | 0 | 7 | 0 | 0 |
| `RevFoundations/ZeroTrace.lean` | 336 | 1 | 0 | 23 | 0 | 0 |
| `SpectralBasis/EllipticInverse.lean` | 211 | 2 | 0 | 2 | 0 | 0 |
| `SpectralBasis/GalerkinBasis.lean` | 305 | 4 | 0 | 0 | 0 | 0 |
| `SpectralBasis/SpectralEigenbasis.lean` | 77 | 2 | 0 | 0 | 0 | 0 |
| `TimeDependent/BochnerReflectedDerivative.lean` | 176 | 0 | 0 | 0 | 5 | 0 |
| `TimeDependent/BochnerSpaces.lean` | 32 | 0 | 0 | 0 | 6 | 0 |
| `TimeDependent/BochnerTimeMollification.lean` | 89 | 0 | 0 | 0 | 6 | 0 |
| `TimeDependent/BochnerTimeMollificationContinuity.lean` | 141 | 0 | 0 | 0 | 8 | 0 |
| `TimeDependent/BochnerW1pSupEstimate.lean` | 116 | 0 | 0 | 0 | 1 | 0 |
| `TimeDependent/BochnerWeakDerivFTC.lean` | 276 | 0 | 0 | 0 | 4 | 0 |
| `TimeDependent/BochnerYoungConvolution.lean` | 268 | 0 | 0 | 0 | 2 | 0 |
| `TimeDependent/GelfandTripleCompact.lean` | 211 | 0 | 0 | 0 | 3 | 0 |
| `TimeDependent/HilbertTimeTrace.lean` | 219 | 0 | 0 | 0 | 3 | 0 |
| `TimeDependent/HilbertWeakTimeDerivative.lean` | 103 | 0 | 0 | 0 | 5 | 0 |
| `TimeDependent/HkTimeTraceBetterSpaces.lean` | 576 | 0 | 0 | 0 | 8 | 0 |
| `TimeDependent/LionsMagenesAbstract.lean` | 819 | 0 | 0 | 0 | 3 | 0 |
| `Torus/Basic.lean` | 262 | 19 | 0 | 0 | 0 | 0 |
| `Torus/Bracket.lean` | 209 | 5 | 0 | 0 | 0 | 0 |
| `Torus/Commutator.lean` | 293 | 5 | 0 | 0 | 0 | 0 |
| `Torus/Embedding.lean` | 172 | 8 | 0 | 0 | 0 | 0 |
| `Torus/L2.lean` | 119 | 6 | 0 | 0 | 0 | 0 |
| `Torus/Multiplier.lean` | 388 | 20 | 0 | 1 | 0 | 0 |
| `Torus/Periodic.lean` | 388 | 7 | 0 | 1 | 0 | 0 |
| `Torus/Product.lean` | 539 | 11 | 0 | 0 | 0 | 0 |
| `Torus/VectorField.lean` | 691 | 44 | 1 | 0 | 0 | 0 |
| `WeakDerivatives/AbsWeakDerivative1D.lean` | 237 | 5 | 0 | 0 | 0 | 0 |
| `WeakDerivatives/ClassicalWeakDerivatives.lean` | 210 | 3 | 0 | 1 | 0 | 0 |
| `WeakDerivatives/ConstantOfZeroGradient.lean` | 39 | 1 | 0 | 0 | 0 | 0 |
| `WeakDerivatives/ContDiffOnWeakDerivative.lean` | 131 | 2 | 0 | 2 | 0 | 0 |
| `WeakDerivatives/HasWeakGradientOnBridges.lean` | 150 | 4 | 0 | 0 | 0 | 0 |
| `WeakDerivatives/IteratedWeakDerivative.lean` | 67 | 2 | 0 | 0 | 0 | 0 |
| `WeakDerivatives/JumpNoWeakDerivative.lean` | 182 | 1 | 0 | 0 | 0 | 0 |
| `WeakDerivatives/LaplacianHessianIdentity.lean` | 495 | 0 | 0 | 3 | 0 | 0 |
| `WeakDerivatives/SmoothMulWeakDerivAE.lean` | 86 | 2 | 0 | 0 | 0 | 0 |
| `WeakDerivatives/StepFunctionNoWeakDerivative.lean` | 136 | 1 | 0 | 1 | 0 | 0 |
| `WeakDerivatives/W1pOfWeakGradient.lean` | 102 | 2 | 0 | 0 | 0 | 0 |
| `WeakDerivatives/WeakDerivCLM.lean` | 81 | 2 | 0 | 2 | 0 | 0 |
| `WeakDerivatives/WeakDerivative.lean` | 387 | 0 | 0 | 7 | 0 | 0 |
| `WeakDerivatives/WeakDerivative1D.lean` | 272 | 5 | 0 | 3 | 0 | 0 |
| `WeakDerivatives/WeakDerivative1DBridge.lean` | 203 | 0 | 0 | 7 | 0 | 0 |
| `WeakDerivatives/WeakDerivativeElementaryProperties.lean` | 252 | 5 | 0 | 0 | 0 | 0 |
| `WeakDerivatives/WeakDerivativeIntervalPrimitive.lean` | 92 | 1 | 0 | 0 | 0 | 0 |
| `WeakDerivatives/WeakDerivativePermutation.lean` | 476 | 12 | 0 | 1 | 0 | 0 |
| `WeakDerivatives/WeakDerivativeProductRule.lean` | 134 | 0 | 0 | 1 | 0 | 0 |
| `WeakDerivatives/WeakLaplacianElem.lean` | 113 | 1 | 0 | 0 | 0 | 4 |
| `Weighted/Basic.lean` | 274 | 3 | 1 | 17 | 0 | 0 |
| `Weighted/L2Iso.lean` | 130 | 5 | 0 | 0 | 0 | 0 |
| `Weighted/Leibniz.lean` | 206 | 1 | 0 | 2 | 0 | 0 |
| `Weighted/Rellich.lean` | 418 | 2 | 0 | 1 | 0 | 0 |
| `Weighted/RellichAux.lean` | 263 | 6 | 0 | 0 | 0 | 0 |
| `Weighted/Space.lean` | 311 | 8 | 0 | 4 | 0 | 0 |

## 4. The `missing` rows (39), by theme

Sizes: "old" is the old code that would be ported (headlines plus the `N` helper rows they need);
"new" is a bottom-up estimate of Core lines, then the same multiplied by the 1.5–1.9 calibration
factor of earlier estimates. None of these rows has a consumer in `PDEResLib` outside the old
`Sobolev/` folder (checked with `grep`); the old copies in `PDE/` and `Problems/` are not
consumers of Core.

### M1. Lipschitz boundary-layer (band and strip) estimates — 18 rows

Planned as wave **D2E** (and the band-cover remainder of **D1C**) in `Domains/DESIGN.md` §4, not
built. Core proved Rellich on Lipschitz domains through the cone condition instead, so these are no
longer on any critical path; their only old users are the superseded old Lipschitz Rellich proof
and the old `Fractional/FractionalRellichLipschitzShift.lean` (part A).

| ids | content |
|---|---|
| 1188–1190, 1623, 1629, 1641 | band data (`BandData`, `band`, `bandProd`, `chartBand`) |
| 1193, 1194 | `exists_local_band`, `exists_band_cover` (D1C remainder) |
| 1622, 1634, 1639, 1640, 1657 | one-dimensional top-layer bounds and band geometry, `L²` and `Lᵖ` |
| 1665, 1670 | `strip_sq_le`, `strip_rpow_le` (strip estimate in a chart) |
| 1196, 1206, 1207 | global layer bound `∫_{dist(·,∂Ω)<δ} ‖u‖ᵖ ≤ C δ ‖u‖ᵖ_{W^{1,p}}` (`exists_strip_bound`, `_Lp`) |

Old: LipschitzBandEstimate 382 + Lp 288 + LipschitzBoundaryStrip 493 + Lp 353 (1,516, the D2E
figure) plus about 450 lines of band cover and strip bound in
`Compactness/RellichKondrachovLipschitzDomain{,Lp}.lean` ≈ **2.0k old**. New ≈ 1.0–1.5k bottom-up,
**1.5–2.8k calibrated** (`Domains/BoundaryLayer/{Cover,Estimate}.lean`). Since nothing needs them,
reclassifying them as superseded (old route) is a reasonable alternative; that is a user decision.

### M2. Completeness of `Ḣˢ` modulo polynomials — 8 rows

ids 3301, 3302, 3309–3311, 3314–3316 (`FourierHs/HomogeneousSobolevFourierComplete.lean`): the norm
`‖û‖_{L¹(B₁)} + ‖|ξ|ˢ û‖_{L²}`, its norm properties, Fourier-side completeness, and well-definedness
modulo polynomials. Core `Bessel/Homogeneous/Basic.lean` has the seminorm, interpolation and
`L² ∩ Ḣˢ = Hˢ`, but no completeness. Old **384** (8 headline/def + 13 helper rows). New ≈ 300–400,
**450–750 calibrated** (`Bessel/Homogeneous/Basic.lean` or a new `Bessel/HomogeneousComplete.lean`).

### M3. Weak Laplacian on `W^{k+2,p}(Ω)` — 4 rows

ids 5411, 5415–5417 (`WeakDerivatives/WeakLaplacianElem.lean`): `Δ : W^{k+2,p}(Ω) → W^{k,p}(Ω)`
and `‖Δu‖_{H^k} ≤ n ‖u‖_{H^{k+2}}`. Needs `‖A ∘ u‖_{W^{k,p}} ≤ ‖A‖ ‖u‖_{W^{k,p}}` for the
Frobenius-normed spaces. Already listed in `MIGRATION-…md` and in REVIEW §5 item 3. Old **113**.
New ≈ 120–180, **180–340 calibrated** (`Basic/WeakDerivatives/`).

### M4. Separability of `WkpSpace`, `HkZero`, `HkNeg` on every open `Ω` — 2 rows

ids 353, 354 (`Basic/HkSpaces.lean`): the old instances had no hypotheses. Core has
`GalerkinBasis.separableSpace{,_dual}` (bounded nonempty `Ω` only, through the eigenbasis). The
unconditional instance follows from `WkpSpace.toPiLpₗᵢ` into a finite product of separable `Lᵖ`
spaces (`p < ∞`). The old consumers (Galerkin, `H1U0_dual` users) want it. New ≈ 40–60,
**60–110 calibrated** (`Basic/Space.lean`, `Basic/Zero.lean`).

### M5. `W₀` invariance under affine maps and diffeomorphisms — 1 row

id 1739 (`Domains/WkpUAffineInvariance.lean`, `pullback_mem_WkpU0`). Core has `MemWkp.comp_*` for
continuous linear equivalences, translations and `C^k` diffeomorphisms, but no `MemWkpZero`
counterpart. New ≈ 60–100, **90–190 calibrated** (`Calculus/ChangeOfVariables/Linear.lean`/`DiffeoHigher.lean`).

### M6. Bounded derivatives of `u ∈ Cⁿ(Ū)` — 1 row

id 234 (`Basic/ContDiffOnClosureSobolev.lean`): `ContDiffOn ℝ n u (closure U)` on a bounded `U` gives
bounded derivatives on `U` (hence `u ∈ W^{n,p}(U)`). Core has only
`memWkp_of_contDiffOn_of_isCompact` (`Cⁿ` on an open set containing a compact set). Already listed
in `MIGRATION-…md`. Old ≈ 150 of the 353-line file. New ≈ 80–150, **120–290 calibrated**
(`Basic/MemWkp.lean`).

### M7. Results that need a `W^{1,p}` extension operator on C¹ domains — 5 rows

* ids 1156, 4390: `hasBoundedW1Extension_of_hasC1Boundary`,
  `exists_extension_compactSupport_of_hasC1Boundary`. These are the extension theorem itself
  (wave **E2**; its old files are in `Extension/`, part A). The Rellich and Poincaré consumers of
  these two rows are already covered through the cone route.
* ids 1328–1330 (`Domains/BoundaryC2Representative.lean`): `u ∈ ⋂ₖ Hᵏ(Ω)` on a bounded smooth domain
  has a `C²` (indeed smooth) representative up to the boundary. Needs extension (E2) and the
  `C^k` embedding on domains (part A). Old **218**; new ≈ 150–250 after E2, **230–480
  calibrated**. `Domains/DESIGN.md` §1.2 calls it "partly obsolete".

### Total

Not counting E2 itself (part A): ≈ **3.0k old lines**, of which 2.0k are the optional
M1. Without M1: ≈ 1.0k old, about 0.75–1.15k new bottom-up, **1.1–2.2k calibrated**.

## 5. Things worth knowing

1. **`MIGRATION-Basic-WeakDerivatives-Classical-Euclidean.md` is stale.** All 43 `Euclidean/`
   rows it lists as "Missing, deferred" are now covered by the R3 port (`Bessel/Identification/Besov`,
   `Commutator`, `Multiplier`, `Product`, `Representative`, `Real`, `VectorField`). Rows 2563
   (mollifier derivative bound → `Calculus/Mollification/Friedrichs`) and 2619–2633 (unit-cube pointwise
   bound → `Embeddings/SobolevInequality/UnitCubeBound`) are covered too. Of its 47 "Missing, deferred" rows only 234
   and 5415–5417 remain missing; its 2 "Blocked" rows (918, 919) are R13-deferred.
2. **Separability (M4)** is the only missing item with live demand: the old `H1U0`/`H1U0_dual`
   are used by Galerkin and elliptic files that will migrate to `HkZero`/`HkNeg`.
3. **C¹-domain theorems are unstated corollaries.** Rellich, Ehrling, Poincaré–Wirtinger and the
   critical Sobolev embedding on C¹ domains (rows 1157–1164, 4391–4395) follow from
   `HasCkBoundary.hasLipschitzBoundary` + `HasLipschitzBoundary.hasConeCondition` and the cone or
   Lipschitz theorems. That is wave **E1** in `Domains/DESIGN.md`. It is one line each, but the
   names do not exist yet.
4. **Other unstated corollaries of note:**
   * the bundled exponent-lowering map `W^{k,p}(Ω) → W^{k,q}(Ω)`, `μ Ω < ∞` (rows 22, 31);
   * the CLM `H¹₀ ↪ H⁻¹`, `HkNeg.ofLp ∘L HkZero.toLpCLM` (rows 339, 340);
   * the explicit 1-D Poincaré constant `|U|` (row 4386).

   Core has only the `∃` form for 4386.
5. **Superseded is mostly old plumbing.** 550 rows, concentrated in:
   * `Basic/HkSpaces` and `SobolevSpaces` (old `WkpU`/`HkU` definitions and instances);
   * the `Classical/Bridge` files;
   * `Domains/ChartFlatteningGeometry` and `ChartVolDiffeo`, replaced by `Domains/Chart` and
     `Domains/Flatten`;
   * `FourierHs/HsUnitary*` (the unitary-Fourier convention);
   * `Weighted/Basic` (`PreHkw`; R5 D2 replaced the completion type by `WeightedWkpSpace` plus
     density);
   * `Rev*`, which duplicates the old layer with a basis index.
6. **Torus:** fully covered (125 + 1 corollary) under the R8/R15 rename map. The old private
   helper `diagLp` and the coordinate helper `pdC` are superseded.
7. **Deferred:**
   * 54 TimeDependent rows, plus Classical 918/919 (parabolic embedding), under R13;
   * 24 rows of `BesselPotentialLp`/`BesselSpacesLp`, under R14.

   `HasBesselRep` (3151) is classed superseded, since the user's decision is never to port it.
8. **Statements with weaker hypotheses in Core than the old layer**:
   * Meyers–Serrin on any open `Ω` (old: bounded);
   * the converse difference-quotient theorem for `1 < p ≤ ∞` on any `Ω` (old: `p = 2` on `ℝᵈ`,
     or interior);
   * Lipschitz-domain Rellich for every `p`, including `∞`;
   * weak compactness in `W^{k,p}` with no boundedness;
   * test-function density on segment-condition domains, which implies the old "H1Bar = ⊤"
     statements;
   * the Galerkin basis and eigenbasis for all `k`.
