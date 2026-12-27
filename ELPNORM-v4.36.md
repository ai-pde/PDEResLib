# Declarations affected by the change to `eLpNorm` (Mathlib v4.36)

In Mathlib v4.36, `eLpNorm f p μ` is `∞` whenever `f` is not a.e. strongly measurable. Up to v4.33 it was the integral formula for every function. To keep the library's statements true as originally written, the migration added `PDEResLib.eLpNormWithoutMeasurability` (in `Toolkit/MeasureTheory/Lp/NormWithoutMeasurability.lean`), which is the v4.33 integral formula. It equals Mathlib's `eLpNorm` on a.e. strongly measurable functions (`eLpNormWithoutMeasurability_eq`).

This file lists every library declaration that depends on that old formula. Declarations that use Mathlib's `eLpNorm` and need no special treatment are not listed.

## How the list was made

The list was computed from the compiled library, not from the source text: `.lake/migration-v4.36/elpnorm/Analyze.lean` loads all 1,690 modules. A declaration is listed if:

- **Definition using the old formula:** it is a definition, structure or constructor whose value or type mentions `eLpNormWithoutMeasurability`, either directly (*root*) or through another listed definition (*derived*, repeated until nothing new is found).
- **Statement, direct:** its statement (type) mentions `eLpNormWithoutMeasurability`.
- **Statement, via a definition:** its statement mentions a listed definition, but not the old formula itself.

Auxiliary constants (`_proof_`, `match_`, equation lemmas, `ctorIdx`, recursors) are excluded.

The **Original** column records whether a declaration of that name exists in the same file at the pre-migration commit `a0a849d`:

- **existed:** a declaration with that name was in the original file. Its statement keeps the original v4.33 meaning, because the old `eLpNorm` was the integral formula.
- **new:** the migration added it; most of these are bridges to Mathlib's `eLpNorm`.
- **existed?:** an automatically named instance, which can't be matched by name.

The match is by name only.

## Summary

| Group | Count |
| --- | --- |
| Root definitions (use the old formula directly) | 12 |
| Derived definitions (built on a root definition) | 45 |
| Statements mentioning the old formula directly | 114 |
| Statements depending on it only through a definition | 264 |
| Lemmas of the compatibility module itself | 13 |
| **Total** | **448** |

Of the 114 direct statements, 109 existed before the migration and 5 are new.

## 1. Root definitions

Changing these back to Mathlib's `eLpNorm` changes what everything in sections 2 and 4 means.

### `ConvexIntegration.Scheme.StepEstimatesLp`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`ConvexIntegration.w1pNorm`](PDEResLib/ConvexIntegration/Scheme/StepEstimatesLp.lean#L33) | def | existed |
| [`ConvexIntegration.StepEstimatesLp`](PDEResLib/ConvexIntegration/Scheme/StepEstimatesLp.lean#L64) | structure/inductive | existed |
| [`ConvexIntegration.StepEstimatesLp.mk`](PDEResLib/ConvexIntegration/Scheme/StepEstimatesLp.lean#L66) | constructor | existed |

### `ConvexIntegration.Transport.Limit`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`ConvexIntegration.TendstoLocUnifLp`](PDEResLib/ConvexIntegration/Transport/Limit.lean#L38) | def | existed |
| [`ConvexIntegration.LocBddLp`](PDEResLib/ConvexIntegration/Transport/Limit.lean#L54) | def | existed |

### `ConvexIntegration.Transport.LpContinuity`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`ConvexIntegration.ContinuousLp`](PDEResLib/ConvexIntegration/Transport/LpContinuity.lean#L31) | def | existed |

### `Toolkit.FunctionSpaces.Sobolev.Basic.Homogeneous`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.homogeneousWkpENorm`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Homogeneous.lean#L90) | def | existed |

### `Toolkit.FunctionSpaces.Sobolev.Fractional.Defs`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.fracDiffENorm`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Defs.lean#L74) | def | existed |

### `Toolkit.FunctionSpaces.Sobolev.Library.FractionalSobolev`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`Library.Sobolev.slobENorm`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Library/FractionalSobolev.lean#L62) | def | existed |

### `Toolkit.FunctionSpaces.Sobolev.Library.HomogeneousSobolev`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`Library.HomogeneousSobolev.lowNorm`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Library/HomogeneousSobolev.lean#L66) | def | existed |

### `Toolkit.HarmonicAnalysis.Library.LittlewoodPaleyBesov`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`Library.LPBesovRef.dyadicNorm`](PDEResLib/Toolkit/HarmonicAnalysis/Library/LittlewoodPaleyBesov.lean#L94) | def | existed |
| [`Library.LittlewoodPaleyBesov.dyadicNorm`](PDEResLib/Toolkit/HarmonicAnalysis/Library/LittlewoodPaleyBesov.lean#L212) | def | existed |

## 2. Derived definitions

These are spaces, structures and maps built on the root definitions.

### `ConvexIntegration.Scheme.LimitFunctions`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`ConvexIntegration.LpIterationData`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L34) | structure/inductive | existed |  |
| [`ConvexIntegration.LpIterationData.mk`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L35) | constructor | existed | `ConvexIntegration.HasStepLp`, `ConvexIntegration.LpIterationData` |
| [`ConvexIntegration.LpIterationData.M`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L37) | def | new | `ConvexIntegration.LpIterationData` |
| [`ConvexIntegration.LpIterationData.η`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L47) | def | new | `ConvexIntegration.LpIterationData` |
| [`ConvexIntegration.LpIterationData.s₀`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L51) | def | new | `ConvexIntegration.LpIterationData` |
| [`ConvexIntegration.LpIterationData.sch`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L58) | def | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.M` |
| [`ConvexIntegration.LpIterationData.sq`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L67) | def | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sch`, `ConvexIntegration.LpIterationData.η` … |
| [`ConvexIntegration.LpIterationData.limρ`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L138) | def | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sch`, `ConvexIntegration.LpIterationData.η` … |
| [`ConvexIntegration.LpIterationData.limu`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L141) | def | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sch`, `ConvexIntegration.LpIterationData.η` … |
| [`ConvexIntegration.LpIterationData.limw`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L145) | def | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sch`, `ConvexIntegration.LpIterationData.η` … |
| [`ConvexIntegration.LpIterationData.ρ`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L257) | def | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.limρ`, `ConvexIntegration.LpIterationData.s₀` |
| [`ConvexIntegration.LpIterationData.u`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L261) | def | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.limu`, `ConvexIntegration.LpIterationData.s₀` |
| [`ConvexIntegration.LpIterationData.Du`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L265) | def | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.limw` |

### `ConvexIntegration.Scheme.StepEstimatesLp`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`ConvexIntegration.HasStepLp`](PDEResLib/ConvexIntegration/Scheme/StepEstimatesLp.lean#L89) | def | existed | `ConvexIntegration.StepEstimatesLp` |

### `ConvexIntegration.Transport.Limit`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`ConvexIntegration.LimitData`](PDEResLib/ConvexIntegration/Transport/Limit.lean#L332) | structure/inductive | existed |  |
| [`ConvexIntegration.LimitData.mk`](PDEResLib/ConvexIntegration/Transport/Limit.lean#L335) | constructor | existed | `ConvexIntegration.LocBddLp`, `ConvexIntegration.TendstoLocUnifLp`, `ConvexIntegration.LimitData` |

### `ConvexIntegration.Transport.W1p`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`ConvexIntegration.ContinuousW1p`](PDEResLib/ConvexIntegration/Transport/W1p.lean#L24) | def | existed | `ConvexIntegration.ContinuousLp` |

### `Toolkit.FunctionSpaces.Sobolev.Fractional.Defs`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`PDEResLib.MemWsp`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Defs.lean#L83) | def | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.homogeneousWspENorm`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Defs.lean#L98) | def | existed | `PDEResLib.homogeneousWkpENorm`, `PDEResLib.fracDiffENorm` |

### `Toolkit.FunctionSpaces.Sobolev.Fractional.Space`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`PDEResLib.Wsp`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L75) | def | existed | `PDEResLib.MemWsp` |
| [`PDEResLib.WspSpace`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L103) | structure/inductive | existed |  |
| [`PDEResLib.WspSpace.toWspSpace`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L115) | constructor | new | `PDEResLib.Wsp`, `PDEResLib.WspSpace` |
| [`PDEResLib.WspSpace.ofWspSpace`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L117) | def | new | `PDEResLib.WspSpace`, `PDEResLib.Wsp` |
| [`PDEResLib.WspSpace.equiv`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L128) | def | existed | `PDEResLib.WspSpace`, `PDEResLib.Wsp`, `PDEResLib.WspSpace.ofWspSpace` … |
| [`PDEResLib.WspSpace.instAddCommGroup`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L136) | def | existed | `PDEResLib.WspSpace`, `PDEResLib.Wsp`, `PDEResLib.WspSpace.equiv` |
| [`PDEResLib.WspSpace.instModule`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L140) | def | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instAddCommGroup`, `PDEResLib.WspSpace.toWspSpace` … |
| [`PDEResLib.WspSpace.toLp`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L170) | def | existed | `PDEResLib.WspSpace`, `PDEResLib.Wsp`, `PDEResLib.WspSpace.ofWspSpace` |
| [`PDEResLib.WspSpace.instCoeFunForall`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L174) | def | existed? | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.toLp` |
| [`PDEResLib.WspSpace.toLpₗ`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L213) | def | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instAddCommGroup`, `PDEResLib.WspSpace.instModule` … |
| [`PDEResLib.WspSpace.ofMemWsp`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L220) | def | existed | `PDEResLib.MemWsp`, `PDEResLib.WspSpace`, `PDEResLib.WspSpace.toWspSpace` … |
| [`PDEResLib.WspSpace.toWkpSpace`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L224) | def | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.toLp` |
| [`PDEResLib.WspSpace.ofWkpSpace`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L236) | def | existed | `PDEResLib.MemWsp`, `PDEResLib.WspSpace`, `PDEResLib.WspSpace.toWspSpace` … |
| [`PDEResLib.WspSpace.toWkpSpaceₗ`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L256) | def | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instAddCommGroup`, `PDEResLib.WspSpace.instModule` … |
| [`PDEResLib.WspSpace.fracDiffQuotLp`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L333) | def | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.toWkpSpace` |
| [`PDEResLib.WspSpace.fracDiffQuotLpₗ`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L388) | def | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instAddCommGroup`, `PDEResLib.WspSpace.instModule` … |
| [`PDEResLib.WspSpace.toProdLp`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L397) | def | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instAddCommGroup`, `PDEResLib.WspSpace.instModule` … |
| [`PDEResLib.WspSpace.instNormedAddCommGroup`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L431) | def | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instAddCommGroup`, `PDEResLib.WspSpace.instModule` … |
| [`PDEResLib.WspSpace.instNormedSpace`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L438) | def | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instNormedAddCommGroup`, `PDEResLib.WspSpace.instModule` |
| [`PDEResLib.WspSpace.toProdLpₗᵢ`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L448) | def | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instNormedAddCommGroup`, `PDEResLib.WspSpace.instModule` … |
| [`PDEResLib.WspSpace.toLpCLM`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L488) | def | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instNormedAddCommGroup`, `PDEResLib.WspSpace.instAddCommGroup` … |
| [`PDEResLib.WspSpace.toWkpSpaceCLM`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L500) | def | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instNormedAddCommGroup`, `PDEResLib.WspSpace.instAddCommGroup` … |
| [`PDEResLib.WspSpace.toWkpSpaceOfLE`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L525) | def | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instNormedAddCommGroup`, `PDEResLib.WspSpace.instAddCommGroup` … |
| [`PDEResLib.WspSpace.equivWkpSpace`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L536) | def | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instNormedAddCommGroup`, `PDEResLib.WspSpace.instModule` … |
| [`PDEResLib.WspSpace.instInnerProductSpace`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L615) | def | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instNormedAddCommGroup`, `PDEResLib.WspSpace.instNormedSpace` … |

### `Toolkit.FunctionSpaces.Sobolev.Library.FractionalSobolev`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`Library.Sobolev.WkpU.wsqENorm`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Library/FractionalSobolev.lean#L79) | def | existed | `Library.Sobolev.slobENorm` |

## 3. Statements that mention the old formula directly


### `ConvexIntegration.BuildingBlocks.BumpEstimates`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`ConvexIntegration.eLpNorm_le_of_abs_le_mul_gbump`](PDEResLib/ConvexIntegration/BuildingBlocks/BumpEstimates.lean#L60) | theorem | existed |

### `ConvexIntegration.Diffeo.Integral`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`Torus.SDiff.eLpNorm_comp`](PDEResLib/ConvexIntegration/Diffeo/Integral.lean#L72) | theorem | existed |

### `ConvexIntegration.Diffeo.Pullback`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`Torus.SDiff.eLpNorm_pullback_le`](PDEResLib/ConvexIntegration/Diffeo/Pullback.lean#L151) | theorem | existed |

### `ConvexIntegration.Operators.BilinearAntidivergenceBounds`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`Torus.eLpNorm_mul_le_supNorm_mul`](PDEResLib/ConvexIntegration/Operators/BilinearAntidivergenceBounds.lean#L74) | theorem | existed |
| [`Torus.IsPeriodic.eLpNorm_mul_le_supNorm_mul`](PDEResLib/ConvexIntegration/Operators/BilinearAntidivergenceBounds.lean#L84) | theorem | existed |
| [`Torus.eLpNorm_mul_le_of_abs_le`](PDEResLib/ConvexIntegration/Operators/BilinearAntidivergenceBounds.lean#L381) | theorem | existed |

### `ConvexIntegration.Operators.DirectionalAntidiv`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`ConvexIntegration.eLpNorm_sign_mul_le`](PDEResLib/ConvexIntegration/Operators/DirectionalAntidiv.lean#L414) | theorem | existed |
| [`ConvexIntegration.eLpNorm_smul_unitVec_le`](PDEResLib/ConvexIntegration/Operators/DirectionalAntidiv.lean#L448) | theorem | existed |

### `ConvexIntegration.Scheme.StepEstimatesLp`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`ConvexIntegration.toReal_eLpNorm_le_w1pNorm`](PDEResLib/ConvexIntegration/Scheme/StepEstimatesLp.lean#L50) | theorem | existed |
| [`ConvexIntegration.toReal_eLpNorm_pd_le_w1pNorm`](PDEResLib/ConvexIntegration/Scheme/StepEstimatesLp.lean#L55) | theorem | existed |
| [`ConvexIntegration.StepEstimatesLp.ρ_le`](PDEResLib/ConvexIntegration/Scheme/StepEstimatesLp.lean#L69) | theorem | new |
| [`ConvexIntegration.StepEstimatesLp.u_le`](PDEResLib/ConvexIntegration/Scheme/StepEstimatesLp.lean#L74) | theorem | new |
| [`ConvexIntegration.StepEstimatesLp.defect_le`](PDEResLib/ConvexIntegration/Scheme/StepEstimatesLp.lean#L81) | theorem | new |
| [`ConvexIntegration.StepEstimatesLp.defect_le_add`](PDEResLib/ConvexIntegration/Scheme/StepEstimatesLp.lean#L83) | theorem | new |
| [`ConvexIntegration.StepEstimatesLp.defect_le_self`](PDEResLib/ConvexIntegration/Scheme/StepEstimatesLp.lean#L86) | theorem | new |
| [`ConvexIntegration.w1pNorm_le_of_le`](PDEResLib/ConvexIntegration/Scheme/StepEstimatesLp.lean#L118) | theorem | existed |

### `ConvexIntegration.Torus.LpNorm`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`Torus.eLpNorm_add_left`](PDEResLib/ConvexIntegration/Torus/LpNorm.lean#L42) | theorem | existed |
| [`Torus.eLpNorm_add_right`](PDEResLib/ConvexIntegration/Torus/LpNorm.lean#L52) | theorem | existed |
| [`Torus.eLpNorm_nsmul`](PDEResLib/ConvexIntegration/Torus/LpNorm.lean#L58) | theorem | existed |
| [`Torus.eLpNorm_le_of_forall_le`](PDEResLib/ConvexIntegration/Torus/LpNorm.lean#L69) | theorem | existed |
| [`Torus.eLpNorm_le_of_forall_mem_cube_le`](PDEResLib/ConvexIntegration/Torus/LpNorm.lean#L76) | theorem | existed |

### `ConvexIntegration.Torus.LpTools`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`Torus.eLpNorm_apply_le`](PDEResLib/ConvexIntegration/Torus/LpTools.lean#L29) | theorem | existed |

### `ConvexIntegration.Torus.SmoothNorms`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`Torus.eLpNorm_le_supNorm`](PDEResLib/ConvexIntegration/Torus/SmoothNorms.lean#L63) | theorem | existed |

### `ConvexIntegration.Transport.Limit`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`ConvexIntegration.TendstoLocUnifLp.eventually`](PDEResLib/ConvexIntegration/Transport/Limit.lean#L45) | theorem | existed |
| [`ConvexIntegration.eLpNorm_sum_mul_le`](PDEResLib/ConvexIntegration/Transport/Limit.lean#L91) | theorem | existed |
| [`ConvexIntegration.norm_integral_le_eLpNorm_one`](PDEResLib/ConvexIntegration/Transport/Limit.lean#L138) | theorem | existed |

### `EllipticRegularity.Affine`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`EllipticRegularity.eLpNorm_comp_affine`](PDEResLib/EllipticRegularity/Affine.lean#L106) | theorem | existed |

### `EllipticRegularity.Elliptic.Energy.Euclidean.Sobolev`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`EllipticRegularity.eLpNorm_ofReal_rpow`](PDEResLib/EllipticRegularity/Elliptic/Energy/Euclidean/Sobolev.lean#L37) | theorem | existed |
| [`EllipticRegularity.eLpNorm_eq_lintegral_rpow`](PDEResLib/EllipticRegularity/Elliptic/Energy/Euclidean/Sobolev.lean#L46) | theorem | existed |

### `EllipticRegularity.Elliptic.Viscosity.MeasureEstimate`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`EllipticRegularity.measure_estimate_isPucciSuper_unit`](PDEResLib/EllipticRegularity/Elliptic/Viscosity/MeasureEstimate.lean#L88) | theorem | existed |
| [`EllipticRegularity.measure_estimate_isPucciSuper`](PDEResLib/EllipticRegularity/Elliptic/Viscosity/MeasureEstimate.lean#L260) | theorem | existed |

### `EllipticRegularity.Elliptic.Viscosity.PointEstimate`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`EllipticRegularity.dyadicPointEstimate_of_isPucciSuper`](PDEResLib/EllipticRegularity/Elliptic/Viscosity/PointEstimate.lean#L91) | theorem | existed |

### `EllipticRegularity.Kinetic.KernelConvolution`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`EllipticRegularity.KernelConvolution.eLpNorm_conv_le_top`](PDEResLib/EllipticRegularity/Kinetic/KernelConvolution.lean#L245) | theorem | existed |
| [`EllipticRegularity.KernelConvolution.eLpNorm_conv_le_top_left`](PDEResLib/EllipticRegularity/Kinetic/KernelConvolution.lean#L280) | theorem | existed |
| [`EllipticRegularity.KernelConvolution.eLpNorm_conv_le_top_right`](PDEResLib/EllipticRegularity/Kinetic/KernelConvolution.lean#L303) | theorem | existed |

### `EllipticRegularity.Parabolic.Euclidean.Sobolev`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`EllipticRegularity.eLpNorm_two_rpow_two`](PDEResLib/EllipticRegularity/Parabolic/Euclidean/Sobolev.lean#L78) | theorem | existed |

### `HyperbolicEquations.SymmetricSystems.Linear.L2.Friedrichs`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`HyperbolicEquations.SymmetricSystem.eLpNorm_le_add3`](PDEResLib/HyperbolicEquations/SymmetricSystems/Linear/L2/Friedrichs.lean#L397) | theorem | existed |

### `KineticTheory.Boltzmann.NonCutoff.KineticBlocks.DyadicKineticFactor`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`KineticTheory.Boltzmann.NonCutoff.eLpNorm_window_convolution_annulus_kineticPower_le_top`](PDEResLib/KineticTheory/Boltzmann/NonCutoff/KineticBlocks/DyadicKineticFactor.lean#L104) | theorem | existed |

### `KineticTheory.Boltzmann.NonCutoff.KineticBlocks.LocalizedPowers`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.eLpNorm_convolution_indicator_ball_norm_rpow_mul_le_top`](PDEResLib/KineticTheory/Boltzmann/NonCutoff/KineticBlocks/LocalizedPowers.lean#L231) | theorem | existed |
| [`PDEResLib.eLpNorm_convolution_indicator_annulus_norm_rpow_mul_le_top`](PDEResLib/KineticTheory/Boltzmann/NonCutoff/KineticBlocks/LocalizedPowers.lean#L563) | theorem | existed |

### `KineticTheory.Boltzmann.NonCutoff.KineticBlocks.ScaledPowerCommutator`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.eLpNorm_scaledKernel_convolution_annulus_norm_rpow_le_top`](PDEResLib/KineticTheory/Boltzmann/NonCutoff/KineticBlocks/ScaledPowerCommutator.lean#L324) | theorem | existed |

### `KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.CommutatorFar`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`KineticTheory.Boltzmann.AMUXY.JFA.root_weightedVelocityEnergy`](PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Commutators/CommutatorFar.lean#L31) | theorem (private) | existed |
| [`KineticTheory.Boltzmann.AMUXY.JFA.enorm_far_angularTerm_weighted_le`](PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Commutators/CommutatorFar.lean#L104) | theorem (private) | existed |
| [`KineticTheory.Boltzmann.AMUXY.JFA.enorm_far_angularTerm_background_le`](PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/Commutators/CommutatorFar.lean#L134) | theorem (private) | existed |

### `KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.GaussianLocalization.PerturbativeTrilinear`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`KineticTheory.Boltzmann.NonCutoff.eLpNorm_two_bracket_mul_eq`](PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/GaussianLocalization/PerturbativeTrilinear.lean#L505) | theorem | existed |

### `KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`KineticTheory.Boltzmann.AMUXY.JFA.weightedVelocityEnergy_eq_eLpNorm_sq`](PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/VelocityDomain/FormApproximation.lean#L23) | theorem | existed |

### `KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightedEnergy`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`KineticTheory.Boltzmann.weightedVelocityEnergy_eq_eLpNorm_sq`](PDEResLib/KineticTheory/Boltzmann/NonCutoff/TrilinearEstimates/VelocityDomain/WeightedEnergy.lean#L19) | theorem | existed |

### `Toolkit.FunctionSpaces.Besov.Paraproduct.Commutator`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`Besov.Commutator.eLpNorm_mul_le_top_mul`](PDEResLib/Toolkit/FunctionSpaces/Besov/Paraproduct/Commutator.lean#L252) | theorem | existed |
| [`Besov.Commutator.eLpNorm_mul_le_mul_top`](PDEResLib/Toolkit/FunctionSpaces/Besov/Paraproduct/Commutator.lean#L278) | theorem | existed |

### `Toolkit.FunctionSpaces.Besov.Paraproduct.Moments`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`Besov.MomentsAux.eLpNorm_fderiv_apply_le`](PDEResLib/Toolkit/FunctionSpaces/Besov/Paraproduct/Moments.lean#L284) | theorem | existed |

### `Toolkit.FunctionSpaces.Besov.Space.L2`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`Besov.Cutoff.eLpNorm_two_sq`](PDEResLib/Toolkit/FunctionSpaces/Besov/Space/L2.lean#L170) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Basic.Homogeneous`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.homogeneousWkpENorm_of_exists`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Homogeneous.lean#L102) | theorem | existed |
| [`PDEResLib.HasWeakFTaylorSeriesUpTo.homogeneousWkpENorm_eq`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Homogeneous.lean#L117) | theorem | existed |
| [`PDEResLib.homogeneousWkpENorm_zero_order`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Homogeneous.lean#L126) | theorem | existed |
| [`PDEResLib.memLp_iff_eLpNorm_toFrobenius_lt_top`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Homogeneous.lean#L139) | theorem (private) | existed |
| [`PDEResLib.homogeneousWkpENorm_of_contDiffOn`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Homogeneous.lean#L239) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Basic.Lp`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.eLpNorm_rpow_toReal_eq_lintegral`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Lp.lean#L84) | theorem | existed |
| [`PDEResLib.eLpNorm_two_sq`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Lp.lean#L97) | theorem | existed |
| [`PDEResLib.eLpNorm_restrict_iUnion_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Lp.lean#L117) | theorem | existed |
| [`PDEResLib.eLpNorm_le_of_norm_le_of_support_subset`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Lp.lean#L216) | theorem | existed |
| [`PDEResLib.sum_eLpNorm_rpow_restrict_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Lp.lean#L241) | theorem | existed |
| [`PDEResLib.eLpNorm_rpow_smul`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Lp.lean#L327) | theorem | existed |
| [`PDEResLib.eLpNorm_const_mul_ennreal`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Lp.lean#L372) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Basic.MemWkp`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.eLpNorm_weakFDeriv`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/MemWkp.lean#L342) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Basic.WeakDerivatives.LaplacianHessian`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.tendsto_eLpNorm_apply_sub`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/WeakDerivatives/LaplacianHessian.lean#L291) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Basic.Zero`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.tendsto_eLpNorm_zero_of_ae_le_mul`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Zero.lean#L111) | theorem | existed |
| [`PDEResLib.eLpNorm_fderiv_restrict_eq_of_tsupport_subset`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Zero.lean#L193) | theorem | existed |
| [`PDEResLib.tendsto_eLpNorm_toFrobenius_iff`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Zero.lean#L398) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Bessel.Fourier`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.eLpNorm_two_hsMeasure`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Bessel/Fourier.lean#L154) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Bessel.Multipliers.Basic`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.BesselPotentialSpace.IsMultiplier.eLpNorm_smul_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Bessel/Multipliers/Basic.lean#L156) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Bessel.Products.Basic`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.eLpNorm_hsMeasure_eq_eLpNorm_bracket_mul`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Bessel/Products/Basic.lean#L125) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Modulation`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.eLpNorm_bracket_smul_sq`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Bessel/Weighted/Modulation.lean#L604) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Linear`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.eLpNorm_comp_homothety_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/ChangeOfVariables/Linear.lean#L406) | theorem | existed |
| [`PDEResLib.eLpNorm_comp_add_smul_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/ChangeOfVariables/Linear.lean#L425) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Calculus.Lattice.Zero`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.tendsto_eLpNorm_posPart_sub`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/Lattice/Zero.lean#L56) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Friedrichs`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.eLpNorm_le_of_enorm_le_boxKernel`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Calculus/Mollification/Friedrichs.lean#L247) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.Averaging`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.eLpNorm_le_iff_lintegral_rpow_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/Cone/Averaging.lean#L378) | theorem | existed |
| [`PDEResLib.enorm_coneAverage_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/Cone/Averaging.lean#L432) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.AveragingLp`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.eLpNorm_restrict_union_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/Cone/AveragingLp.lean#L66) | theorem | existed |
| [`PDEResLib.eLpNorm_restrict_le_sum`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/Cone/AveragingLp.lean#L87) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Embeddings.Holder.Basic`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.eLpNorm_le_add_of_norm_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/Holder/Basic.lean#L57) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Embeddings.Holder.OscillationEstimate`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.homothety_lintegral_fderiv_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/Holder/OscillationEstimate.lean#L179) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Embeddings.Parabolic`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.eLpNorm_ofReal_rpow_eq_lintegral`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/Parabolic.lean#L45) | theorem (private) | existed |
| [`PDEResLib.exists_eLpNorm_le_parabolic_mul`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/Parabolic.lean#L53) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.LipschitzLocal`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.enorm_le_eLpNorm_top_of_continuousOn`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/Representatives/LipschitzLocal.lean#L47) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Euclidean`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.sum_eLpNorm_apply_single_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/SobolevInequality/Euclidean.lean#L72) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.GagliardoNirenberg`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.eLpNorm_mul_self`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Embeddings/SobolevInequality/GagliardoNirenberg.lean#L138) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Fractional.Compactness.Rellich`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.eLpNorm_sub_rpow_le_fracDiffENorm`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Compactness/Rellich.lean#L119) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Fractional.Homogeneous`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.homogeneousWspENorm_zero_order`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean#L123) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Fractional.Seminorm`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.fracDiffENorm_univ`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Seminorm.lean#L216) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Library.FourierSobolevApparatus`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`Library.HomogeneousHsSpaceRef.eLpNorm_two_homMeasure`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Library/FourierSobolevApparatus.lean#L266) | theorem | existed |
| [`Library.HsSpaceRef.eLpNorm_two_hsMeasure`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Library/FourierSobolevApparatus.lean#L351) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Library.SobolevBallExtension`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`Library.Sobolev.eLpNorm_mul_le_of_abs_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Library/SobolevBallExtension.lean#L141) | theorem | existed |

### `Toolkit.FunctionSpaces.Sobolev.Traces.Operator`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.eLpNorm_le_of_lintegral_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Traces/Operator.lean#L124) | theorem (private) | existed |

### `Toolkit.FunctionSpaces.Sobolev.Weighted.SqrtIso`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.eLpNorm_sqrt_smul`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Weighted/SqrtIso.lean#L45) | theorem | existed |

### `Toolkit.FunctionalAnalysis.Library.IntegralOperatorsL2`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`Library.L2Mul.eLpNorm_mul_le_of_ae_bound`](PDEResLib/Toolkit/FunctionalAnalysis/Library/IntegralOperatorsL2.lean#L60) | theorem | existed |

### `Toolkit.HarmonicAnalysis.Contrib.B46.Ref.Background.HarmonicAnalysis.ConvolutionL2Fourier`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`GraduateBatchB46.Library.ConvolutionL2.enorm_fourierInv_le`](PDEResLib/Toolkit/HarmonicAnalysis/Contrib/B46/Ref/Background/HarmonicAnalysis/ConvolutionL2Fourier.lean#L226) | theorem | existed |

### `Toolkit.HarmonicAnalysis.Fourier.ConvolutionL2Fourier`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`ConvolutionL2.eLpNorm_two_eq`](PDEResLib/Toolkit/HarmonicAnalysis/Fourier/ConvolutionL2Fourier.lean#L74) | theorem | existed |

### `Toolkit.HarmonicAnalysis.Library.CalderonZygmundLaplacian`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`Library.CZLaplacian.eLpNorm_ofReal_comp`](PDEResLib/Toolkit/HarmonicAnalysis/Library/CalderonZygmundLaplacian.lean#L213) | theorem | existed |

### `Toolkit.HarmonicAnalysis.Library.FourierTransform`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`Library.ConvolutionL2.eLpNorm_two_eq`](PDEResLib/Toolkit/HarmonicAnalysis/Library/FourierTransform.lean#L110) | theorem | existed |

### `Toolkit.HarmonicAnalysis.Library.SingularIntegrals`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`Library.CZKernel.eLpNorm_le_of_lintegral_rpow_le`](PDEResLib/Toolkit/HarmonicAnalysis/Library/SingularIntegrals.lean#L1168) | theorem | existed |

### `Toolkit.HarmonicAnalysis.Multipliers.ConvolutionMultiplierCompact`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`ConvolutionMultiplierCompact.eLpNorm_Tfun_le`](PDEResLib/Toolkit/HarmonicAnalysis/Multipliers/ConvolutionMultiplierCompact.lean#L109) | theorem | existed |
| [`ConvolutionMultiplierCompact.eLpNorm_mul_le`](PDEResLib/Toolkit/HarmonicAnalysis/Multipliers/ConvolutionMultiplierCompact.lean#L282) | theorem | existed |

### `Toolkit.MeasureTheory.Convolution.Mollifier`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.eLpNorm_convolution_le_of_bounded`](PDEResLib/Toolkit/MeasureTheory/Convolution/Mollifier.lean#L525) | theorem (private) | existed |

### `Toolkit.MeasureTheory.Convolution.YoungENNReal`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.eLpNorm_le_lintegral_mul_of_enorm_le_of_measurable`](PDEResLib/Toolkit/MeasureTheory/Convolution/YoungENNReal.lean#L142) | theorem (private) | existed |
| [`PDEResLib.eLpNorm_le_lintegral_mul_of_enorm_le`](PDEResLib/Toolkit/MeasureTheory/Convolution/YoungENNReal.lean#L196) | theorem | existed |

### `Toolkit.MeasureTheory.Convolution.YoungInequality`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`YoungConvolution.eLpNorm_convolution_le_top_left`](PDEResLib/Toolkit/MeasureTheory/Convolution/YoungInequality.lean#L111) | theorem | existed |
| [`YoungConvolution.eLpNorm_convolution_le_top_right`](PDEResLib/Toolkit/MeasureTheory/Convolution/YoungInequality.lean#L117) | theorem | existed |

### `Toolkit.MeasureTheory.Integrals.RadialIntegrals`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.eLpNorm_prod_le_of_le_mul`](PDEResLib/Toolkit/MeasureTheory/Integrals/RadialIntegrals.lean#L567) | theorem | existed |

### `Toolkit.MeasureTheory.Library.LpInequalities`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`Library.YoungConvolution.eLpNorm_convolution_le_top_left`](PDEResLib/Toolkit/MeasureTheory/Library/LpInequalities.lean#L1181) | theorem | existed |
| [`Library.YoungConvolution.eLpNorm_convolution_le_top_right`](PDEResLib/Toolkit/MeasureTheory/Library/LpInequalities.lean#L1200) | theorem | existed |
| [`Library.YoungConvolution.eLpNorm_convolution_le_bilin_top_left`](PDEResLib/Toolkit/MeasureTheory/Library/LpInequalities.lean#L2155) | theorem | existed |
| [`Library.YoungConvolution.eLpNorm_convolution_le_bilin_top_right`](PDEResLib/Toolkit/MeasureTheory/Library/LpInequalities.lean#L2174) | theorem | existed |

### `Toolkit.MeasureTheory.Lp.WeightedLpApproximation`

| Declaration | Kind | Original |
| --- | --- | --- |
| [`PDEResLib.eLpNorm_indicator_mul_sub_le`](PDEResLib/Toolkit/MeasureTheory/Lp/WeightedLpApproximation.lean#L20) | theorem (private) | existed |

## 4. Statements that depend on it only through a definition

The **Through** column shows up to three listed definitions that appear in the statement; root definitions are shown first.

### `ConvexIntegration.Diffeo.Sobolev`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`Torus.SDiff.w1pNorm_pullback_le`](PDEResLib/ConvexIntegration/Diffeo/Sobolev.lean#L90) | theorem | existed | `ConvexIntegration.w1pNorm` |

### `ConvexIntegration.Scheme.ExactPreservation`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`ConvexIntegration.w1pNorm_mono_exponent`](PDEResLib/ConvexIntegration/Scheme/ExactPreservation.lean#L30) | theorem | existed | `ConvexIntegration.w1pNorm` |

### `ConvexIntegration.Scheme.LimitContinuity`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`ConvexIntegration.continuousLp_of_limit`](PDEResLib/ConvexIntegration/Scheme/LimitContinuity.lean#L56) | theorem | existed | `ConvexIntegration.ContinuousLp` |
| [`ConvexIntegration.LpIterationData.toReal_pos_p`](PDEResLib/ConvexIntegration/Scheme/LimitContinuity.lean#L128) | theorem | existed | `ConvexIntegration.LpIterationData` |
| [`ConvexIntegration.LpIterationData.toReal_pos_p'`](PDEResLib/ConvexIntegration/Scheme/LimitContinuity.lean#L134) | theorem | existed | `ConvexIntegration.LpIterationData` |
| [`ConvexIntegration.LpIterationData.continuousLp_ρ`](PDEResLib/ConvexIntegration/Scheme/LimitContinuity.lean#L142) | theorem | existed | `ConvexIntegration.ContinuousLp`, `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.s₀` … |
| [`ConvexIntegration.LpIterationData.continuousLp_u`](PDEResLib/ConvexIntegration/Scheme/LimitContinuity.lean#L150) | theorem | existed | `ConvexIntegration.ContinuousLp`, `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.s₀` … |
| [`ConvexIntegration.LpIterationData.eLpNorm_ρ_sub_ρ₀_le`](PDEResLib/ConvexIntegration/Scheme/LimitContinuity.lean#L158) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.s₀`, `ConvexIntegration.LpIterationData.ρ` … |

### `ConvexIntegration.Scheme.LimitFunctions`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`ConvexIntegration.LpIterationData.M_pos`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L39) | theorem | new | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.M` |
| [`ConvexIntegration.LpIterationData.hp`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L41) | theorem | new | `ConvexIntegration.LpIterationData` |
| [`ConvexIntegration.LpIterationData.hp'`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L43) | theorem | new | `ConvexIntegration.LpIterationData` |
| [`ConvexIntegration.LpIterationData.step`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L45) | theorem | new | `ConvexIntegration.LpIterationData`, `ConvexIntegration.HasStepLp`, `ConvexIntegration.LpIterationData.M` |
| [`ConvexIntegration.LpIterationData.η_pos`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L49) | theorem | new | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.η` |
| [`ConvexIntegration.LpIterationData.hasStep`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L64) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sch` |
| [`ConvexIntegration.LpIterationData.sq_zero`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L70) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sq`, `ConvexIntegration.LpIterationData.s₀` |
| [`ConvexIntegration.LpIterationData.step_spec`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L73) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sch`, `ConvexIntegration.LpIterationData.η` … |
| [`ConvexIntegration.LpIterationData.sch_ρ`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L79) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sch` |
| [`ConvexIntegration.LpIterationData.sch_u`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L82) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sch` |
| [`ConvexIntegration.LpIterationData.sch_w`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L85) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sch` |
| [`ConvexIntegration.LpIterationData.sch_defect`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L87) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sch` |
| [`ConvexIntegration.LpIterationData.sch_M`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L90) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sch`, `ConvexIntegration.LpIterationData.M` |
| [`ConvexIntegration.LpIterationData.sch_a`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L92) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sch` |
| [`ConvexIntegration.LpIterationData.sch_b`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L94) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sch` |
| [`ConvexIntegration.LpIterationData.ρ_sq_eq_off`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L115) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sch`, `ConvexIntegration.LpIterationData.sq` … |
| [`ConvexIntegration.LpIterationData.u_sq_eq_off`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L122) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sch`, `ConvexIntegration.LpIterationData.sq` … |
| [`ConvexIntegration.LpIterationData.w_sq_eq_off`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L129) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sch`, `ConvexIntegration.LpIterationData.sq` … |
| [`ConvexIntegration.LpIterationData.tendsto_limρ`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L148) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sq`, `ConvexIntegration.LpIterationData.limρ` |
| [`ConvexIntegration.LpIterationData.tendsto_limu`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L154) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sq`, `ConvexIntegration.LpIterationData.limu` |
| [`ConvexIntegration.LpIterationData.tendsto_limw`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L160) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sq`, `ConvexIntegration.LpIterationData.limw` |
| [`ConvexIntegration.LpIterationData.tendstoLocallyUniformlyOn_ρ`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L164) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sq`, `ConvexIntegration.LpIterationData.limρ` |
| [`ConvexIntegration.LpIterationData.tendstoLocallyUniformlyOn_u`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L171) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sq`, `ConvexIntegration.LpIterationData.limu` |
| [`ConvexIntegration.LpIterationData.tendstoUniformly_w`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L178) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sq`, `ConvexIntegration.LpIterationData.limw` |
| [`ConvexIntegration.LpIterationData.continuousOn_limρ`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L188) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.limρ` |
| [`ConvexIntegration.LpIterationData.continuousOn_limu`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L193) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.limu` |
| [`ConvexIntegration.LpIterationData.continuous_limw`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L198) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.limw` |
| [`ConvexIntegration.LpIterationData.limw_eq_off`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L202) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.limw`, `ConvexIntegration.LpIterationData.s₀` |
| [`ConvexIntegration.LpIterationData.defect_sq_le`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L211) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sq` |
| [`ConvexIntegration.LpIterationData.norm_limρ_sub_le`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L219) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.limρ`, `ConvexIntegration.LpIterationData.s₀` … |
| [`ConvexIntegration.LpIterationData.norm_limρ_sub_le_of_R_eq_zero`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L227) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.s₀`, `ConvexIntegration.LpIterationData.limρ` … |
| [`ConvexIntegration.LpIterationData.norm_limu_sub_le`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L236) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.limu`, `ConvexIntegration.LpIterationData.s₀` … |
| [`ConvexIntegration.LpIterationData.norm_limu_sub_le_of_R_eq_zero`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L245) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.s₀`, `ConvexIntegration.LpIterationData.limu` … |
| [`ConvexIntegration.LpIterationData.ρ_eq_of_mem`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L270) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.ρ`, `ConvexIntegration.LpIterationData.limρ` |
| [`ConvexIntegration.LpIterationData.ρ_eq_of_notMem`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L274) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.ρ`, `ConvexIntegration.LpIterationData.s₀` |
| [`ConvexIntegration.LpIterationData.u_eq_of_mem`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L278) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.u`, `ConvexIntegration.LpIterationData.limu` |
| [`ConvexIntegration.LpIterationData.u_eq_of_notMem`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L282) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.u`, `ConvexIntegration.LpIterationData.s₀` |
| [`ConvexIntegration.LpIterationData.Du_eq`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L286) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.Du`, `ConvexIntegration.LpIterationData.limw` |
| [`ConvexIntegration.LpIterationData.ρ_zero`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L289) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.ρ`, `ConvexIntegration.LpIterationData.s₀` |
| [`ConvexIntegration.LpIterationData.ρ_one`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L291) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.ρ`, `ConvexIntegration.LpIterationData.s₀` |
| [`ConvexIntegration.LpIterationData.u_zero`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L293) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.u`, `ConvexIntegration.LpIterationData.s₀` |
| [`ConvexIntegration.LpIterationData.u_one`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L295) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.u`, `ConvexIntegration.LpIterationData.s₀` |
| [`ConvexIntegration.LpIterationData.memLp_ρ`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L298) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.ρ` |
| [`ConvexIntegration.LpIterationData.memLp_u`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L304) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.u` |
| [`ConvexIntegration.LpIterationData.memLp_Du`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L310) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.Du` |
| [`ConvexIntegration.LpIterationData.eLpNorm_ρ_sq_sub_ρ`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L315) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sq`, `ConvexIntegration.LpIterationData.ρ` … |
| [`ConvexIntegration.LpIterationData.eLpNorm_u_sq_sub_u`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L322) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sq`, `ConvexIntegration.LpIterationData.u` … |
| [`ConvexIntegration.LpIterationData.eLpNorm_ρ_sub_ρ₀`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L330) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.ρ`, `ConvexIntegration.LpIterationData.s₀` … |
| [`ConvexIntegration.LpIterationData.eLpNorm_u_sub_u₀`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean#L336) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.u`, `ConvexIntegration.LpIterationData.s₀` … |
| [`ConvexIntegration.LpIterationData.limρ.congr_simp`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean) | theorem | new | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.limρ` |
| [`ConvexIntegration.LpIterationData.limu.congr_simp`](PDEResLib/ConvexIntegration/Scheme/LimitFunctions.lean) | theorem | new | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.limu` |

### `ConvexIntegration.Scheme.LimitSobolev`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`ConvexIntegration.continuousW1p_of_tendsto_w`](PDEResLib/ConvexIntegration/Scheme/LimitSobolev.lean#L199) | theorem | existed | `ConvexIntegration.ContinuousW1p` |
| [`ConvexIntegration.LpIterationData.u_ae_eq_limw_fst`](PDEResLib/ConvexIntegration/Scheme/LimitSobolev.lean#L243) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.u`, `ConvexIntegration.LpIterationData.limw` |
| [`ConvexIntegration.LpIterationData.continuousW1p`](PDEResLib/ConvexIntegration/Scheme/LimitSobolev.lean#L258) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.ContinuousW1p`, `ConvexIntegration.LpIterationData.u` |

### `ConvexIntegration.Scheme.LimitWeak`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`ConvexIntegration.LpIterationData.tendstoLocUnifLp_ρ`](PDEResLib/ConvexIntegration/Scheme/LimitWeak.lean#L44) | theorem | existed | `ConvexIntegration.TendstoLocUnifLp`, `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sq` … |
| [`ConvexIntegration.LpIterationData.tendstoLocUnifLp_u`](PDEResLib/ConvexIntegration/Scheme/LimitWeak.lean#L57) | theorem | existed | `ConvexIntegration.TendstoLocUnifLp`, `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sq` … |
| [`ConvexIntegration.LpIterationData.tendstoLocUnifLp_R`](PDEResLib/ConvexIntegration/Scheme/LimitWeak.lean#L71) | theorem | existed | `ConvexIntegration.TendstoLocUnifLp`, `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sq` |
| [`ConvexIntegration.LpIterationData.locBddLp_ρ`](PDEResLib/ConvexIntegration/Scheme/LimitWeak.lean#L99) | theorem | existed | `ConvexIntegration.LocBddLp`, `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.ρ` |
| [`ConvexIntegration.LpIterationData.locBddLp_u`](PDEResLib/ConvexIntegration/Scheme/LimitWeak.lean#L109) | theorem | existed | `ConvexIntegration.LocBddLp`, `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.u` |
| [`ConvexIntegration.LpIterationData.limitData`](PDEResLib/ConvexIntegration/Scheme/LimitWeak.lean#L119) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LimitData`, `ConvexIntegration.LpIterationData.sq` … |
| [`ConvexIntegration.LpIterationData.isWeakSolution`](PDEResLib/ConvexIntegration/Scheme/LimitWeak.lean#L134) | theorem | existed | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.ρ`, `ConvexIntegration.LpIterationData.u` |
| [`ConvexIntegration.LpIterationData.sq.congr_simp`](PDEResLib/ConvexIntegration/Scheme/LimitWeak.lean) | theorem | new | `ConvexIntegration.LpIterationData`, `ConvexIntegration.LpIterationData.sq` |

### `ConvexIntegration.Scheme.LpScheme`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`ConvexIntegration.ClassicalDefect.norm_w_sub_le`](PDEResLib/ConvexIntegration/Scheme/LpScheme.lean#L137) | theorem | existed | `ConvexIntegration.w1pNorm` |
| [`ConvexIntegration.hasStep_of_hasStepLp`](PDEResLib/ConvexIntegration/Scheme/LpScheme.lean#L164) | theorem | existed | `ConvexIntegration.HasStepLp` |

### `ConvexIntegration.Scheme.LpSummable`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`ConvexIntegration.LpSummableSeq.continuousLp_f`](PDEResLib/ConvexIntegration/Scheme/LpSummable.lean#L133) | theorem | existed | `ConvexIntegration.ContinuousLp` |
| [`ConvexIntegration.LpSummableSeq.tendstoLocUnifLp_f`](PDEResLib/ConvexIntegration/Scheme/LpSummable.lean#L165) | theorem | existed | `ConvexIntegration.TendstoLocUnifLp` |
| [`ConvexIntegration.LpSummableSeq.locBddLp_f`](PDEResLib/ConvexIntegration/Scheme/LpSummable.lean#L180) | theorem | existed | `ConvexIntegration.LocBddLp` |

### `ConvexIntegration.Scheme.StepEstimatesLp`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`ConvexIntegration.w1pNorm_eq_of_contDiff`](PDEResLib/ConvexIntegration/Scheme/StepEstimatesLp.lean#L37) | theorem | new | `ConvexIntegration.w1pNorm` |
| [`ConvexIntegration.w1pNorm_nonneg`](PDEResLib/ConvexIntegration/Scheme/StepEstimatesLp.lean#L46) | theorem | existed | `ConvexIntegration.w1pNorm` |
| [`ConvexIntegration.StepEstimatesLp.ρ_eq`](PDEResLib/ConvexIntegration/Scheme/StepEstimatesLp.lean#L72) | theorem | new | `ConvexIntegration.StepEstimatesLp` |
| [`ConvexIntegration.StepEstimatesLp.u_eq`](PDEResLib/ConvexIntegration/Scheme/StepEstimatesLp.lean#L77) | theorem | new | `ConvexIntegration.StepEstimatesLp` |
| [`ConvexIntegration.StepEstimatesLp.w_le`](PDEResLib/ConvexIntegration/Scheme/StepEstimatesLp.lean#L79) | theorem | new | `ConvexIntegration.StepEstimatesLp`, `ConvexIntegration.w1pNorm` |
| [`ConvexIntegration.w1pNorm_zero_fun`](PDEResLib/ConvexIntegration/Scheme/StepEstimatesLp.lean#L100) | theorem | existed | `ConvexIntegration.w1pNorm` |
| [`ConvexIntegration.w1pNorm_zero`](PDEResLib/ConvexIntegration/Scheme/StepEstimatesLp.lean#L113) | theorem | existed | `ConvexIntegration.w1pNorm` |
| [`ConvexIntegration.w1pNorm_add_le`](PDEResLib/ConvexIntegration/Scheme/StepEstimatesLp.lean#L130) | theorem | existed | `ConvexIntegration.w1pNorm` |

### `ConvexIntegration.Torus.EstimateTools`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`ConvexIntegration.w1pNorm_const_smul`](PDEResLib/ConvexIntegration/Torus/EstimateTools.lean#L119) | theorem | existed | `ConvexIntegration.w1pNorm` |
| [`ConvexIntegration.w1pNorm_sum_le`](PDEResLib/ConvexIntegration/Torus/EstimateTools.lean#L129) | theorem | existed | `ConvexIntegration.w1pNorm` |
| [`ConvexIntegration.w1pNorm.congr_simp`](PDEResLib/ConvexIntegration/Torus/EstimateTools.lean) | theorem | new | `ConvexIntegration.w1pNorm` |

### `ConvexIntegration.Transport.Limit`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`ConvexIntegration.LimitData.weak`](PDEResLib/ConvexIntegration/Transport/Limit.lean#L338) | theorem | new | `ConvexIntegration.LimitData` |
| [`ConvexIntegration.LimitData.ρq_memLp`](PDEResLib/ConvexIntegration/Transport/Limit.lean#L341) | theorem | new | `ConvexIntegration.LimitData` |
| [`ConvexIntegration.LimitData.uq_memLp`](PDEResLib/ConvexIntegration/Transport/Limit.lean#L344) | theorem | new | `ConvexIntegration.LimitData` |
| [`ConvexIntegration.LimitData.Rq_memLp`](PDEResLib/ConvexIntegration/Transport/Limit.lean#L347) | theorem | new | `ConvexIntegration.LimitData` |
| [`ConvexIntegration.LimitData.ρ_memLp`](PDEResLib/ConvexIntegration/Transport/Limit.lean#L349) | theorem | new | `ConvexIntegration.LimitData` |
| [`ConvexIntegration.LimitData.u_memLp`](PDEResLib/ConvexIntegration/Transport/Limit.lean#L352) | theorem | new | `ConvexIntegration.LimitData` |
| [`ConvexIntegration.LimitData.ρ_bdd`](PDEResLib/ConvexIntegration/Transport/Limit.lean#L354) | theorem | new | `ConvexIntegration.LocBddLp`, `ConvexIntegration.LimitData` |
| [`ConvexIntegration.LimitData.u_bdd`](PDEResLib/ConvexIntegration/Transport/Limit.lean#L356) | theorem | new | `ConvexIntegration.LocBddLp`, `ConvexIntegration.LimitData` |
| [`ConvexIntegration.LimitData.ρ_lim`](PDEResLib/ConvexIntegration/Transport/Limit.lean#L359) | theorem | new | `ConvexIntegration.TendstoLocUnifLp`, `ConvexIntegration.LimitData` |
| [`ConvexIntegration.LimitData.u_lim`](PDEResLib/ConvexIntegration/Transport/Limit.lean#L362) | theorem | new | `ConvexIntegration.TendstoLocUnifLp`, `ConvexIntegration.LimitData` |
| [`ConvexIntegration.LimitData.R_lim`](PDEResLib/ConvexIntegration/Transport/Limit.lean#L364) | theorem | new | `ConvexIntegration.TendstoLocUnifLp`, `ConvexIntegration.LimitData` |
| [`ConvexIntegration.LimitData.tendstoUniformlyOn_integral_weakIntegrand`](PDEResLib/ConvexIntegration/Transport/Limit.lean#L373) | theorem | existed | `ConvexIntegration.LimitData` |
| [`ConvexIntegration.LimitData.tendstoUniformlyOn_integral_defectIntegrand`](PDEResLib/ConvexIntegration/Transport/Limit.lean#L448) | theorem | existed | `ConvexIntegration.LimitData` |
| [`ConvexIntegration.LimitData.isWeakSolution`](PDEResLib/ConvexIntegration/Transport/Limit.lean#L474) | theorem | existed | `ConvexIntegration.LimitData` |

### `ConvexIntegration.Transport.LpContinuity`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`ConvexIntegration.ContinuousLp.mono`](PDEResLib/ConvexIntegration/Transport/LpContinuity.lean#L36) | theorem | existed | `ConvexIntegration.ContinuousLp` |
| [`ConvexIntegration.ContinuousLp.congr`](PDEResLib/ConvexIntegration/Transport/LpContinuity.lean#L41) | theorem | existed | `ConvexIntegration.ContinuousLp` |
| [`ConvexIntegration.IsSmoothPeriodic.continuousLp`](PDEResLib/ConvexIntegration/Transport/LpContinuity.lean#L97) | theorem | existed | `ConvexIntegration.ContinuousLp` |

### `KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Carleman.CompactSupportEnergy`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`KineticTheory.Boltzmann.fracDiffENorm_sq_eq_lintegral_polar_difference`](PDEResLib/KineticTheory/Boltzmann/NonCutoff/NonIsotropicNorm/Carleman/CompactSupportEnergy.lean#L242) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`KineticTheory.Boltzmann.exists_nonIsotropicEnergy_comparable_fracDiff_of_support`](PDEResLib/KineticTheory/Boltzmann/NonCutoff/NonIsotropicNorm/Carleman/CompactSupportEnergy.lean#L385) | theorem | existed | `PDEResLib.fracDiffENorm` |

### `Toolkit.FunctionSpaces.Sobolev.Basic.Homogeneous`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`PDEResLib.homogeneousWkpENorm_of_not`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Homogeneous.lean#L112) | theorem | existed | `PDEResLib.homogeneousWkpENorm` |
| [`PDEResLib.MemWkp.homogeneousWkpENorm_lt_top`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Homogeneous.lean#L153) | theorem | existed | `PDEResLib.homogeneousWkpENorm` |
| [`PDEResLib.homogeneousWkpENorm_zero`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Homogeneous.lean#L162) | theorem | existed | `PDEResLib.homogeneousWkpENorm` |
| [`PDEResLib.homogeneousWkpENorm_const_smul`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Homogeneous.lean#L177) | theorem | existed | `PDEResLib.homogeneousWkpENorm` |
| [`PDEResLib.homogeneousWkpENorm_neg`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Homogeneous.lean#L191) | theorem | existed | `PDEResLib.homogeneousWkpENorm` |
| [`PDEResLib.homogeneousWkpENorm_add_le_aux`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Homogeneous.lean#L198) | theorem (private) | existed | `PDEResLib.homogeneousWkpENorm` |
| [`PDEResLib.homogeneousWkpENorm_add_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Homogeneous.lean#L217) | theorem | existed | `PDEResLib.homogeneousWkpENorm` |
| [`PDEResLib.homogeneousWkpENorm_eq_zero_of_contDiffOn`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Homogeneous.lean#L246) | theorem | existed | `PDEResLib.homogeneousWkpENorm` |
| [`PDEResLib.homogeneousWkpENorm_const`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Homogeneous.lean#L257) | theorem | existed | `PDEResLib.homogeneousWkpENorm` |
| [`PDEResLib.homogeneousWkpENorm.congr_simp`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Basic/Homogeneous.lean) | theorem | new | `PDEResLib.homogeneousWkpENorm` |

### `Toolkit.FunctionSpaces.Sobolev.Fractional.Calculus.Density`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`PDEResLib.tendsto_fracDiffENorm_normed_convolution_sub_aux`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Calculus/Density.lean#L90) | theorem (private) | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.tendsto_fracDiffENorm_normed_convolution_sub`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Calculus/Density.lean#L157) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.exists_fracDiffENorm_le_of_contDiff`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Calculus/Density.lean#L180) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.tendsto_cutoff_smul_sub`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Calculus/Density.lean#L239) | theorem | existed | `PDEResLib.fracDiffENorm` |

### `Toolkit.FunctionSpaces.Sobolev.Fractional.Calculus.Multiplier`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`PDEResLib.fracDiffENorm_smul_le_aux`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Calculus/Multiplier.lean#L154) | theorem (private) | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_smul_le_of_lipschitzOnWith`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Calculus/Multiplier.lean#L196) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_smul_lt_top_of_lipschitzOnWith`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Calculus/Multiplier.lean#L213) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_smul_le_of_lipschitzWith`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Calculus/Multiplier.lean#L228) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_rpow_le_of_support_subset`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Calculus/Multiplier.lean#L257) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_lt_top_of_lipschitzWith`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Calculus/Multiplier.lean#L325) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_lt_top_of_contDiff`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Calculus/Multiplier.lean#L339) | theorem | existed | `PDEResLib.fracDiffENorm` |

### `Toolkit.FunctionSpaces.Sobolev.Fractional.Calculus.SmoothMultiplier`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`PDEResLib.fracDiffENorm_bilin_le_of_lipschitzOnWith`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Calculus/SmoothMultiplier.lean#L81) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_bilin_lt_top_of_lipschitzOnWith`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Calculus/SmoothMultiplier.lean#L135) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.MemWsp.contDiffOn_smul`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Calculus/SmoothMultiplier.lean#L161) | theorem | existed | `PDEResLib.fracDiffENorm`, `PDEResLib.MemWsp` |

### `Toolkit.FunctionSpaces.Sobolev.Fractional.Compactness.Rellich`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`PDEResLib.totallyBounded_setOf_fracDiffENorm_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Compactness/Rellich.lean#L223) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.exists_subseq_tendsto_eLpNorm_of_fracDiffENorm_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Compactness/Rellich.lean#L362) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.totallyBounded_setOf_weakIteratedFDeriv_of_totallyBounded`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Compactness/Rellich.lean#L388) | theorem | existed | `PDEResLib.fracDiffENorm` |

### `Toolkit.FunctionSpaces.Sobolev.Fractional.Cone.Embedding`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`PDEResLib.exists_eLpNorm_restrict_le_fracDiffENorm_of_coneConditionOn`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Cone/Embedding.lean#L195) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.HasConeCondition.exists_eLpNorm_le_fracDiffENorm`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Cone/Embedding.lean#L249) | theorem | existed | `PDEResLib.fracDiffENorm` |

### `Toolkit.FunctionSpaces.Sobolev.Fractional.Cone.LipschitzDomain`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`PDEResLib.totallyBounded_setOf_fracDiffENorm_le_of_hasLipschitzBoundary`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Cone/LipschitzDomain.lean#L68) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.exists_subseq_tendsto_eLpNorm_of_fracDiffENorm_le_of_hasLipschitzBoundary`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Cone/LipschitzDomain.lean#L80) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.totallyBounded_setOf_weakIteratedFDeriv_of_hasLipschitzBoundary`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Cone/LipschitzDomain.lean#L105) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.MemWkp.exists_subseq_tendsto_of_fracDiffENorm_le_of_hasLipschitzBoundary`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Cone/LipschitzDomain.lean#L122) | theorem | existed | `PDEResLib.fracDiffENorm` |

### `Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.Holder`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`PDEResLib.fracDiffENorm_top_le_iff`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Embeddings/Holder.lean#L66) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.ae_norm_sub_le_of_fracDiffENorm_top_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Embeddings/Holder.lean#L87) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.ae_edist_le_of_fracDiffENorm_top_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Embeddings/Holder.lean#L234) | theorem (private) | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.exists_holderWith_ae_eq_of_fracDiffENorm_top_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Embeddings/Holder.lean#L251) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.exists_continuous_ae_eq_of_fracDiffENorm_top_lt_top`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Embeddings/Holder.lean#L262) | theorem | existed | `PDEResLib.fracDiffENorm` |

### `Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.SobolevInequality`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`PDEResLib.tsum_fracDiffENorm_rpow_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Embeddings/SobolevInequality.lean#L239) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.enorm_rpow_mul_div_le_fracDiffENorm_rpow`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Embeddings/SobolevInequality.lean#L260) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.lintegral_rpow_le_of_base`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Embeddings/SobolevInequality.lean#L440) | theorem (private) | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.lintegral_rpow_le_fracDiffENorm`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Embeddings/SobolevInequality.lean#L557) | theorem (private) | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.eLpNorm_le_fracSobolevConst_mul_fracDiffENorm`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Embeddings/SobolevInequality.lean#L590) | theorem | existed | `PDEResLib.fracDiffENorm` |

### `Toolkit.FunctionSpaces.Sobolev.Fractional.Fourier.Basic`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`PDEResLib.fracDiffENorm_two_sq_eq`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Fourier/Basic.lean#L78) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.homogeneousWspENorm_two_eq_of_mem_Ioo`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Fourier/Basic.lean#L113) | theorem | existed | `PDEResLib.homogeneousWspENorm` |

### `Toolkit.FunctionSpaces.Sobolev.Fractional.Homogeneous`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`PDEResLib.MemWsp.memWkp`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean#L44) | theorem | existed | `PDEResLib.MemWsp` |
| [`PDEResLib.MemWsp.memLp`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean#L48) | theorem | existed | `PDEResLib.MemWsp` |
| [`PDEResLib.memWsp_iff_of_fract_eq_zero`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean#L52) | theorem | existed | `PDEResLib.MemWsp` |
| [`PDEResLib.memWsp_natCast`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean#L57) | theorem | existed | `PDEResLib.MemWsp` |
| [`PDEResLib.MemWsp.congr_ae`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean#L64) | theorem | existed | `PDEResLib.MemWsp` |
| [`PDEResLib.memWsp_zero`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean#L71) | theorem | existed | `PDEResLib.MemWsp` |
| [`PDEResLib.MemWsp.const_smul`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean#L77) | theorem | existed | `PDEResLib.MemWsp` |
| [`PDEResLib.MemWsp.add`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean#L86) | theorem | existed | `PDEResLib.MemWsp` |
| [`PDEResLib.homogeneousWspENorm_of_fract_eq_zero`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean#L110) | theorem | existed | `PDEResLib.homogeneousWkpENorm`, `PDEResLib.homogeneousWspENorm` |
| [`PDEResLib.homogeneousWspENorm_natCast`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean#L117) | theorem | existed | `PDEResLib.homogeneousWkpENorm`, `PDEResLib.homogeneousWspENorm` |
| [`PDEResLib.homogeneousWspENorm_of_fract_ne_zero`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean#L130) | theorem | existed | `PDEResLib.fracDiffENorm`, `PDEResLib.homogeneousWspENorm` |
| [`PDEResLib.homogeneousWspENorm_of_not`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean#L139) | theorem | existed | `PDEResLib.homogeneousWspENorm` |
| [`PDEResLib.HasWeakFTaylorSeriesUpTo.homogeneousWspENorm_eq`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean#L146) | theorem | existed | `PDEResLib.fracDiffENorm`, `PDEResLib.homogeneousWspENorm` |
| [`PDEResLib.homogeneousWspENorm_of_mem_Ioo`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean#L157) | theorem | existed | `PDEResLib.fracDiffENorm`, `PDEResLib.homogeneousWspENorm` |
| [`PDEResLib.homogeneousWspENorm_zero`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean#L171) | theorem | existed | `PDEResLib.homogeneousWspENorm` |
| [`PDEResLib.homogeneousWspENorm_const_smul`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean#L179) | theorem | existed | `PDEResLib.homogeneousWspENorm` |
| [`PDEResLib.homogeneousWspENorm_neg`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean#L195) | theorem | existed | `PDEResLib.homogeneousWspENorm` |
| [`PDEResLib.homogeneousWspENorm_add_le_aux`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean#L202) | theorem (private) | existed | `PDEResLib.homogeneousWspENorm` |
| [`PDEResLib.homogeneousWspENorm_add_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean#L219) | theorem | existed | `PDEResLib.homogeneousWspENorm` |
| [`PDEResLib.memWsp_iff_memWkp_and_homogeneousWspENorm_lt_top`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean#L240) | theorem | existed | `PDEResLib.MemWsp`, `PDEResLib.homogeneousWspENorm` |
| [`PDEResLib.MemWsp.homogeneousWspENorm_lt_top`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean#L262) | theorem | existed | `PDEResLib.MemWsp`, `PDEResLib.homogeneousWspENorm` |
| [`PDEResLib.homogeneousWspENorm.congr_simp`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Homogeneous.lean) | theorem | new | `PDEResLib.homogeneousWspENorm` |

### `Toolkit.FunctionSpaces.Sobolev.Fractional.Interpolation.Basic`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`PDEResLib.fracDiffENorm_rpow_le_near_far`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Interpolation/Basic.lean#L104) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_rpow_le_interp`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Interpolation/Basic.lean#L178) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.tendsto_fracDiffENorm_of_tendsto_eLpNorm'`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Interpolation/Basic.lean#L197) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.tendsto_fracDiffENorm_of_tendsto_eLpNorm`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Interpolation/Basic.lean#L246) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_rpow_le_of_ae_enorm_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Interpolation/Basic.lean#L289) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_rpow_le_interp_addHaar`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Interpolation/Basic.lean#L341) | theorem | existed | `PDEResLib.fracDiffENorm` |

### `Toolkit.FunctionSpaces.Sobolev.Fractional.Interpolation.Lyapunov`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`PDEResLib.exists_fracDiffENorm_le_mul_rpow_mul_eLpNorm_rpow`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Interpolation/Lyapunov.lean#L140) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_lt_top_of_fracDiffENorm_ne_top`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Interpolation/Lyapunov.lean#L249) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_rpow_le_of_fracDiffENorm_top`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Interpolation/Lyapunov.lean#L273) | theorem | existed | `PDEResLib.fracDiffENorm` |

### `Toolkit.FunctionSpaces.Sobolev.Fractional.Interpolation.NearPart`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`PDEResLib.exists_fracDiffENorm_rpow_le_of_near_bound`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Interpolation/NearPart.lean#L75) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.exists_fracDiffENorm_rpow_le_of_shift_cover`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Interpolation/NearPart.lean#L542) | theorem | existed | `PDEResLib.fracDiffENorm` |

### `Toolkit.FunctionSpaces.Sobolev.Fractional.Interpolation.TranslationEstimate`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`PDEResLib.lintegral_sub_comp_add_rpow_le_aux`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Interpolation/TranslationEstimate.lean#L113) | theorem (private) | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.lintegral_sub_comp_add_rpow_le_of_subset`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Interpolation/TranslationEstimate.lean#L209) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.lintegral_sub_comp_add_rpow_le_of_closedBall_subset`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Interpolation/TranslationEstimate.lean#L230) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.lintegral_sub_comp_add_rpow_le_of_midpoint_ball_subset`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Interpolation/TranslationEstimate.lean#L263) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.hasBallTranslationEstimate_fracDiffENorm`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Interpolation/TranslationEstimate.lean#L330) | theorem | existed | `PDEResLib.fracDiffENorm` |

### `Toolkit.FunctionSpaces.Sobolev.Fractional.Seminorm`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`PDEResLib.fracDiffENorm_const`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Seminorm.lean#L222) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_zero`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Seminorm.lean#L227) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_neg`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Seminorm.lean#L232) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_const_smul`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Seminorm.lean#L239) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_congr_ae`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Seminorm.lean#L246) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_le_mul_of_norm_sub_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Seminorm.lean#L251) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_congr_norm`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Seminorm.lean#L263) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_rpow_eq_lintegral_prod`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Seminorm.lean#L269) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_of_subsingleton`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Seminorm.lean#L278) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_mono_set`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Seminorm.lean#L289) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_le_univ`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Seminorm.lean#L296) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_add_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Seminorm.lean#L305) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_sub_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Seminorm.lean#L316) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.memLp_fracDiffQuot`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Seminorm.lean#L324) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_sum_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Seminorm.lean#L332) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_le_liminf`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Seminorm.lean#L360) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_le_of_tendsto_ae`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Seminorm.lean#L376) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_rpow_eq_lintegral`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Seminorm.lean#L389) | theorem | existed | `PDEResLib.fracDiffENorm` |
| [`PDEResLib.fracDiffENorm_rpow_eq_lintegral_translation`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Seminorm.lean#L412) | theorem | existed | `PDEResLib.fracDiffENorm` |

### `Toolkit.FunctionSpaces.Sobolev.Fractional.Space`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`PDEResLib.smul_mem_Wsp`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L84) | theorem | existed | `PDEResLib.Wsp` |
| [`PDEResLib.Wsp_natCast`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L90) | theorem | existed | `PDEResLib.Wsp` |
| [`PDEResLib.MemWsp.toLp_mem`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L95) | theorem | existed | `PDEResLib.MemWsp`, `PDEResLib.Wsp` |
| [`PDEResLib.WspSpace.equiv_symm_apply_ofWspSpace`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L129) | theorem | new | `PDEResLib.Wsp`, `PDEResLib.WspSpace.ofWspSpace`, `PDEResLib.WspSpace` … |
| [`PDEResLib.WspSpace.equiv_apply`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L129) | theorem | new | `PDEResLib.WspSpace`, `PDEResLib.Wsp`, `PDEResLib.WspSpace.equiv` … |
| [`PDEResLib.WspSpace.instIsScalarTower`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L154) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instAddCommGroup`, `PDEResLib.WspSpace.instModule` |
| [`PDEResLib.WspSpace.ofWspSpace_toWspSpace`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L162) | theorem | existed | `PDEResLib.Wsp`, `PDEResLib.WspSpace.ofWspSpace`, `PDEResLib.WspSpace.toWspSpace` |
| [`PDEResLib.WspSpace.toWspSpace_ofWspSpace`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L166) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.toWspSpace`, `PDEResLib.WspSpace.ofWspSpace` |
| [`PDEResLib.WspSpace.toLp_injective`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L178) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.toLp` |
| [`PDEResLib.WspSpace.ext`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L184) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.toLp` |
| [`PDEResLib.WspSpace.ext_iff`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L185) | theorem | new | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.toLp` |
| [`PDEResLib.WspSpace.memWsp`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L189) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.MemWsp`, `PDEResLib.WspSpace.toLp` |
| [`PDEResLib.WspSpace.toLp_zero`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L193) | theorem | existed | `PDEResLib.WspSpace.toLp`, `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instAddCommGroup` |
| [`PDEResLib.WspSpace.toLp_add`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L196) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.toLp`, `PDEResLib.WspSpace.instAddCommGroup` |
| [`PDEResLib.WspSpace.toLp_neg`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L200) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.toLp`, `PDEResLib.WspSpace.instAddCommGroup` |
| [`PDEResLib.WspSpace.toLp_sub`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L203) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.toLp`, `PDEResLib.WspSpace.instAddCommGroup` |
| [`PDEResLib.WspSpace.toLp_smul`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L207) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.toLp`, `PDEResLib.WspSpace.instAddCommGroup` … |
| [`PDEResLib.WspSpace.toLpₗ_apply`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L214) | theorem | new | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instAddCommGroup`, `PDEResLib.WspSpace.instModule` … |
| [`PDEResLib.WspSpace.toLp_toWkpSpace`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L228) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.toWkpSpace`, `PDEResLib.WspSpace.toLp` |
| [`PDEResLib.WspSpace.toWkpSpace_injective`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L232) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.toWkpSpace` |
| [`PDEResLib.WspSpace.toLp_ofWkpSpace`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L240) | theorem | existed | `PDEResLib.MemWsp`, `PDEResLib.WspSpace.toLp`, `PDEResLib.WspSpace.ofWkpSpace` |
| [`PDEResLib.WspSpace.toWkpSpace_ofWkpSpace`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L245) | theorem | existed | `PDEResLib.MemWsp`, `PDEResLib.WspSpace.toWkpSpace`, `PDEResLib.WspSpace.ofWkpSpace` |
| [`PDEResLib.WspSpace.ofWkpSpace_toWkpSpace`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L250) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.ofWkpSpace`, `PDEResLib.WspSpace.toWkpSpace` |
| [`PDEResLib.WspSpace.toWkpSpaceₗ_apply`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L257) | theorem | new | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instAddCommGroup`, `PDEResLib.WspSpace.instModule` … |
| [`PDEResLib.WspSpace.toWkpSpace_add`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L263) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.toWkpSpace`, `PDEResLib.WspSpace.instAddCommGroup` |
| [`PDEResLib.WspSpace.toWkpSpace_smul`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L268) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.toWkpSpace`, `PDEResLib.WspSpace.instAddCommGroup` … |
| [`PDEResLib.WspSpace.toWkpSpace_neg`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L273) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.toWkpSpace`, `PDEResLib.WspSpace.instAddCommGroup` |
| [`PDEResLib.WspSpace.toWkpSpace_sub`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L277) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.toWkpSpace`, `PDEResLib.WspSpace.instAddCommGroup` |
| [`PDEResLib.WspSpace.toWkpSpace_zero`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L282) | theorem | existed | `PDEResLib.WspSpace.toWkpSpace`, `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instAddCommGroup` |
| [`PDEResLib.WkpSpace.homogeneousWspENorm_eq_fracDiffENorm_derivLp`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L299) | theorem | existed | `PDEResLib.fracDiffENorm`, `PDEResLib.homogeneousWspENorm` |
| [`PDEResLib.WspSpace.memLp_fracDiffQuot_derivLp`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L324) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.toWkpSpace` |
| [`PDEResLib.WspSpace.fracDiffQuotLp_of_fract_eq_zero`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L341) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.fracDiffQuotLp` |
| [`PDEResLib.WspSpace.coeFn_fracDiffQuotLp`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L346) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.fracDiffQuotLp`, `PDEResLib.WspSpace.toWkpSpace` |
| [`PDEResLib.WspSpace.fracDiffQuotLp_add`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L354) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.fracDiffQuotLp`, `PDEResLib.WspSpace.instAddCommGroup` |
| [`PDEResLib.WspSpace.fracDiffQuotLp_smul`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L368) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.fracDiffQuotLp`, `PDEResLib.WspSpace.instAddCommGroup` … |
| [`PDEResLib.WspSpace.fracDiffQuotLp_zero`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L382) | theorem | existed | `PDEResLib.WspSpace.fracDiffQuotLp`, `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instAddCommGroup` |
| [`PDEResLib.WspSpace.fracDiffQuotLpₗ_apply`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L389) | theorem | new | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instAddCommGroup`, `PDEResLib.WspSpace.instModule` … |
| [`PDEResLib.WspSpace.toProdLp_apply`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L404) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instAddCommGroup`, `PDEResLib.WspSpace.instModule` … |
| [`PDEResLib.WspSpace.toProdLp_fst`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L409) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instAddCommGroup`, `PDEResLib.WspSpace.instModule` … |
| [`PDEResLib.WspSpace.toProdLp_snd`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L414) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instAddCommGroup`, `PDEResLib.WspSpace.instModule` … |
| [`PDEResLib.WspSpace.toProdLp_smul`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L419) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instAddCommGroup`, `PDEResLib.WspSpace.instModule` … |
| [`PDEResLib.WspSpace.toProdLp_injective`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L425) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instAddCommGroup`, `PDEResLib.WspSpace.instModule` … |
| [`PDEResLib.WspSpace.norm_def`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L435) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instNormedAddCommGroup`, `PDEResLib.WspSpace.instAddCommGroup` … |
| [`PDEResLib.WspSpace.coe_toProdLpₗᵢ`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L454) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instNormedAddCommGroup`, `PDEResLib.WspSpace.instModule` … |
| [`PDEResLib.WspSpace.norm_of_fract_eq_zero`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L458) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instNormedAddCommGroup`, `PDEResLib.WspSpace.toWkpSpace` |
| [`PDEResLib.WspSpace.norm_toWkpSpace_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L463) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.toWkpSpace`, `PDEResLib.WspSpace.instNormedAddCommGroup` |
| [`PDEResLib.WspSpace.norm_toLp_le`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L467) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.toLp`, `PDEResLib.WspSpace.instNormedAddCommGroup` |
| [`PDEResLib.WspSpace.toLpCLM_apply`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L495) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instNormedAddCommGroup`, `PDEResLib.WspSpace.instAddCommGroup` … |
| [`PDEResLib.WspSpace.toWkpSpaceCLM_apply`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L507) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instNormedAddCommGroup`, `PDEResLib.WspSpace.instAddCommGroup` … |
| [`PDEResLib.WspSpace.toLp_toWkpSpaceOfLE`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L530) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instNormedAddCommGroup`, `PDEResLib.WspSpace.instAddCommGroup` … |
| [`PDEResLib.WspSpace.equivWkpSpace_apply`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L545) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instNormedAddCommGroup`, `PDEResLib.WspSpace.instModule` … |
| [`PDEResLib.WspSpace.isClosed_range_toProdLp`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L565) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instAddCommGroup`, `PDEResLib.WspSpace.instModule` … |
| [`PDEResLib.WspSpace.instCompleteSpace`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Fractional/Space.lean#L598) | theorem | existed | `PDEResLib.WspSpace`, `PDEResLib.WspSpace.instNormedAddCommGroup` |

### `Toolkit.FunctionSpaces.Sobolev.Library.FractionalSobolev`

| Declaration | Kind | Original | Through |
| --- | --- | --- | --- |
| [`Library.Sobolev.WkpU.enorm_le_wsqENorm`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Library/FractionalSobolev.lean#L93) | theorem | existed | `Library.Sobolev.WkpU.wsqENorm` |
| [`Library.Sobolev.slobENorm_congr_ae`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Library/FractionalSobolev.lean#L158) | theorem | existed | `Library.Sobolev.slobENorm` |
| [`Library.Sobolev.slobENorm_const_mul`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Library/FractionalSobolev.lean#L179) | theorem | existed | `Library.Sobolev.slobENorm` |
| [`Library.Sobolev.WkpU.wsqENorm_smul`](PDEResLib/Toolkit/FunctionSpaces/Sobolev/Library/FractionalSobolev.lean#L215) | theorem | existed | `Library.Sobolev.WkpU.wsqENorm` |

## 5. The compatibility module


### `Toolkit.MeasureTheory.Lp.NormWithoutMeasurability`

| Declaration | Kind |  |
| --- | --- |  |
| [`PDEResLib.eLpNormWithoutMeasurability_eq`](PDEResLib/Toolkit/MeasureTheory/Lp/NormWithoutMeasurability.lean#L28) | theorem |  |
| [`PDEResLib.eLpNormWithoutMeasurability_le`](PDEResLib/Toolkit/MeasureTheory/Lp/NormWithoutMeasurability.lean#L33) | theorem |  |
| [`PDEResLib.eLpNormWithoutMeasurability_eq_lintegral`](PDEResLib/Toolkit/MeasureTheory/Lp/NormWithoutMeasurability.lean#L40) | theorem |  |
| [`PDEResLib.eLpNormWithoutMeasurability_top`](PDEResLib/Toolkit/MeasureTheory/Lp/NormWithoutMeasurability.lean#L44) | theorem |  |
| [`PDEResLib.eLpNormWithoutMeasurability_congr_eNorm_ae`](PDEResLib/Toolkit/MeasureTheory/Lp/NormWithoutMeasurability.lean#L48) | theorem |  |
| [`PDEResLib.eLpNormWithoutMeasurability_mono_eNorm_ae`](PDEResLib/Toolkit/MeasureTheory/Lp/NormWithoutMeasurability.lean#L59) | theorem |  |
| [`PDEResLib.eLpNormWithoutMeasurability_congr_ae`](PDEResLib/Toolkit/MeasureTheory/Lp/NormWithoutMeasurability.lean#L69) | theorem |  |
| [`PDEResLib.eLpNormWithoutMeasurability_zero`](PDEResLib/Toolkit/MeasureTheory/Lp/NormWithoutMeasurability.lean#L73) | theorem |  |
| [`PDEResLib.eLpNormWithoutMeasurability_le_mul`](PDEResLib/Toolkit/MeasureTheory/Lp/NormWithoutMeasurability.lean#L78) | theorem |  |
| [`PDEResLib.eLpNormWithoutMeasurability_le_mul_of_ae_le_mul`](PDEResLib/Toolkit/MeasureTheory/Lp/NormWithoutMeasurability.lean#L94) | theorem |  |
| [`PDEResLib.eLpNormWithoutMeasurability_restrict_eq_of_support_subset`](PDEResLib/Toolkit/MeasureTheory/Lp/NormWithoutMeasurability.lean#L111) | theorem |  |
| [`PDEResLib.eLpNormWithoutMeasurability_mono_measure`](PDEResLib/Toolkit/MeasureTheory/Lp/NormWithoutMeasurability.lean#L126) | theorem |  |
| [`PDEResLib.eLpNormWithoutMeasurability_const_smul`](PDEResLib/Toolkit/MeasureTheory/Lp/NormWithoutMeasurability.lean#L136) | theorem |  |
