# Boltzmann regroup: file mapping (executed 2026-12-01)

Design 1 (user decision): He's dyadic method is shared theory (used by He Thm 1.1, AMUXY T2 and T3);
`Papers/` holds only files used by one paper. Toolkit keeps only general results; one-proof
calculations move next to their consumers. Paths below are relative to `KineticTheory/Equations/Boltzmann/`
unless they start with `Toolkit/`. Namespaces and declaration names do not change.

**Layer order (imports only go downward):** Toolkit → foundation (`Basic`, `WeakForm`, …,
`CollisionGeometry/`, `Cutoff/`) → `NonCutoff/{AngularKernel, WeakForm, BobylevFormula, KineticBlocks,
CancellationLemma}` → `NonCutoff/NonIsotropicNorm/` → `NonCutoff/TrilinearEstimates/DyadicMethod/` →
`Papers/*` → `NonCutoff/TrilinearEstimates/` (headline theorems). `Linearized/` sits beside the
trilinear layer. The move script checks this order and stops on any violation.

## Foundation

| From | To |
|---|---|
| `Basic`, `WeakForm`, `Conservation`, `CollisionAdjoint`, `Cutoff/*` | unchanged |
| `Geometry`, `SegmentGeometry`, `FirstOrderTerms`, `Involution`, `CarlemanRepresentation` | `CollisionGeometry/` |
| `Toolkit/Calculus/Integration/SmulAddNormSmul` | `CollisionGeometry/` |
| `Toolkit/MeasureTheory/SphereSlicing` | `CollisionGeometry/` |

## NonCutoff, shared lower layer

| From | To |
|---|---|
| `NonCutoff/Basic` | unchanged |
| `NonCutoff/{KernelClasses, AngularMoments, SegmentMoments, SegmentIntegralBounds, ScaledMomentumTransfer, TruncatedFirstMoment}` | `NonCutoff/AngularKernel/` |
| `NonCutoff/{SignedForm, SchwartzTruncation, SeparatedWeakForm}` | `NonCutoff/WeakForm/` |
| `Bobylev/{Basic, Maxwellian, KineticFactor, FrequencyLocalization}` | `NonCutoff/BobylevFormula/` |
| `NonCutoff/{DyadicKineticFactor, AnnularLowKineticFactor, RegularKineticWindow}`, `Bobylev/UnlocalizedKineticBlocks` | `NonCutoff/KineticBlocks/` |
| `Toolkit/HarmonicAnalysis/Fourier/{LocalizedPowers, ScaledPowerCommutator, ScaledPowerLocalization, AnnularMultipliers, RadialMultiplierProfile}` | `NonCutoff/KineticBlocks/` |
| `NonCutoff/{Cancellation, CancellationKernelBound, CancellationMultiplier, CancellationPairing}` | `NonCutoff/CancellationLemma/` |

## Non-isotropic norm (shared, from T3)

| From | To |
|---|---|
| `TrilinearEstimates/Perturbation` | `NonCutoff/NonIsotropicNorm/` |
| `TrilinearEstimates/{AngularTailEnergy, CollisionDifferenceEnergy, KineticRegularization, KineticWeightTransfer, EnergyVelocityCutoff, EnergyDensity, SchwartzCutoffPairing}` | `NonCutoff/NonIsotropicNorm/CollisionEnergy/` |
| `TrilinearEstimates/{CarlemanDensity, CarlemanPlaneEnergy, LocalizedCarlemanEnergy, DiscardedPlaneEnergy, CompactSupportEnergy}` (+ the 3 axial files already there) | `NonCutoff/NonIsotropicNorm/Carleman/` |
| `TrilinearEstimates/{NonIsotropicEnergyBounds, NonIsotropicEnergyLower, NonIsotropicSobolev, RegularizedNonIsotropicEnergy}` | `NonCutoff/NonIsotropicNorm/TripleNorm/` |
| `TrilinearEstimates/{MaxwellianBackground, MaxwellianEnergyComparison, MaxwellianWidth, MaxwellianPhase}`, `Toolkit/MeasureTheory/Convolution/PowerGaussian` | `NonCutoff/NonIsotropicNorm/Maxwellian/` |

## He's dyadic method (shared, used by He, T2, T3)

| From | To |
|---|---|
| `NonCutoff/{VelocityLocalization, SchwartzVelocityDecomposition}`, `Bobylev/{FrequencyDecomposition, SchwartzFrequencyDecomposition}`, `Papers/He2018/{FrequencyRegrouping, GroupedWeakForm, VelocityAssembly}` | `TrilinearEstimates/DyadicMethod/Decompositions/` |
| `NonCutoff/{SeparatedCutoffAssembly, InputDifferenceBounds, SingularInputDifference, TaylorRemainderBound, RelativeVelocityPairing, BoundedCutoffInputBound, SingularCutoffInputBound}` | `TrilinearEstimates/DyadicMethod/SeparatedInput/` (Lemma 2.1, D₁) |
| `Bobylev/{SeparatedCancellationBound, SeparatedRegularCancellationBound, SeparatedBoundedWeight, SeparatedLowBlocks, SeparatedLowBound, SeparatedMaxwellBlocks, SeparatedPositiveLowBlocks, SeparatedHighBlocks}` | `TrilinearEstimates/DyadicMethod/SeparatedBlocks/` (Lemma 2.1, D₂ and blocks) |
| `NonCutoff/{FirstOrderCutoffBound, FirstOrderVelocityPairing, SmallOutputBoundedRemainder, SmallOutputCutoffAssembly, SmallOutputRemainder}`, `Bobylev/{SmallOutputBoundedBlocks, SmallOutputBoundedWeight, SmallOutputFirstOrderBound, SmallOutputLowBound}` | `TrilinearEstimates/DyadicMethod/SmallOutput/` (Lemma 2.2) |
| `Bobylev/ComparableBlocks`, `Papers/He2018/{ComparableFrequencySum, FrequencyRates, GroupedNormBound, HighFrequencySum, HighKineticAssembly, LowKineticAssembly, MaxwellKineticAssembly, SeparatedFrequencySum, VelocityRates}` | `TrilinearEstimates/DyadicMethod/Assembly/` (Lemma 2.3, (2.14)–(2.15)) |
| `Toolkit/FunctionSpaces/Besov/LittlewoodPaley/{RadialCutoff, WeightSums, WindowSums, IntegralPartition}`, `Toolkit/FunctionSpaces/Sobolev/Bessel/Weighted/{DyadicL1, DyadicWindows}`, `Toolkit/Calculus/Differentiation/RadialContraction`, `Toolkit/Calculus/Integration/SchwartzRelativePower`, `Toolkit/Calculus/Series/ShiftedSquareSums` | `TrilinearEstimates/DyadicMethod/Calculations/` |

## Papers (used by one paper only)

| From | To |
|---|---|
| `Papers/He2018/WeightedCollision` | unchanged (He's final weighted assembly) |
| `TrilinearEstimates/{GaussianDecomposition, QuarticGaussianEstimate, QuarticGaussianPairing, GaussianInputEnergy, GaussianRedistribution, RegularizedInputEstimate, LocalizedKineticEstimate, RegularKineticEstimate, PerturbativeTrilinear}` | `Papers/AMUXY-JFA-2012/Trilinear/` |

## Headline theorems

| From | To |
|---|---|
| `TrilinearEstimates/{SharpUpperBound, Extension, SoftPotentials, PerturbativeExtension}` | unchanged (He Thm 1.1, T2, T3) |

## Linearized (spectral gap)

| From | To |
|---|---|
| `Linearized/SmallDisplacement*` (7 files) | `Linearized/SmallDisplacement/` |
| other `Linearized/*` (7 files) | unchanged |
| `Toolkit/FunctionalAnalysis/Compactness/Coercivity`, `Toolkit/MeasureTheory/SquareIntegrableKernel` | `Linearized/` |

## Stays in Toolkit
`Toolkit/MeasureTheory/MixedKernelL2Bound` (consumer is the Toolkit Cordes estimate) and all general
results listed in the review (weighted spaces, STFT, commutator, Bernstein, duality framework, G4, …).

## Folder sizes after the move (flat `.lean` files)
Boltzmann top 4 · CollisionGeometry 7 · Cutoff 2 · NonCutoff top 1 · AngularKernel 6 · WeakForm 3 ·
BobylevFormula 4 · KineticBlocks 9 · CancellationLemma 4 · NonIsotropicNorm 1 (+ CollisionEnergy 7,
Carleman 8, TripleNorm 4, Maxwellian 5) · TrilinearEstimates 4 (+ DyadicMethod: Decompositions 7,
SeparatedInput 7, SeparatedBlocks 8, SmallOutput 9, Assembly 10, Calculations 9) · Papers/He2018 1 ·
Papers/AMUXY2012 9 · Linearized 9 (+ SmallDisplacement 7). Every folder ≤ 10.

## Notes
- `Bobylev/` is emptied and removed. `Papers/He2018/` keeps one file; it may be merged into
  `TrilinearEstimates/` later if you prefer.
- `SeparatedPositiveLowBlocks` and `SmallOutputFirstOrderBound` currently have no importers (unfinished
  leaves or dead code; ask the other AI).
- Execution: move files, rewrite module paths in all `.lean`/`.md`/`.tsv` files, register in
  `KineticTheory/All.lean`, check the layer order, full `lake build PDEResLib`, log in
  `Restructuring/statements/REGROUP-2026-12-01.tsv`. Only when no other AI is editing.

## Execution (2026-12-01)
119 files moved; log in `Restructuring/statements/REGROUP-2026-12-01.tsv`. No statement, definition, namespace or
declaration name changed. Deviations from the tables above, forced by the import graph:

- Kept in `Toolkit/`: `HarmonicAnalysis/Fourier/RadialMultiplierProfile` (imported by
  `Sobolev/Bessel/Weighted/Real`), `Besov/LittlewoodPaley/WindowSums` (imported by
  `Besov/Space/SchwartzFrequencyNorm`), `Calculus/Series/ShiftedSquareSums` (imported by
  `WindowSums`), `Calculus/Differentiation/RadialContraction` (used by `KineticBlocks/` and
  `CancellationLemma/`).
- `SchwartzRelativePower` → `NonCutoff/KineticBlocks/` (used by `NonIsotropicNorm/` and the dyadic
  method).
- `GaussianDecomposition` → `NonCutoff/NonIsotropicNorm/TripleNorm/` (used by the shared
  `NonIsotropicEnergyBounds`).
- `UnlocalizedKineticBlocks` → `TrilinearEstimates/DyadicMethod/Assembly/` (imports `SmallOutput/`;
  only consumer `ComparableBlocks`).
- Layer exception: the foundation `Equations/Boltzmann/WeakForm` imports `NonCutoff/CancellationLemma/
  Cancellation` (angular truncation). Documented in `NonCutoff/README.md`.

`KineticTheory/All.lean` now imports all Boltzmann modules (previously 82 of them), in layer order.
