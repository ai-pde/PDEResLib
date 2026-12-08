# Linearized split: mapping (proposal v2, 2026-12-02)

Decision (user, option (b), revised): `Equations/Boltzmann/Linearized/` is removed. Material is placed by
mathematical generality, not by current consumer:

- abstract functional analysis → Toolkit;
- results for every collision kernel (or every density on the collision measure) → top of
  `Equations/Boltzmann/` or `CollisionGeometry/` (no new folder);
- results about the bounded (cutoff-type) model kernel → `Cutoff/Linearized/`;
- the Mouhot–Strain (2007) non-cutoff coercivity → `NonCutoff/Linearized/`.

All declarations stay in namespace `KineticTheory.Boltzmann` (Toolkit files keep their own), so no
declaration name changes and no statement changes. Paths are relative to `KineticTheory/Equations/Boltzmann/`.

## Toolkit (restored; moving them out on 2026-12-01 was a misclassification)

| From | To |
|---|---|
| `Linearized/SquareIntegrableKernel` (Hilbert–Schmidt integral operators are compact) | `Toolkit/MeasureTheory/SquareIntegrableKernel` |
| `Linearized/Coercivity` (coercivity up to a compact error) | `Toolkit/FunctionalAnalysis/Compactness/Coercivity` |

## Kernel-general: top of `Equations/Boltzmann/` and `CollisionGeometry/` (every kernel / every density)

("Foundation" below means this layer; it is not a folder.)

| Declarations (current file) | To |
|---|---|
| `deviationAngle` (`SmallDisplacement/SmallDisplacement`) | `CollisionGeometry/Geometry` |
| `lintegral_deviationAngle` (same; sphere integral in the deviation angle, any `F`) | `CollisionGeometry/Geometry` |
| `exchangeParticleLabels`, `collisionPair_exchangeParticleLabels`, `measurePreserving_exchangeParticleLabels_withDensity` (any exchange-symmetric density), `map_fst_collision_withDensity` (any density) (`SmallDisplacement/SmallDisplacement`) | new `CollisionGeometry/CollisionMeasure` (symmetries of the collision measure) |
| `Linearized/CollisionInvariants`, lines 1–273 (a local collision identity for differentiable `ψ` implies `ψ ∈ span{1, v, \|v\|²}`) | `CollisionGeometry/CollisionInvariants` |
| `Linearized/DirichletForm` (whole file) | new `LinearizedDirichletForm` (top of `Equations/Boltzmann/`) |
| `perturbationTest`, `sqrt_stdMaxwellian_mul_post` (`NonCutoff/NonIsotropicNorm/Perturbation`) | `LinearizedDirichletForm` (`Perturbation` then imports it) |
| `lintegral_collision_incoming_sq_withDensity` (any density), `linearizedEnergy_split_of_symmetries` (any measure with the two symmetries), `removeVelocityWeight`, `measurable_removeVelocityWeight`, `ofReal_sq_removeVelocityWeight` (`SmallDisplacement/SmallDisplacementSplit`) | `LinearizedDirichletForm` |

Private helpers move with the declarations that use them; a private helper used on both sides is
duplicated only if it is a one-line abbreviation (e.g. `collisionBaseMeasure`), otherwise made public
in the lower file.

## Cutoff (bounded model kernel)

| From | To |
|---|---|
| `Linearized/{BoundedCollisionGain, BoundedCollisionModel}` (Grad-type compactness of the gain part for the bounded model: relative speed in [1, 2], cosine in [a, b], bounded energy) | `Cutoff/Linearized/` |

After the foundation extraction these import only the foundation and Toolkit. If a remaining
dependency on `SmallDisplacement/` turns out to be model-specific, the step stops and is reported.

## Non-cutoff (Mouhot–Strain coercivity)

| From | To |
|---|---|
| `Linearized/CollisionInvariants`, lines 274–642 (zero small-displacement form implies `g/√M` is a collision invariant) | `NonCutoff/Linearized/NullSpace` |
| `Linearized/{WeightedCoercivity, CompactError, CollisionDifferenceMap}` | `NonCutoff/Linearized/` |
| `Linearized/SmallDisplacement/*` (7 files, minus the declarations moved above) | `NonCutoff/Linearized/SmallDisplacement/` |

## Resulting layout
- `Equations/Boltzmann/` top: `Basic`, `WeakForm`, `Conservation`, `CollisionAdjoint`, `LinearizedDirichletForm`.
- `CollisionGeometry/`: 9 files (+ `CollisionMeasure`, `CollisionInvariants`).
- `Cutoff/`: `Basic`, `StrongForm` + `Linearized/` (2).
- `NonCutoff/Linearized/`: 4 files + `SmallDisplacement/` (7).
- Toolkit: + 2 files (restored).
- Layer order: Toolkit → foundation → `Cutoff/` → `NonCutoff/` lower layers → `NonCutoff/Linearized/`
  (beside the headline trilinear theorems).

## Execution
After the SeparatedBlocks/SeparatedInput refactor finishes, and only if no other AI is editing
`NonIsotropicNorm/` or `Linearized/`: extract and move declarations, split `CollisionInvariants`, move
files, rewrite module paths, update `KineticTheory/All.lean`, READMEs and module docstrings, check the
layer order (and that Toolkit imports no KineticTheory), full `lake build PDEResLib`, and log every
moved declaration and file in `Restructuring/statements/LINEARIZED-SPLIT-2026-12-02.tsv`.

## Execution (2026-12-02)

Executed as mapped; per-file and per-declaration log in `Restructuring/statements/LINEARIZED-SPLIT-2026-12-02.tsv`.
No statement, docstring or declaration name changed (checked by comparing the full text of all 237
declarations of the old files before and after); no proof was edited. Deviations and details:

- **Two further kernel-general declarations moved** to `LinearizedDirichletForm`: `linearizedPairTest`
  and `linearizedEnergy_toReal_eq_of_map_swap` (from `SmallDisplacement/SmallDisplacement`). They are
  used by `linearizedEnergy_split_of_symmetries` and hold for any measure with pre/post symmetry.
- **Made public:** `measurable_perturbationTest` (private in `SmallDisplacementSplit`, needed both by
  `LinearizedDirichletForm` and by `smallDisplacementDirichletForm_split`).
- **Duplicated private abbreviation:** `collisionBaseMeasure` (in `CollisionGeometry/CollisionMeasure`
  and `NonCutoff/Linearized/SmallDisplacement/SmallDisplacement`).
- `CollisionInvariants` was split after line 270 (not 273): lines 271–273 are the local notation `Z`
  and the docstring of `collisionInvariantDefect`, which belong to `NullSpace`.
- **Cutoff check passed:** after the extraction `Cutoff/Linearized/BoundedCollisionModel` imports only
  `BoundedCollisionGain` and `LinearizedDirichletForm` (`#min_imports`); `BoundedCollisionGain`
  imports `CollisionGeometry/SegmentGeometry` and Toolkit. No model-specific dependency remained.
- `deviationAngle` and `lintegral_deviationAngle` sit at the end of the deviation-angle section of
  `CollisionGeometry/Geometry` (the latter in a section opening `Metric PDEResLib`).
- `perturbationTest` and `sqrt_stdMaxwellian_mul_post` sit in a section of `LinearizedDirichletForm`
  that redeclares the local notation `μ` for the standard Maxwellian, so their proofs are unchanged.
- Imports minimized with `#min_imports`: `Perturbation` drops `CollisionGeometry/Involution` and
  `KineticTheory/Maxwellian` (now through `LinearizedDirichletForm`); `SmallDisplacementTail` and
  `NullSpace` no longer need `SmallDisplacementSplit`.
- `Foundation/statements/SG-B.tsv`: file column updated to the new locations. The historical records
  `Restructuring/REGROUP-2026-12-01-MAPPING.md`, `Restructuring/statements/REGROUP-2026-12-01.tsv` and this note's mapping
  tables are left as written.
- Checks: layer script (no foundation or `Cutoff/` file imports `NonCutoff/` except the documented
  `WeakForm` exception; only `NonCutoff/Linearized/` itself and `KineticTheory/All` import it; no
  Toolkit file imports KineticTheory); full `lake build PDEResLib` green (5,263 jobs); `#print axioms`
  of the main theorems shows only `propext`, `Classical.choice`, `Quot.sound`.
