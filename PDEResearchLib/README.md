# PDEResearchLib

This standalone Lean library contains the research modules copied from `pde_ai/PDEResLib`.
Mathlib is its only direct package dependency.

From the project root (the directory containing `lakefile.lean`), run:

```sh
lake exe cache get
lake build
```

The default target builds every active Lean module, including the paper formalizations and tests.
It also builds the 40 compilable modules of the frozen AMSY–Hk Supplementary archive.
The other 59 archived sources are retained for reference. They have unresolved donor imports
or proof errors, or depend on a file with one of those failures.
Import individual modules by their new paths, for example
`import PDEResearchLib.Galerkin.Setting`. Existing declaration namespaces are preserved.

The inventory and migration history below describe the original source tree.

## Contents

| Folder | Source |
|---|---|
| `ConvexIntegration/` | copy of `ConvexIntegration/`, without the unbuilt archive `Earlier-Tests/` |
| `EllipticRegularity/` | copy of `EllipticRegularity/`, including `Tests/` |
| `FluidEquations/` | copy of `FluidEquations/` |
| `Galerkin/` | copy of `Galerkin/`, including `Tests/` |
| `HyperbolicEquations/` | copy of `HyperbolicEquations/` |
| `KineticTheory/` | copy of `KineticTheory/` |
| `Toolkit/` | the general tools, organized by topic (below): a copy of the top-level `Toolkit/` together with the `PDE/` modules that the research folders need |

### `Toolkit/` layout (since 2026-11-20)

The two sources are merged by topic. A module from the top-level `Toolkit/` and one copied from
`PDE/` can sit in the same folder.

| Folder | Contents | Sources |
|---|---|---|
| `Calculus/` | `Domains/`, `DivergenceTheorem/` (periodic case only; the general divergence theorem and area formula are in `FunctionSpaces/Sobolev/Domains/Boundary/`), `Integration/` (polar coordinates, surface measure, parametric integrals), `MultiIndex/`, `Differentiation/`, `Cutoffs/`, `Gluing/` (Borel's lemma, smooth gluing), `SpaceTime/`, `Series/` | `PDE/Background/Calculus*`, `Toolkit/Calculus` |
| `MeasureTheory/` | convolution, mollifiers, Young/Minkowski, dyadic cubes, Lᵖ facts (incl. Lᵖ limits and representatives from `Calculus`), Lᵖ duality | `PDE/Background/MeasureTheory`, `PDE/Inequalities`, `PDE/Background/FunctionalAnalysis` |
| `FunctionalAnalysis/` | `Compactness/`, `Distributions/`, `WeakConvergence/`, `FixedPoint/`, `SpectralTheory/` (incl. the compact symmetric eigenbasis), `Semigroup/`, `GelfandTriple.lean` (Banach `V ⊂` Hilbert `H ⊂ V′`) | `PDE/Background/FunctionalAnalysis`, `Toolkit/{FixedPoint, SpectralTheory, Semigroup}` |
| `HarmonicAnalysis/` | `Fourier/`, `Schwartz/`, `Multipliers/` (with `Mikhlin/`), `CalderonZygmund/`, `LittlewoodPaley/`, `Interpolation/` (Marcinkiewicz, Riesz–Thorin, weak Lᵖ), `Riesz/` (`RieszTransform`, Riesz potentials) | `PDE/Background/HarmonicAnalysis`, `Toolkit/{HarmonicAnalysis, Mikhlin}`, three operator files from `PDE/Background/FunctionalAnalysis` |
| `FunctionSpaces/Sobolev/` | the Sobolev library on a general finite-dimensional space `E` with Banach values: `Basic` (weak derivatives, `MemWkp`/`WkpSpace`/`WkpZero`, duals), `Calculus`, `Domains`, `Traces`, `Extension`, `Embeddings`, `Poincare`, `Compactness`, `Fractional`, `Bessel` (`H^{s,p}`), `Weighted`, `Torus`; design notes in `Design-Note/`. The old layer `Legacy/` was deleted on 2026-11-28 | `PDE/FunctionSpaces/SobolevSpace`, `PDE/Inequalities`, `PDE/Methods/Galerkin/Basis`, `Toolkit/Sobolev`, `Toolkit/Mikhlin/Sobolev` |
| `FunctionSpaces/TimeDependent/` | vector-valued functions of time on the Sobolev core: `W^{k,p}(a,b;X)` notation, continuous representative and `W^{1,p}(a,b;X) →L C([a,b];X)`, Gelfand-triple regularity (`TIME-DEPENDENT` design note) | new |
| `FunctionSpaces/Holder/`, `BMO/`, `Besov/` | Hölder, BMO and Besov spaces | `PDE/FunctionSpaces/HolderSpace`, `Toolkit/BMO`, `Toolkit/Besov` |
| `ODE/` | Carathéodory existence (incl. the global affine solver of the Galerkin system), flows, Grönwall, stability | `PDE/Methods/ODEMethods` |
| `PDE/ClassicalPDE/` | textbook PDE theory as the base for research: `Elliptic/` (with `Laplace/`), `Parabolic/` (with `Heat/`, the parabolic operator, its form properties and weak formulation), `Hyperbolic/` (`Wave/`, `Transport/`, `Kato/` two-norm local existence) | `PDE/Basics`, `PDE/Equations`, `PDE/Regularity/Elliptic`, `PDE/Methods/Galerkin/Parabolic`, `Toolkit/Kato` |
| `PDE/LinearEvolution/` | existence and uniqueness for linear evolution equations by duality (Lions' transposition method): the time layer `DualityExistence` (backward energy estimate, representation in `L²(a, b; H)`); planned abstract framework, see `KineticTheory/Design-Note/Foundation/LINEAR-EVOLUTION-FRAMEWORK.md` | — |
| `PDE/Stability/` | nonlinear stability of evolution equations: Lyapunov–Perron finite-codimension stability (`C0Semigroup.exists_decaying_mildSolution`); the F3 nonlinear enlargement goes here | `Toolkit/NonlinearStability` (split 2026-12-05; Ważewski selection and the continuous no-retraction theorem moved to `FunctionalAnalysis/FixedPoint/Brouwer/`) |
| `Calculus/Convex/` | convex analysis: convex envelopes and slope sets (geometric half of ABP), a.e. differentiability of convex functions, subgradients | `Toolkit/Geometry/ConvexEnvelope`, `Toolkit/OptimalTransport/ConvexAE` (moved 2026-12-05) |
| `OptimalTransport/` | as in the top-level `Toolkit/` | `Toolkit/*` |

From `PDE/`, only the modules in the import closure were copied. Since the ODE solver was split
out of `ParabolicExistenceCaratheodory`, that file and `GalerkinODE` (Evans' concrete Galerkin
route, superseded here by `Galerkin/Abstract` + `Galerkin/Tests/Problem101`) are no longer in
the closure and stay only in `PDE/`.

The layout was reached in steps:
1. the reclassification of the former `Toolkit/Foundations/` described below;
2. the flattening, in which `Foundations/<X>` became `Toolkit/<X>`, except that the equations went
   into `PDE/ClassicalPDE/`, the function spaces into `FunctionSpaces/`, `FixedPoint` under
   `FunctionalAnalysis/` and `Mikhlin` under `HarmonicAnalysis/`;
3. a regrouping in PDEResLib only:
   * `ClassicalPDE` by type: Laplace under Elliptic, Heat under Parabolic, a new `Hyperbolic/`
     holding Wave, Transport and Kato;
   * `PDE/ClassicalPDE/Galerkin` dissolved: `Basis/` went to `FunctionSpaces/Sobolev/SpectralBasis/`
     and the parabolic setting files to `PDE/ClassicalPDE/Parabolic/`;
   * `FunctionalAnalysis` split into subfolders;
   * `Semigroup` and `SpectralTheory` moved under `FunctionalAnalysis/`;
   * `HarmonicAnalysis` and `Calculus` split into topic subfolders (no loose files left), with
     `Mikhlin/` under `HarmonicAnalysis/Multipliers/` and four Lᵖ files of `Calculus` moved to
     `MeasureTheory/` (rules in `tools/post_rules.json`, applied after `tools/rules.json`).

Changes to content (made in the originals and mirrored here):
* the Riesz transform's symbol and L² operator have one home, `HarmonicAnalysis/RieszTransform`.
  `BMO/Riesz` and `Mikhlin/Riesz` import it, and old names stay valid as aliases;
* the Galerkin ODE solver moved to `ODE/Existence/AffineCaratheodoryGlobal`;
* `exists_eigenbasis` is now a corollary of `CompactSymmetricEigenbasis`.

`tools/make_reslib.py` reproduces the layout from `tools/moves.json`, `tools/rules.json` and
`tools/post_rules.json`; see `tools/README.md`.

### Reclassification (2026-11-20)

284 Foundations modules were moved to topic folders; only paths and import lines changed.
This section is a record of that step. Its paths are relative to the former `Foundations/` and
predate the flattening above.

* **Semigroups → `Toolkit/Semigroup/`** (5 modules, added to `Toolkit/Semigroup/All.lean`):
  `Contraction/ContractionSemigroup`, `Contraction/SemigroupGenerator`, `Generation/StoneTheorem`,
  `ClosedOperatorIntegral`, `CauchyProblem/DuhamelMildSolutionTimeDependent`.
* **`FunctionSpaces/Sobolev/` is split into topic subfolders:** `Basic`, `WeakDerivatives`,
  `DifferenceQuotients`, `Calculus`, `Approximation`, `Domains`, `Extension`, `Traces`, `Poincare`,
  `Embeddings`, `Compactness`, `Fractional`, `FourierHs`, `TimeDependent`, `Generalized`.
* **Moved into `Sobolev/`:**
  * from `Inequalities`: Gagliardo–Nirenberg–Sobolev, Morrey, Hardy, the Sobolev/Hölder pairing and
    gradient interpolation (→ `Embeddings`); Rellich on balls, Lions' vanishing lemma
    (→ `Compactness`); two Poincaré inequalities (→ `Poincare`);
  * the Bochner-space modules and abstract Lions–Magenes from `FunctionalAnalysis`, and the Hilbert
    time traces from `Galerkin/Parabolic` (→ `TimeDependent`);
  * `Galerkin/Basis/RellichKondrachov` (→ `Compactness`);
  * the separate weak-derivative framework `Galerkin/Generalized` (namespace
    `PDE.GalerkinGeneralized`) (→ `Generalized`).
* **The rest of `Inequalities`:** `LpInterpolation` → `MeasureTheory/`; `DeGiorgiIterationLemma` →
  `Equations/Elliptic/Regularity/DivergenceForm/`. The folders `Inequalities/`, `Semigroup/` and
  `Galerkin/Generalized/` no longer exist.

`make_reslib.py` applies the module map `moves.json` after its folder mapping, so a rerun
reproduces this layout.

### One area formula instead of three (2026-11-20, made in `PDE/` and mirrored here)

The area formula for C¹ graphs was proved three times. It now lives once, in
`Calculus/GraphHausdorffMeasure/RnGraphHausdorffMeasure{Basic,}` (namespace `GeneralizedGraphFull`).

* **`DivergenceTheorem/GeneralizedDivergence`** (4,862 → 2,969 lines, now split into `…Charts`,
  `…Local` and the main file):
  * the pasted copy of the area formula is deleted, and the module imports the shared one instead;
  * an `export` keeps every old name `GeneralizedDivergenceStandalone.*` resolving.
* **`GraphHausdorffMeasure/R3GraphMeasure`** (3,542 → 1,764 lines, now split into `…Basic`,
  `R3HausdorffNormalization` and the main file):
  * its ℝ² area formula is now the `m = 2` case of the shared one;
  * internal steps of the old proof that nothing used were deleted;
  * the isodiametric inequality, the normalization `μH[2] = (4/π)·vol` and the sphere area are kept.
  * (2026-11-26) the three `R3*` files were later deleted with the rest of the fixed-`ℝ³` layer; see
    below.

All remaining statements are unchanged.

### Fixed-`ℝ³` layer removed (2026-11-26)

The old Laplace development on the fixed space `E = EuclideanSpace ℝ (Fin 3)` (root-namespace `E`,
`laplacian`, `IsHarmonic`, `div_field`, `surfaceArea`, `PDEDomain.HasC1Boundary`) is deleted. Its
results are covered by `PDE/ClassicalPDE/Elliptic/Laplace/` (general finite-dimensional space, Mathlib's
`Δ`) and by the general-space divergence theorem on `EN m`; the
classical `C²` Dirichlet principle is superseded by the `H¹` version in
`PDE/ClassicalPDE/Elliptic/BoundaryValueProblems/Dirichlet/DirichletPrinciple`.

* Deleted from `PDE/ClassicalPDE/Elliptic/Laplace/`: `CalculusBasic`, `GreensIdentities`,
  `SphericalMeans`, `LaplaceMeanValue`, `LaplaceMaximumPrinciple`, `LaplaceDirichletPrinciple`,
  `FundamentalSolution`, `PoissonEquation`.
* Deleted from `Calculus/`: `Domains/{DomainGeometry, C1BoundaryGeometry, PDEDomains, UnitBallEN2}`,
  `Integration/SphereSurfaceMeasure`, `DivergenceTheorem/EuclideanDivergence`,
  `Differentiation/EuclideanDifferentialOperators`,
  `GraphHausdorffMeasure/{R3GraphMeasureBasic, R3HausdorffNormalization, R3GraphMeasure}`.
* Deleted from `FunctionSpaces/Sobolev/Domains/Legacy/`: the `ℝ³` bridge `PDEDomain`.
* The `ℝ³` parts of `LaplacianBridge`, `FundamentalSolutionND`, `LiouvilleHarmonic` and
  `Integration/PolarIntegration` are removed; their `N`-dimensional content is unchanged.

### Old Sobolev layer deleted; one Laplacian, one divergence theorem (2026-11-28)

* `FunctionSpaces/Sobolev/Legacy/` (332 files, ~105k lines, including the old time-dependent
  theory) is deleted, together with the bridge folder `Sobolev/Domains/Legacy/`,
  `PDE/ClassicalPDE/Parabolic/WeakFormulation` and `MeasureTheory/MollifiersAndConvolution`. Every
  consumer now uses the new Sobolev library; statement changes are logged per batch in
  `FunctionSpaces/Sobolev/Design-Note/MIGRATION-*-2026-11-2{7,8}.tsv`.
* `PDE/ClassicalPDE/Elliptic/Laplace/` is consolidated on a general finite-dimensional space with
  Mathlib's `Δ`: `Operator/`, `MeanValue/`, `Harmonic/`, `Weyl.lean`, `MaximumPrinciple/`,
  `Potentials/`, `Green/`, `HalfSpace/`, `Identities/` (logs `MIGRATION-LAPLACE-B*-*.tsv`).
* One Laplacian (Mathlib's `Δ`; `Heat.laplacian` and the `EN m`-model `laplacian`/`div` are
  deleted) and one divergence theorem (`FunctionSpaces/Sobolev/Domains/Boundary/Divergence.lean`,
  divergence written as the trace of the derivative). The old boundary predicates
  (`HasC1Boundary`, `CylinderChart`, …) and `Calculus/DivergenceTheorem/` are deleted except
  `PeriodicDivergenceTheorem`; `Laplace/LaplacianBridge` is deleted (logs `UNIFY-U{1,2}-*.tsv`).
  The area formula now lives in `FunctionSpaces/Sobolev/Domains/Boundary/AreaFormula.lean`; the
  older copy `Calculus/GraphHausdorffMeasure/` (2,366 lines, no remaining users) is deleted.
* New time-dependent layer: `FunctionSpaces/TimeDependent/` and
  `FunctionalAnalysis/GelfandTriple.lean` (design note `TIME-DEPENDENT-2026-11-28.md`): `W^{k,p}(a,b;X)`
  on the core, Gelfand triples with Banach `V`, Lions–Magenes with the energy identity, the energy
  calculus, Aubin–Lions–Simon in Simon's general Banach form, and the integral Grönwall inequality
  (`ODE/GronwallIntegral.lean`). `Galerkin/Abstract` now uses it; its private copies are deleted.
* Declaration names follow Mathlib's convention: a theorem keeps a person's name only where
  Mathlib does the same (e.g. `young_*`, after `Real.young_inequality`); otherwise it is named
  after its statement, with the classical name in the docstring (`liouville_bounded` →
  `apply_eq_apply_of_bounded`). Named objects (`poissonKernel`, `GelfandTriple`, …) and
  paper namespaces keep their names. 125 theorems renamed library-wide, `IsCaratheodory` added
  (after Mathlib's `IsPicardLindelof`), `EvansMollifier` → `StandardMollifier`, `Ehrling` →
  `IsCompactOperator`; the unused outer-normal parameter `ν` is dropped from the Neumann and
  Robin theorems. Logs `RENAME-*-2026-11-28.tsv`, inventories `PERSON-NAMES-*-2026-11-28.tsv`.

## Foundational Sobolev theory from the split of `SobolevClassical.lean`

`SobolevClassical.lean` (Evans Ch. 5, 8,912 lines) was split into 20 `PDE/` modules plus an index,
`PDE.FunctionSpaces.SobolevSpace.EvansChapter5Index`. Nineteen of these modules are copied here,
together with their dependencies (73 new files in all):

* **Approximation:** Meyers–Serrin for all `k`; approximation up to the boundary for all `k`.
* **Traces:** the Lᵖ trace theorem; `trace_zero_iff` for all `p` on C¹ domains.
* **Embeddings:** Morrey on C¹ domains; general (subcritical and supercritical) Sobolev embeddings;
  Cʲ representatives of functions with continuous weak derivatives; Rellich for `q < p*`.
* **Other Sobolev tools:** Lᵖ difference quotients; W^{1,∞} = Lipschitz; differentiability a.e.;
  Hardy on the whole space; Hölder completeness; elementary weak-derivative facts.
* **Extension:** the Hᵏ extension operator on smooth domains.
* **Time regularity:** abstract Lions–Magenes; the Bochner W^{1,p} sup estimate; Evans §5.9.2
  Thm 4 (`mapping_into_better_spaces`).

Not copied:

* the index of Evans-numbered restatements;
* the Fourier characterization of Hᵏ, which duplicates `Toolkit/Sobolev/Classical/Bridge`.

## How it was made

* **Copies, not moves.** The originals stay in place and keep building.
* **Only imports change.** Each file is identical to its original except for its `import` lines.
  Namespaces and declaration names are unchanged.
* **Script.** The copy was made with `tools/make_reslib.py`, which maps files and rewrites imports.
* **Verification, 2026-11-19:**
  * `lake build PDEResLib` succeeded (10,076 jobs, ≈39 min from scratch);
  * every copy matches its original except for the 3,507 rewritten import lines;
  * no import is dangling;
  * the Landau implosion headline theorems (`landau_implosion` and the three related theorems)
    depend only on `propext`, `Classical.choice` and `Quot.sound`.
* **After adding the Sobolev modules (2026-11-19):**
  * incremental rebuild succeeded (10,149 jobs);
  * ten headline Sobolev theorems in the copies use only the standard axioms: trace, trace
    zero, the general embeddings, Hᵏ extension, better spaces, differentiability a.e.,
    Rellich, difference quotients, and approximation up to the boundary.

## Caveat

The originals and these copies are separate files. A change made in one place is not reflected
in the other.
