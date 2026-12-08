# PDEResLib cleanup plan (library-wide)

Written 2026-12-04 from the reviews of that night: the comparison with Tau Ceti
(`Programme/LIBRARY-ASSESSMENT-2026-12-04.pdf`), a quality scan of every library folder, an audit of
the Toolkit files created during the AMSY work, and a study of the file organization. Goal: make
PDEResLib usable by analysts who did not write it, before it becomes the public library Meso. No new
mathematics is needed for most items.

Scope: all of `PDEResLib/`. The structural refactor of the AMSY paper folder has its own roadmap
(`Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/REFACTOR-ROADMAP.md`); this plan only points to it.

## 0. Rules for every item

- Never use git (the user commits). Stay inside `/Users/weiran/pde_ai`.
- Build every touched module and its importers after each item; full `lake build PDEResLib` at the
  end of each part. `#print axioms` of the main theorems listed in §6 must stay standard.
- Statement changes (including renames of public declarations used outside their folder) need the
  user's approval. Moves and renames of files: rewrite every import and every reference in notes;
  log old → new in a mapping file `Restructuring/<NAME>-<date>-MAPPING.md`.
- No aliases or duplicate declarations left behind; no `sorry`, `axiom`, `native_decide`,
  `import Mathlib`; lines ≤ 100 characters; files ≤ 1500 lines; heartbeats ≤ 1M.
- Items marked **(decision)** need the user's choice before work starts.

## 1. File organization and findability

Measured 2026-12-04: 1,836 Lean files in 264 folders, maximum depth 6; READMEs in 26 of 264 folders;
4 folders with more than 25 files (largest: AMSY-Hk `Existence/`, 187). Tau Ceti's PDE part (1,016
files, 133 folders) has no guide files at all but uniform, Mathlib-mirrored naming. Our top level
(Toolkit + one folder per PDE family + papers by author and year) is easier for analysts; the items
below remove the inconsistencies underneath.

1. **One naming rule for test and paper folders (decision).** Currently `Tests/` (18 folders),
   `Papers/` (15) and `Test-Papers/` (6) coexist, plus `Galerkin/Tests/Problem101`–`Problem107`.
   Earlier user decisions to respect or revise: EllipticRegularity renamed `Papers/` → `Tests/`
   (2026-11-11); Boltzmann papers live in `Equations/Boltzmann/Papers/<label>/`; ConvexIntegration uses
   `Test-Papers/`; the Galerkin problems are numbered after `pde_latex/problems`. Proposed rule:
   `Papers/<AuthorsYear>/` for research papers, `Tests/<DescriptiveName>/` for textbook problems
   and smoke tests (e.g. `Problem105` → `EulerLocalExistenceTorus`, keeping the problem number in
   the README). Apply with a scripted rename and import rewrite per topic folder.
2. **A README with a theorem map in every top-level and topic folder.** Each lists the main results
   by their textbook or paper names with the Lean names and status (proved / with named hypotheses),
   in the style of `KineticTheory/Implosion/README.md`. Priority: `Toolkit/` and its subfolders
   (FunctionSpaces, FunctionalAnalysis, HarmonicAnalysis, PDE, ODE, MeasureTheory), then every
   topic folder, then every paper folder. Also a top-level `PDEResLib/README.md` index: one line per
   topic folder and one line per formalized paper (with its main theorem and status).
3. **One entry point per multi-folder paper.** The Landau implosion (BCGJVY) is spread over
   `KineticTheory/Implosion/` (named like a generic framework, structured around this paper),
   `KineticTheory/Equations/Landau/Implosion/` and `FluidEquations/Euler/Compressible/Implosion/`. At least add
   an index README in `KineticTheory/Equations/Landau/Implosion/` pointing to the other two; better, with the
   BCGJVY refactor (§4), rename `KineticTheory/Implosion/` to reflect that it is this paper's
   kinetic framework, or genuinely generalize it.
4. **Split oversized flat folders.** AMSY-Hk `Existence/` (187 files, grouped only by name
   prefixes): the target layout of REFACTOR-ROADMAP §9.1. Also `KineticTheory/Implosion/Bootstrap`
   (37) and `KineticTheory/Equations/Landau/Implosion/Bridge` (33): group by paper section. Guideline:
   5–12 files per folder, cohesion over counts.
   Full scan of 2026-12-04 (folders with more than 15 direct `.lean` files, outside AMSY-Hk):

   | Folder | Files | Lines | Action |
   |---|---|---|---|
   | `KineticTheory/Implosion/Bootstrap` | 37 | 13.7k | **done 2026-12-04**: `Setup/` 9, `Prop95/` 4 (+ `EtaLow/` 4, `EtaBar/` 7), `Prop96/` 7, `Theorem92/` 6 |
   | `KineticTheory/Equations/Landau/Implosion/Bridge` | 33 | 9.5k | **done 2026-12-04**: `A2/` 6 (+ `Semigroup/` 7, `Representation/` 4), `MomentIdentity/` 11, 5 at top |
   | `KineticTheory/Equations/Landau/Implosion/Construction` | 22 | 8.9k | **done 2026-12-04**: `Augmented/` 8, `RegularFamily/` 7, 7 at top |
   | `Toolkit/MeasureTheory` | 25 | 5.6k | group by topic (Lᵖ products, integrals, kernels, …) |
   | `Toolkit/ODE` | 20 | 6.5k | group by topic (existence, Grönwall, comparison, …) |
   | `Toolkit/HarmonicAnalysis/Fourier` | 17 | 3.4k | review; group if not cohesive |
   | `KineticTheory/Equations/Boltzmann/NonCutoff/Linearized/TripleNormCoercivity` | 17 | 2.4k | review |
   | `Toolkit/HarmonicAnalysis/Multipliers` | 16 | 4.8k | review |
   | `Toolkit/FunctionSpaces/Sobolev/Compactness` | 16 | 4.5k | review |
   | `KineticTheory/Landau` (top level) | 16 | 5.3k | review |
   | `KineticTheory/Implosion/MicroLinear` | 16 | 10.7k | large files (about 670 lines each); review size, not count |
   | `Toolkit/PDE/ClassicalPDE/Elliptic` | 18 | 4.8k | review (has 4 subfolders) |
   | `FluidEquations/Euler/Compressible/Implosion/LinearStability` | 18 | 8.1k | review (has 5 subfolders) |
   | `EllipticRegularity/Tests/CaffarelliVasseur2010/AppendixB` | 19 | 5.8k | paper appendix; flat is acceptable |

   **Timing.** Folders imported by work in progress (the JFA formalization, the AMSY refactor) are
   moved only when that work is between checkpoints: Toolkit moves rewrite imports in their files.
   The implosion folders are not imported by them and go first.
5. **Resolve topics living in two places.**
   - Euler local existence: `Galerkin/Tests/Problem105` and `FluidEquations/Euler/…/LocalExistence`
     (decision: which is canonical; the other becomes a test that imports it).
   - Kinetic phase-space calculus: `KineticTheory/Calculus/` and `KineticTheory/Implosion/Calculus/`
     (the latter holds the implosion instances; check for duplicated general lemmas).
   - Parabolic existence: `Galerkin/Abstract/Parabolic` and `Toolkit/PDE/LinearEvolution` (see §3.3).
6. **Design notes out of the library tree** before publication: move `KineticTheory/Design-Note/`
   (and any other `Design-Note/` folder) to a top-level `pde_ai/Notes/PDEResLib/` or similar, keep
   only user-facing READMEs inside `PDEResLib/` (decision: target location).
7. **Archive folders.** Remove or move out unbuilt archives (e.g. `ConvexIntegration/Earlier-Tests`,
   already deleted in the working copy) so that every folder under `PDEResLib/` builds.

## 2. Code quality

Scan of 2026-12-04 (library folders only; paper and test folders excluded). Docstring coverage is
the share of declarations with a docstring.

| Folder | Lines | Docstrings | Other |
|---|---|---|---|
| `KineticTheory/Calculus` | 2.5k | 43% | |
| `ConvexIntegration` | 29.4k | 47% | not yet optimized (user, 2026-12-04): handled in its own optimization pass, not in this cleanup |
| `HyperbolicEquations` | 12.3k | 47% | |
| `Toolkit/FunctionalAnalysis/SpectralTheory` | 4.3k | 54% | |
| `FluidEquations` | 24.6k | 55% | 4 raised heartbeats |
| `Toolkit/FunctionalAnalysis/Semigroup` | 7.3k | 60% | |
| `KineticTheory/Landau` | 43.2k | 61% | 4 raised heartbeats |
| `Toolkit/FunctionSpaces/Besov` | 6.2k | 61% | |
| `Toolkit/HarmonicAnalysis/Multipliers` | 5.8k | 62% | 26 long lines |
| `Toolkit/PDE/ClassicalPDE` | 28.1k | 73% | 18 long lines, 15 unimported files; cryptic names in older files |

1. **Docstring pass**, in the order of the table (ConvexIntegration excepted, see the table); target ≥ 90% (as `Sobolev`, `NonCutoff`,
   `LinearEvolution` already reach).
2. **Long lines**: mostly mechanical; `EllipticRegularity` (108), `ConvexIntegration` (116),
   `Toolkit/Calculus` (34), `MeasureTheory` (33), `BMO` (32), `Galerkin` (28), `Multipliers` (26).
3. **Heartbeats**: `KineticTheory/Equations/Boltzmann/NonCutoff` has 35 settings above 200k, 8 above the 1M
   cap: restructure (named intermediate objects, `_apply` lemmas, split proofs).
4. **Style pass on older imported files** (ClassicalPDE first): Mathlib naming (`heatKernel`, not
   `heatKND`/`aND`), `0 < x` rather than `x > 0`, general settings (any finite-dimensional inner
   product space rather than `EuclideanSpace ℝ (Fin n)` where possible), no `@[simp]` on helper
   definitions. Model: Tau Ceti's `PDE/HeatKernel/Basic.lean`.
5. **Unimported-file review**: `Toolkit/FunctionSpaces/Sobolev` (62), `ConvexIntegration` (54),
   `ClassicalPDE` (15): keep end results, delete or merge dead code.
6. **Quality-check script** (`PDEResLib/tools/quality.py`): per file and per folder — docstring
   coverage, raised heartbeats, `respectTransparency`, long lines, tiny files (< 50 lines),
   unimported files, `sorry` outside comments (count tokens in code only, not in docstrings),
   statement names containing "jet". Run after every change to Toolkit and before each commit.

## 3. Toolkit content

1. **Audit of the files created 11-29 to 12-02**: the table in REFACTOR-ROADMAP §10 ("Toolkit
   cleanup"): move `FourierCharacter` to Bobylev, conditional move of the He 2018 dyadic group,
   merge `LpTensorProduct` / `WindowSums` / `FourierL2CompLp` / `Coercivity`, README for the unused
   Cordes cluster, neutral docstrings for the enlargement files, the `Bessel/Real.lean` vs
   `Bessel/Weighted/Real.lean` overlap.
2. **ODE layer**: a linear Carathéodory theorem (`x' = M(t)x + F(t)`, Banach-valued, `M, F`
   integrable, unique global solution, built on Mathlib's `ODE.picard`; ~300 lines); repoint
   `Galerkin/Abstract/ODE`; delete `Toolkit/ODE/Existence/AffineCaratheodoryGlobal` (its bounded-coefficient
   hypothesis is stronger than needed). Keep `CaratheodoryExistence` (general, non-Lipschitz).
3. **`LinearEvolution` completions**:
   - parabolic corollary (σ = 0, W = V): `u' ∈ L²(V')`, continuous representative in `C([0,T]; H)`,
     energy equality (300–600 lines; reuse `TimeDependent/LionsMagenes`);
   - forcing `L²(0,T; W') + L¹(0,T; H)` (150–300 lines);
   - then restate `Galerkin/Abstract/Parabolic` as a corollary (or keep it only as the explicit
     Galerkin construction), removing the duplication.
4. **Galerkin error theory**: an elliptic Céa lemma and a parabolic quasi-optimality estimate in
   `Galerkin/Abstract`; restate the linear core of Problem 107 through it.
5. **Optional, by need**: form-generated semigroups and Trotter–Kato (several hundred lines each);
   Hölder spaces (0.5k lines now) if elliptic/parabolic regularity work needs them; a
   pseudodifferential layer before AMUXY ARMA 2011 Part B (largest item; plan separately).
6. **Growth policy** for Toolkit (to be written as a short note): results enter Toolkit only through
   a promotion check — domain-independent (else the topic folder), not in Mathlib or Toolkit, stated
   in the general setting, at least one importer — and pass the quality script.

## 3A. Refactor of `Toolkit/PDE/ClassicalPDE` (added 2026-12-04, user-approved as a plan item)

The textbook (Evans-level) layer: 28.1k lines, 76 files (`Elliptic/` 55 files 20.5k, `Parabolic/`
15 files 6.0k, `Hyperbolic/` 6 files 1.6k). Line-level quality is fair (no `set_option`, 18 long
lines, Mathlib's `Δ` used); the problems are structural. It is the part of the library outside
readers open first, and the part where Tau Ceti is strongest. Same pattern as
`Toolkit/PDE/LinearEvolution`: one framework, many instances. Expected 28k → 23–25k lines; the gain
is structure (uniform API, findability), not line count. Effort 15–30 hours.

Findings (2026-12-04): about 12 files set up Lax–Milgram separately for one boundary value problem
each (Poisson/Dirichlet, Helmholtz, Neumann mean-zero, Robin, mixed Dirichlet–Neumann, closed
subspace, drift with potential, the variants file); several `IsWeakSolution` definitions; two
coefficient structures (`EllipticCoeffs`, and `ParabolicCoeffs` used in the elliptic file
`DivergenceForm/WeakSolutions`); ten short names declared in more than one file (`energy_identity`,
`unique`, `lift`, `E`, …); a weak maximum principle for the Laplacian next to the one for general
second-order operators; parabolic theory in three places (§1.5); about 15 unimported files.

| Step | Content | Decision |
|---|---|---|
| 1 Inventory | closure of the external users (Caffarelli–Vasseur tests, `EllipticRegularity/Abstract`, AMSY `Energy/Viscosity`, fractional extension, `Equations/Vlasov/Basic`); for each unimported file: documented API or delete; list of duplicates | **(decision)** per unimported file |
| 2 Coefficients | one `EllipticCoeffs` (bounded measurable, ellipticity `λ, Λ`, drift, potential) for all elliptic files; `ParabolicCoeffs` only in `Parabolic/` | |
| 3 Variational framework | one `CoerciveProblem`: closed subspace `V ⊆ H¹(Ω)`, bounded coercive form, functional; existence by Mathlib's Lax–Milgram; each boundary value problem an instance file (space, form, coercivity, classical ⇔ weak) | **(decision)** interface of `CoerciveProblem` (review a short design note first) |
| 4 Solution notions | one weak formulation per problem, namespaced (`Dirichlet.IsWeakSolution`, `Robin.IsWeakSolution`, …), with classical ⇒ weak and weak + regular ⇒ classical | public names change: importers repointed in the same pass |
| 5 Maximum principles | the Laplacian weak maximum principle becomes a corollary of the operator version | |
| 6 Parabolic | relation to `LinearEvolution` and `Galerkin/Abstract/Parabolic` (§1.5): heat equation as a `LinearEvolution` instance; duplicate solvers deleted | **(decision)** canonical parabolic solver |
| 7 Mathlib grade | the checklist of the Elliptic pilot (§2, pilot entry below): Mathlib linters, module docstrings with Main results and References, naming, Mathlib-duplicate check | |
| 8 Layout and docs | README theorem map by Evans chapter (§2.2 Laplace, §6 second-order elliptic, §7 parabolic, §2.4 wave) | |

Timing: steps 2–5 change declarations imported by the Caffarelli–Vasseur tests and by AMSY's
`Energy/Viscosity`; run them after the AMSY refactor, or repoint those importers in the same pass.
Step 7 follows the pilot.

## 4. Paper folders

1. **AMSY-Hk**: `Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/REFACTOR-ROADMAP.md` (split into Supplementary after Theorem 1.2,
   Phases 2–8 incl. 5A). Expected: ~83k on disk → about 45–52k contributing.
2. **Landau implosion (BCGJVY)**, ~107k paper-specific lines (Kinetic `Implosion` 52.0k,
   `Equations/Landau/Implosion` 35.6k, Euler `Implosion` 19.8k). Few Toolkit layers are used (3 imports of
   stability/spectral/nonlinear/`LinearEvolution` modules in total). Candidates:
   - Euler `Semigroup/` abstract estimates → `Toolkit/.../Semigroup/Stability`, `SpectralTheory`
     (0.6–1.2k saved);
   - Euler `Compact/` abstract Ehrling/Rellich → Toolkit compactness (0.4–0.8k);
   - `LaplacianLeibniz`, `Bracket` → Toolkit (0.4–0.9k);
   - Bootstrap fixed-point iteration → a generic iteration lemma shared with AMSY (0.4–0.8k);
   - phase-space spaces and calculus → a canonical kinetic phase-space Sobolev setting shared with
     AMSY (2–4k; depends on that design);
   - consolidation of `*Aux` files and internal duplicates (5–10k).
   Expected: ~107k → about 89–98k (plus a closure split into Supplementary, not yet measured).
   First step: the declaration-level closure of `landau_implosion`.
   **Hypothesis to weaken (rule: never stronger than the paper):** the local well-posedness
   hypothesis `BridgeLocalWellPosed`/`LWPHolds` is stronger than BCGJVY §10. Natural fix: prove §10
   with `LinearEvolution` (duality existence, positivity, weaker-triple uniqueness); adds 2–5k.
3. **Convex integration**: check the extra hypothesis `p < d` of Modena–Sattig 2020 Thm 1.2 against
   the paper (rule: never stronger than the paper); docstring and long-line pass (§2).
4. **Caffarelli–Vasseur 2010**: Appendix C parked (one `sorry`, unused); decide whether to finish it
   as a Galerkin test (~400–700 lines) or keep it parked and documented.

## 5. Alignment with Mathlib and Tau Ceti

Before building in an area that overlaps (function spaces, semigroups, Galerkin, parabolic theory),
check Mathlib and Tau Ceti for existing statements and naming; prefer their names where the concept
is the same. Upstream stable, general pieces to Mathlib. Record decisions in the folder README.

## 6. Order and checkpoints

1. Quality script (§2.6) and the README index skeleton (§1.2): small, and they measure progress.
2. Decisions needed from the user: §1.1 (naming), §1.5 (canonical Euler LWP), §1.6 (notes location),
   §4.4 (CV Appendix C).
3. Mechanical items: long lines, file renames (§1.1), oversized folders (§1.4), design-notes move.
4. Toolkit content (§3) and the docstring/style passes (§2.1, §2.4), Toolkit first.
5. Paper refactors (§4): AMSY first (roadmap exists), then BCGJVY after its closure is measured.

Main theorems whose axioms must stay standard throughout: `localWellPosedness` and (when proved)
`globalStabilityDecay` (AMSY-Hk), `landau_implosion`, the three convex-integration main theorems,
the Caffarelli–Vasseur theorems, the Galerkin and fluid test theorems.

Each finished item: an entry in `Restructuring/` (mapping file if anything moved) and a line in the
day's work log.

## Progress log

- 2026-12-04 19:40 · §1.4: split `KineticTheory/Implosion/Bootstrap`, `KineticTheory/Equations/Landau/Implosion/Bridge`,
  `KineticTheory/Equations/Landau/Implosion/Construction` (92 files moved, file names kept; imports and path
  mentions rewritten). Build of the Landau implosion and `KineticTheory/All` OK (4029 jobs);
  `landau_implosion`: standard axioms. Mappings: `IMPLOSION-BOOTSTRAP-`, `LANDAU-IMPLOSION-BRIDGE-`,
  `LANDAU-IMPLOSION-CONSTRUCTION-2026-12-04-MAPPING.md`. Toolkit folders wait until the JFA and AMSY
  runs are between checkpoints.
- 2026-12-04 23:55 · Linters (user decision): run the Mathlib standard linter set and Batteries
  `#lint` on **new and edited files** now (rules in `Design-Note/MATHLIB-STANDARDS-2026-12-04.pdf`;
  written into the JFA roadmap §2). Enabling `weak.linter.mathlibStandardSet` for the whole
  `PDEResLib` lib in the lakefile is **deferred**: it forces a full rebuild (~1,970 files) and
  surfaces the legacy warnings (sample: 4–10 per older file, mostly `show`→`change`, uncommented
  heartbeat raises). Do it after the folder-by-folder cleanup, while the JFA and AMSY runs are paused.
- 2026-12-04 23:00 · Heartbeat raises: removed the four easier ones without changing statements:
  `exists_coercive` (Phi1, 213k → under 200k), `SpAux.projMacro_comm_L2` (227k → 166k),
  `step_lemma` (262k → 136k), `measureToPointwise_pdgClass` (364k → 82k); `nlinarith`/`positivity`/
  `gcongr` replaced by explicit terms. `landau_implosion` and `measureToPointwise_pdgClass`: standard
  axioms. 62 raises remain in 45 files (outside AMSY/JFA/ConvexIntegration).
- 2026-12-05 00:40 · JFA `Trilinear/` → library (user decision). **Stage A approved**: the ten
  `Trilinear/` files without `JFAKernel` (≈ 4.1k lines: Theorem 1.2 core, general Gaussian
  estimates, `LocalHardy`, `LocalizedKineticEstimate`) move to `Equations/Boltzmann/NonCutoff/TrilinearEstimates/`
  at the JFA Phase 3 close, done by the JFA AI (JFA ROADMAP §R, close-out item (c)); overlaps with
  `TripleNorm/GaussianDecomposition`, `Maxwellian/MaxwellianWidth`, `CollisionEnergy/KineticWeightTransfer`
  checked and merged. Reason: ARMA 2011 and AA 2011 reuse ≈ 75% of `Trilinear/` (ARMA's range
  `γ > max(−3, −3/2 − 2s)` is exactly that of the global branch). **Stage B open**: a generic
  kernel bundle in `NonCutoff/AngularKernel/` (descriptive name, e.g. `IsPowerLawKernel K s γ`,
  beside `IsNonCutoff` and `HasAngularTailBound`) replacing the paper's `JFAKernel` (used by 35 JFA
  files); then the collision form, its continuity and the weighted commutators (≈ 4.2k) can move.
  Needs the user's decision on name and fields; after JFA Phase 3.
- 2026-12-05 16:20 · **Stage B decided (user):** library bundle `IsPowerLawNonCutoff K s γ` in
  `NonCutoff/AngularKernel/` (content of JFA's (1.2); no paper ranges in the bundle; projections to
  the weaker kernel classes); rename `JFAKernel` in all JFA files (226 today, no alias); move the
  global branch and weighted commutators (≈ 4–5k) to `NonCutoff/TrilinearEstimates/`; local branch
  stays. Done by the JFA AI after its Phase 7 close-out, before the weak-solutions retrofit (JFA
  ROADMAP §R 16:20).
- **2026-12-05 16:40. `Toolkit/NonlinearStability/` split (user-approved; plan of 2026-11-25, updated
  for D1).** `not_exists_retraction` merged into `FunctionalAnalysis/FixedPoint/Brouwer/Ball.lean`;
  `Wazewski.lean` moved to `FunctionalAnalysis/FixedPoint/Brouwer/` (namespace
  `FixedPoint.Brouwer`); `LyapunovPerron.lean` moved to `Toolkit/PDE/Stability/` (namespace
  `C0Semigroup`, so `T.exists_decaying_mildSolution`), new README there; folder deleted. No outside
  importers; builds; standard axioms.
- **2026-12-05 16:50. Paper design notes moved into paper folders (user decision).** `Design-Note/`
  subfolders of `Equations/Boltzmann/Papers/{AMSY-Hk, AMUXY-JFA-2012, AMUXY-ARMA-2011, He2018}` and
  `Equations/Landau/Implosion/`; references repointed; table in `Design-Note/README.md`.
- **Planned after the JFA run: `KineticTheory/Foundations/`** (user 2026-12-05). The five loose
  top-level files go into one folder: `Basic.lean` (spaces: `Vel`, `divergence`, phase space, i.e.
  Basic + PhaseSpace), `TimeSpace.lean`, `Moments.lean` (mass, momentum, energy,
  `HasFiniteMoments`, collision invariants), `Maxwellian.lean` (definition, scaling, derivatives,
  decay, `PolyGrowth`), `MaxwellianMoments.lean`, `Hydrodynamics.lean`. Moves only, no renames;
  waits because `Basic` is in the JFA and AMSY-Hk import closure.
- **2026-12-05 16:53. `Toolkit/Calculus/Convex/` created (user-approved).** `Geometry/ConvexEnvelope.lean`
  (182) and `OptimalTransport/ConvexAE.lean` (100) moved there; `Toolkit/Geometry/` deleted. Moves
  only; consumers `EllipticRegularity/Abstract/ABP.lean`, `OptimalTransport/Brenier.lean` repointed;
  builds.
- **Planned for the JFA Phase 7 checkpoint (user 2026-12-05): no loose files in `Toolkit/FunctionalAnalysis/`
  and `Toolkit/MeasureTheory/`.** Moves only, no renames. FunctionalAnalysis: `Operators/`
  (StrongConvergence, TrilinearExtension), `Duality/` (GelfandTriple, DualityExistence).
  MeasureTheory: `Lp/` gains L2NormSqIntegral, L2ProductConvergence, LpCauchyLimit,
  LpComplexification, LpInterpolation, WeightedLpIntersection (11 files); `Integrals/` gains
  RadialIntegrals, DyadicShellWeightedBound (7 files). Paper importers (JFA, AMSY-Hk) are repointed
  at the checkpoint: JFA by its AI via a §R note; AMSY-Hk import lines by the coordinator (user
  permission 2026-12-05, import lines only). Scheduled: user-approved 2026-12-05.
- **2026-12-05 18:00. Side finding (F1 survey): near-duplicate files.**
  `Galerkin/Examples/Problem107/Galerkin.lean` and
  `FluidEquations/NavierStokes/Incompressible/SpectralMethod/FourierGalerkinTorus/Scheme.lean`
  (453 lines each). To check and merge (one home, repoint) at the next cleanup round.
- **2026-12-06 00:20. JFA follow-ups scheduled after AA (user decision).** Continuation retrofit
  (F1 instances, ≈ −0.4k) by the JFA/AA AI after the AA close-out; the two Phase 7 abstractions
  (invariant-group regularization, difference quotients; ≈ −1.5–2.5k) once their Toolkit versions
  are written (design note pending user approval). Recorded in AA ROADMAP §R 00:20.
- **2026-12-06 10:12. After AA: generalize the moment/tensor-test machinery (user-approved).** AA
  Phase 4 rebuilt ≈ 2k lines of weak-formulation bookkeeping (tensor tests, time primitives, test
  identities) because JFA `Section6/Moments` is stated for JFA's solution class. Generalize it once
  for any F0 weak solution (with the JFA continuation retrofit) so ARMA reuses it; AA's logged reuse
  candidates: tensor-test substitution for scaled weak equations, spatial moment construction with a
  continuous quadratic form, lower velocity multiplier from the plain collision graph to L².
- **2026-12-06 11:48. Guo modules to shared folders (user decision).** The 13 modules of the JFA
  Guo retrofit (`Papers/AMUXY-JFA-2012/Section6/Energy/Hypocoercivity/`, 1,569 lines; instance
  `guoMode_isHypocoerciveCompensator`) move to `Equations/Boltzmann/MacroMicro/Hypocoercivity/`
  (compensator part: transport, projection, Maxwellian moments) and
  `Equations/Boltzmann/NonCutoff/Linearized/Hypocoercivity/` (collision-dependent part), with the
  JFA lemmas they use promoted to `NonCutoff/`. Done by the ARMA AI (formerly the JFA/AA AI) as
  the first step of ARMA; see ARMA ROADMAP §R 11:48.
- **2026-12-06. Guo promotion implemented.** Seven transport and macroscopic modules now live
  in `Equations/Boltzmann/MacroMicro/Hypocoercivity/`. The six collision-dependent modules
  live in `Equations/Boltzmann/NonCutoff/Linearized/Hypocoercivity/`. The shared
  `NonCutoff/Linearized/TripleNormCoercivity/KernelFormDomain.lean` owns the microscopic
  form-domain bound. JFA's `VelocityEstimates.lean` forwards its existing theorem to that proof.
  `NonCutoff/TrilinearEstimates/VelocityDomain/WeightedEnergy.lean` owns the weighted velocity
  norm identity.
  The promoted modules import shared files directly. The Schwartz form-domain argument inherits
  an existing indirect dependency on He's weighted trilinear estimate through
  `NonCutoff/TrilinearEstimates/SharpUpperBound.lean`. The updated module paths and declaration
  names are in JFA's `STATEMENTS.tsv`.
- **2026-12-06. Shared files importing a paper folder (found at the ARMA statement checkpoint).**
  `Equations/Boltzmann/NonCutoff/TrilinearEstimates/SharpUpperBound.lean` and `SoftPotentials.lean`
  import `Papers/He2018/WeightedCollision`. Fix: promote that module (and what it needs) into
  `NonCutoff/` and repoint He 2018. Not scheduled; needs a slot when no AI edits `NonCutoff/`.
- **2026-12-06, DONE 21:50 (ARMA pre-Phase-4 checkpoint).** File moved, three imports repointed, folder archived to `pde_ai/Archive/He2018-retired-2026-12-06/` and deleted.
- **2026-12-06. He 2018 is not a formalization target (user).** Retire `Papers/He2018/`: move its
  only Lean file `WeightedCollision.lean` (380 lines, already in namespace
  `KineticTheory.Boltzmann.NonCutoff`) to `Equations/Boltzmann/NonCutoff/TrilinearEstimates/`,
  repoint the three importers (`NonCutoff/TrilinearEstimates/{SharpUpperBound,SoftPotentials}`,
  `KineticTheory/All`), cite He 2018 in the docstring, archive the folder's README and design notes
  privately, and delete the folder. Import-path change only, but it triggers a rebuild of everything
  downstream (JFA, AA, ARMA, AMSY): do it when no AI is building (after the AMSY S2.4 fork, before
  restarting the ARMA AI or at its pre-Phase-4 checkpoint).
