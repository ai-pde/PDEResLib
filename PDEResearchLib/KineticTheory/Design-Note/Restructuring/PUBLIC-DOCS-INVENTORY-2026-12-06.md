# Public-docs inventory (2026-12-06, draft for review)

Every non-Lean file under `PDEResLib/` (667), with a proposed tier. Nothing has been moved. This file is itself tier 3.

* **Tier 1** (public docs): `1` = folder README, keep after curation; `1?` = expository write-up or figure, publish only after review (they cite file:line and status, which go stale).
* **Tier 2** (design history): move to an archive outside the package.
* **Tier 3** (private working records): roadmaps, logs, statement logs, reports, plans, slides, migration tools; never public.
* **Scratch**: build artifacts, backups, drafts inside the source tree; delete or `.gitignore`.

Flags from file contents: **process text** (AI coordination, budgets, approvals inside a tier-1 file: rewrite first), **paper corrections** (unreviewed claims about published papers: vet before anything public), **private path/email** (local paths or contact details: remove).

**Decision (user, 2026-12-06):** only Tier 1 is published. Tier 2, Tier 3 and scratch stay private.
Tier 1? (expository) items are **private too** (user, 2026-12-06): moved to `/Users/weiran/pde_ai/Expositions/` (outside the package) as source material for hand-written public expositions.

## Summary

| Category | Files |
|---|---|
| Tier 1 (READMEs) | 40 |
| Tier 1? (expository) | 25 |
| Tier 2 (design history) | 193 |
| Tier 3 (private) | 36 |
| Scratch | 373 |

| Flag | Files |
|---|---|
| private path/email | 16 |
| process text | 13 |
| paper corrections | 13 |

## Tier 1 (READMEs) (40)

* `EllipticRegularity/Abstract/Kinetic/README.md`
* `EllipticRegularity/Paper/CaffarelliVasseur2010/README.md` — **process text**
* `FluidEquations/Euler/Compressible/README.md`
* `FluidEquations/NavierStokes/Compressible/README.md`
* `FluidEquations/README.md`
* `HyperbolicEquations/README.md`
* `KineticTheory/Calculus/README.md`
* `KineticTheory/Design-Note/README.md` — **process text**
* `KineticTheory/Equations/Boltzmann/Cutoff/Linearized/README.md`
* `KineticTheory/Equations/Boltzmann/NonCutoff/BobylevFormula/README.md`
* `KineticTheory/Equations/Boltzmann/NonCutoff/CancellationLemma/README.md`
* `KineticTheory/Equations/Boltzmann/NonCutoff/Linearized/README.md`
* `KineticTheory/Equations/Boltzmann/NonCutoff/Linearized/TripleNormCoercivity/README.md`
* `KineticTheory/Equations/Boltzmann/NonCutoff/NonIsotropicNorm/README.md`
* `KineticTheory/Equations/Boltzmann/NonCutoff/README.md`
* `KineticTheory/Equations/Boltzmann/NonCutoff/TrilinearEstimates/README.md`
* `KineticTheory/Equations/Boltzmann/Papers/AMSY-Hk/LinearInstance/README.md` — **process text**
* `KineticTheory/Equations/Boltzmann/Papers/AMSY-Hk/README.md` — **process text, paper corrections**
* `KineticTheory/Equations/Boltzmann/Papers/AMSY-Hk/Supplementary/README.md`
* `KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/README.md`
* `KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/README.md` — **process text, paper corrections**
* `KineticTheory/Equations/Boltzmann/Papers/He2018/README.md`
* `KineticTheory/Equations/Landau/Implosion/README.md` — **process text**
* `KineticTheory/Implosion/Calculus/README.md`
* `KineticTheory/Implosion/README.md`
* `KineticTheory/README.md`
* `README.md`
* `Toolkit/Calculus/Convex/README.md`
* `Toolkit/FunctionSpaces/Besov/Paraproduct/README.md`
* `Toolkit/FunctionSpaces/TimeDependent/README.md`
* `Toolkit/FunctionalAnalysis/Hypocoercivity/README.md`
* `Toolkit/FunctionalAnalysis/Semigroup/README.md` — **process text**
* `Toolkit/FunctionalAnalysis/SpectralTheory/README.md` — **process text**
* `Toolkit/HarmonicAnalysis/Multipliers/Mikhlin/README.md` — **process text**
* `Toolkit/OptimalTransport/README.md` — **process text**
* `Toolkit/PDE/Continuation/README.md` — **process text**
* `Toolkit/PDE/Hypocoercivity/README.md`
* `Toolkit/PDE/LinearEvolution/README.md`
* `Toolkit/PDE/Stability/README.md`
* `Toolkit/PDE/WeakSolutions/README.md` — **process text**

## Tier 1? (expository) (25) — moved to `pde_ai/Expositions/` on 2026-12-06

* `Galerkin/GALERKIN-OVERVIEW-2026-12-05.pdf`
* `Galerkin/GALERKIN-OVERVIEW-2026-12-05.tex`
* `Galerkin/GALERKIN-STRUCTURE-2026-12-05.pdf`
* `Galerkin/GALERKIN-STRUCTURE-2026-12-05.png`
* `Galerkin/GALERKIN-STRUCTURE-2026-12-05.tex`
* `KineticTheory/Design-Note/Programme/LIBRARY-STRUCTURE-2026-12-05-gen.py`
* `KineticTheory/Design-Note/Programme/LIBRARY-STRUCTURE-2026-12-05-tree.tex`
* `KineticTheory/Design-Note/Programme/LIBRARY-STRUCTURE-2026-12-05.pdf`
* `KineticTheory/Design-Note/Programme/LIBRARY-STRUCTURE-2026-12-05.png`
* `KineticTheory/Design-Note/Programme/LIBRARY-STRUCTURE-2026-12-05.tex`
* `Toolkit/FunctionalAnalysis/Hypocoercivity/DMS-GENERALIZATION-2026-12-05-gen.py`
* `Toolkit/FunctionalAnalysis/Hypocoercivity/DMS-GENERALIZATION-2026-12-05-tree.tex`
* `Toolkit/FunctionalAnalysis/Hypocoercivity/DMS-GENERALIZATION-2026-12-05.pdf`
* `Toolkit/FunctionalAnalysis/Hypocoercivity/DMS-GENERALIZATION-2026-12-05.png`
* `Toolkit/FunctionalAnalysis/Hypocoercivity/DMS-GENERALIZATION-2026-12-05.tex`
* `Toolkit/FunctionalAnalysis/Hypocoercivity/GENERALIZED-DMS-2026-12-06.pdf`
* `Toolkit/FunctionalAnalysis/Hypocoercivity/GENERALIZED-DMS-2026-12-06.tex` — **paper corrections**
* `Toolkit/FunctionalAnalysis/Hypocoercivity/GUO-DMS-2026-12-05.pdf`
* `Toolkit/FunctionalAnalysis/Hypocoercivity/GUO-DMS-2026-12-05.png`
* `Toolkit/FunctionalAnalysis/Hypocoercivity/GUO-DMS-2026-12-05.tex`
* `Toolkit/PDE/NEAR-EQUILIBRIUM-STRUCTURE-2026-12-05.pdf`
* `Toolkit/PDE/NEAR-EQUILIBRIUM-STRUCTURE-2026-12-05.png`
* `Toolkit/PDE/NEAR-EQUILIBRIUM-STRUCTURE-2026-12-05.tex`
* `Toolkit/PDE/WeakSolutions/WEAK-SOLUTIONS-FRAMEWORK-2026-12-05.pdf`
* `Toolkit/PDE/WeakSolutions/WEAK-SOLUTIONS-FRAMEWORK-2026-12-05.tex` — **process text**

## Tier 2 (design history) (193)

Grouped by folder; flagged files listed individually.

* `EllipticRegularity/Paper/CaffarelliVasseur2010/Gaps/` — 6 files
* `KineticTheory/Design-Note/` — 3 files
  * `KineticTheory/Design-Note/FORMALIZATION-RULES.md` — **private path/email**
  * `KineticTheory/Design-Note/MATHLIB-STANDARDS-2026-12-04.tex` — **private path/email**
* `KineticTheory/Design-Note/Averaging/` — 2 files
* `KineticTheory/Design-Note/Averaging/statements/` — 2 files
* `KineticTheory/Design-Note/Drafts/` — 4 files
* `KineticTheory/Design-Note/Foundation/` — 6 files
  * `KineticTheory/Design-Note/Foundation/LINEAR-EVOLUTION-PLAN.md` — **private path/email**
* `KineticTheory/Design-Note/Foundation/statements/` — 15 files
* `KineticTheory/Design-Note/HahnBanach/` — 4 files
* `KineticTheory/Design-Note/Programme/` — 3 files
  * `KineticTheory/Design-Note/Programme/PROGRAMME-2026-11-29.md` — **private path/email**
* `KineticTheory/Design-Note/Restructuring/` — 10 files
* `KineticTheory/Design-Note/Restructuring/statements/` — 5 files
* `KineticTheory/Equations/Boltzmann/Papers/AMSY-Hk/` — 2 files
* `KineticTheory/Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/` — 16 files
  * `KineticTheory/Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/AUDIT-2026-12-02.md` — **paper corrections**
  * `KineticTheory/Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/MESSAGE-SWITCH-F1-TO-FRAMEWORK.md` — **private path/email**
  * `KineticTheory/Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/REFACTOR-ROADMAP.md` — **private path/email**
  * `KineticTheory/Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/SPECTRAL-DESIGN.md` — **paper corrections**
  * `KineticTheory/Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/THM-1.1-COMPLETION.md` — **private path/email**
  * `KineticTheory/Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/THM-1.2-COMPLETION.md` — **paper corrections, private path/email**
* `KineticTheory/Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/statements/` — 8 files
* `KineticTheory/Equations/Boltzmann/Papers/AMUXY-ARMA-2011/Design-Note/statements/` — 1 files
* `KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/` — 1 files
* `KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/Design-Note/` — 2 files
* `KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/Design-Note/statements/` — 17 files
* `KineticTheory/Equations/Boltzmann/Papers/He2018/Design-Note/` — 4 files
  * `KineticTheory/Equations/Boltzmann/Papers/He2018/Design-Note/DECLARATIONS-2026-11-30.tex` — **paper corrections**
* `KineticTheory/Equations/Boltzmann/Papers/He2018/Design-Note/statements/` — 17 files
* `KineticTheory/Equations/Landau/Implosion/` — 2 files
* `KineticTheory/Equations/Landau/Implosion/Design-Note/` — 1 files
* `Toolkit/FunctionSpaces/Sobolev/Design-Note/` — 56 files
* `Toolkit/FunctionSpaces/Sobolev/Domains/` — 1 files
* `Toolkit/FunctionalAnalysis/Hypocoercivity/` — 1 files
  * `Toolkit/FunctionalAnalysis/Hypocoercivity/DESIGN-HYPOCOERCIVITY-2026-12-05.md` — **paper corrections**
* `Toolkit/FunctionalAnalysis/Semigroup/Approximation/` — 1 files
* `Toolkit/PDE/` — 1 files
* `Toolkit/PDE/Continuation/` — 1 files
* `Toolkit/PDE/WeakSolutions/` — 1 files

## Tier 3 (private) (36)

Grouped by folder; flagged files listed individually.

* `KineticTheory/Design-Note/Programme/` — 12 files
  * `KineticTheory/Design-Note/Programme/LIBRARY-ASSESSMENT-2026-12-04.tex` — **paper corrections**
  * `KineticTheory/Design-Note/Programme/PROGRESS-REPORT-2026-11-29.tex` — **private path/email**
  * `KineticTheory/Design-Note/Programme/REPORT-2026-11-29.md` — **private path/email**
  * `KineticTheory/Design-Note/Programme/REPORT-2026-11-29.tex` — **private path/email**
* `KineticTheory/Design-Note/Programme/Slides-2026-12-05/` — 2 files
* `KineticTheory/Design-Note/Restructuring/` — 1 files
  * `KineticTheory/Design-Note/Restructuring/LIBRARY-CLEANUP-PLAN-2026-12-04.md` — **private path/email**
* `KineticTheory/Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/refactor-baseline/` — 5 files
* `KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/` — 3 files
  * `KineticTheory/Equations/Boltzmann/Papers/AMUXY-AA-2011/ROADMAP.md` — **paper corrections, private path/email**
* `KineticTheory/Equations/Boltzmann/Papers/AMUXY-ARMA-2011/` — 1 files
  * `KineticTheory/Equations/Boltzmann/Papers/AMUXY-ARMA-2011/ROADMAP.md` — **paper corrections, private path/email**
* `KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/` — 3 files
  * `KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/LOG.md` — **paper corrections**
  * `KineticTheory/Equations/Boltzmann/Papers/AMUXY-JFA-2012/ROADMAP.md` — **paper corrections, private path/email**
* `KineticTheory/Equations/Boltzmann/PhaseSobolev/` — 1 files
* `tools/` — 8 files
  * `tools/make_reslib.py` — **private path/email**

## Scratch (373)

The AMSY-Hk `.build/` belongs to that refactoring run.

* `KineticTheory/Equations/Boltzmann/Papers/AMSY-Hk/.build/…` — 350 files
* `KineticTheory/Design-Note/Restructuring/tools-tmp` — 16 files
* `KineticTheory/Design-Note/Drafts` — 5 files
* `KineticTheory/Equations/Boltzmann/Papers/AMSY-Hk/Design-Note` — 1 files
* `Toolkit/FunctionSpaces/Sobolev` — 1 files
