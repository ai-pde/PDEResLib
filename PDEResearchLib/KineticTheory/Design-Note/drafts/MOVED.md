# Drafts that moved into the library

- `DualityExistence.lean.draft` (abstract Hahn–Banach / Lions duality existence, A1–A5) was ported
  on 2026-11-29 to `PDEResLib/Toolkit/FunctionalAnalysis/DualityExistence.lean` and deleted here
  (log: `../HahnBanach/A-2026-11-29.tsv`).
- From `DualityExistenceKinetic.lean.draft`, ported on 2026-11-29: **Part B** (time layer:
  `backwardEnergyConst`, the backward energy estimate, existence, du Bois-Reymond) to
  `PDEResLib/Toolkit/PDE/LinearEvolution/Duality/DualityExistence.lean`, and **Part C′** (collision
  adjoint) to `PDEResLib/KineticTheory/Boltzmann/CollisionAdjoint.lean` (log:
  `../HahnBanach/BC-2026-11-29.tsv`). The draft still holds Part C (kinetic layer,
  waiting on the test-class decision) and the CMP example (deferred, HB-8). Note: the draft's `hE`
  misparses (`∫` swallows the following `+`); the library version is parenthesized.
- From `DualityExistenceKinetic.lean.draft`, ported on 2026-11-30: **Part C** (kinetic layer) to
  `PDEResLib/KineticTheory/LinearCauchy/{WeakSolution,DualityExistence}.lean` plus
  `timeTestFunctions` in `KineticTheory/Foundations/Basic.lean` (log:
  `../HahnBanach/C-2026-11-30.tsv`). The draft now holds only the `LinearCMP` worked
  example (AMUXY CMP 2011 Thm 4.2), deferred by decision HB-8.
