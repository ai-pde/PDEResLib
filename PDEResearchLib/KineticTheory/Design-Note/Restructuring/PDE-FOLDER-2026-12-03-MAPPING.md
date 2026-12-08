# Toolkit/PDE folder, 2026-12-03

Requested by the user: a `Toolkit/PDE/` folder parallel to `Toolkit/ODE/`, holding
`ClassicalPDE/` and, at the same level, a new folder for the duality (Hahn–Banach / Lions)
existence theory of linear evolution equations.

| Old | New |
|---|---|
| `Toolkit/ClassicalPDE/` (76 files, 28k lines) | `Toolkit/PDE/ClassicalPDE/` |
| `Toolkit/FunctionSpaces/TimeDependent/DualityExistence.lean` | `Toolkit/PDE/LinearEvolution/Duality/DualityExistence.lean` |

Module names change accordingly (`PDEResLib.Toolkit.ClassicalPDE.*` →
`PDEResLib.Toolkit.PDE.ClassicalPDE.*`, `PDEResLib.Toolkit.FunctionSpaces.TimeDependent.DualityExistence`
→ `PDEResLib.Toolkit.PDE.LinearEvolution.Duality.DualityExistence`). Declarations and namespaces are
unchanged (the time layer keeps the namespace `PDEResLib.TimeDependent`; renaming it is a
declaration change and needs approval). Not moved: `Toolkit/FunctionalAnalysis/Duality/DualityExistence.lean`
(the abstract Hahn–Banach principle, functional analysis) and `KineticTheory/LinearCauchy/` (the
kinetic instance). Snapshot folders outside `PDEResLib/` were not edited.

References rewritten in 116 files (91 Lean): imports, path mentions in docstrings and notes,
`tools/rules.json`, the Toolkit table in `PDEResLib/README.md` (new row `PDE/LinearEvolution/`).
One file of the AMSY-Hk paper folder changed (import line only):
`Equations/Boltzmann/Papers/AMSY-Hk/Energy/Viscosity.lean`.

Build after the move: all 91 rewritten Lean modules and their dependents build (3863 jobs), 2026-12-03.
