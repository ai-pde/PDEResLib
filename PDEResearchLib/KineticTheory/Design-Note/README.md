# KineticTheory design notes

Design notes, plans, audits and statement logs for `PDEResLib/KineticTheory`. Nothing here is
built by Lake. Paths written inside the notes are relative to this folder.

Each topic folder keeps its notes at the top and its statement logs (`*.tsv`, one row per new or
changed declaration) in `statements/`. Folders that hold only logs have no `statements/` level.

| Folder | Contents |
|---|---|
| `FORMALIZATION-RULES.md` | Rules for every formalization in this tree |
| `Programme/` | Non-cutoff Boltzmann programme: plan, roadmap, reports, surveys, library assessment |
| `Foundation/` | Boltzmann foundation layers: B1–B3, SG-B, G4 (enlargement, Kato, Cordes), K1–K4, weak form |
| `Averaging/` | Velocity averaging: Bouchut Prop 1.1 and Thm 1.3, interfaces |
| `HahnBanach/` | Statement logs of the Hahn–Banach / Lions duality existence framework |
| `Restructuring/` | Regroups, splits and refactors: mappings and statement logs |
| `Drafts/` | Unbuilt `.lean.draft` files and surveys |

**Paper design notes live in their paper folders** (moved 2026-12-05, user decision), each in a
`Design-Note/` subfolder (paths relative to `KineticTheory/`):

| Paper | Notes |
|---|---|
| Paper [11], Alonso–Morimoto–Sun–Yang | `Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/` (formerly `Design-Note/AMSY-Hk/`) |
| AMUXY JFA 2012 | `Equations/Boltzmann/Papers/AMUXY-JFA-2012/Design-Note/`: `JFA-2012-ROADMAP.{tex,pdf}` (formerly in `Programme/`), `statements/T3-*.tsv` (formerly `AMUXY2012/`) |
| AMUXY ARMA 2011 | `Equations/Boltzmann/Papers/AMUXY-ARMA-2011/Design-Note/statements/T2-*.tsv` (formerly `AMUXY2012/`) |
| He 2018 | retired 2026-12-06 (not a formalization target); notes archived privately in `pde_ai/Archive/He2018-retired-2026-12-06/` |
| Landau implosion | `Equations/Landau/Implosion/Design-Note/LANDAU-IMPLOSION-REVISION-2026-11-29.pdf` (formerly in `Programme/`) |

## Start here

- Programme overview: `Programme/PROGRAMME-2026-11-29.md`
- Paper [11]: start with `Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/PLAN-2026-12-02.md` and
  `REFACTOR-ROADMAP.md` in the same folder
- Microscopic coercivity: `Foundation/B3.md`; Gaussian spectral gap: `Foundation/SG-B.md`
- Abstract linear existence (Lions duality), proposal: `Foundation/LINEAR-EVOLUTION-FRAMEWORK.md`
- Library moves: `Restructuring/REGROUP-2026-12-01-MAPPING.md`,
  `Restructuring/LINEARIZED-SPLIT-2026-12-02-MAPPING.md`

## Reorganization of 2026-12-02

Files were moved into the folders above and the redundant prefixes were dropped
(`BOLTZMANN-`, `BOLTZMANN-HE-`, `BOLTZMANN-AMUXY-`, `PAPER-11-`, `HAHN-BANACH-`, `-STATEMENTS`).
For example `PAPER-11-S4B-STATEMENTS.tsv` is now `AMSY-Hk/statements/S4B.tsv`, and
`BOLTZMANN-PROGRAMME-2026-11-29.md` is now `Programme/PROGRAMME-2026-11-29.md`. References in
the notes, `KineticTheory/README.md` and the B3 folder README were updated. One reference remains
in the docstring of `Equations/Boltzmann/WeakForm.lean`; it is updated at the next idle rebuild.
