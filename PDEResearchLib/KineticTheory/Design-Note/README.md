# KineticTheory design notes

Design notes, plans, audits and statement logs for `PDEResLib/KineticTheory`. Nothing here is
built by Lake. Paths written inside the notes are relative to this folder.

Each topic folder keeps its notes at the top and its statement logs (`*.tsv`, one row per new or
changed declaration) in `statements/`. Folders that hold only logs have no `statements/` level.

| Folder | Contents |
|---|---|
| `FORMALIZATION-RULES.md` | Rules for every formalization in this tree |
| `Programme/` | Non-cutoff Boltzmann programme: plan, roadmap, reports, Landau revision note |
| `Foundation/` | Boltzmann foundation layers: B1–B3, SG-B, G4 (enlargement, Kato, Cordes), K1–K4, weak form |
| `AMSY-Hk/` | Paper [11], Alonso–Morimoto–Sun–Yang (`Boltzmann/Papers/AMSY-Hk`) |
| `AMUXY2012/` | Statement logs of AMUXY batches T2 (ARMA 2011) and T3 (JFA 2012; code now in `Boltzmann/Papers/AMUXY-JFA-2012/Trilinear`) |
| `He2018/` | He's sharp collision bounds (`Boltzmann/Papers/He2018`): report, declarations, logs |
| `Averaging/` | Velocity averaging: Bouchut Prop 1.1 and Thm 1.3, interfaces |
| `HahnBanach/` | Statement logs of the Hahn–Banach / Lions duality existence framework |
| `Restructuring/` | Regroups, splits and refactors: mappings and statement logs |
| `Drafts/` | Unbuilt `.lean.draft` files and surveys |

## Start here

- Programme overview: `Programme/PROGRAMME-2026-11-29.md`
- Paper [11]: `AMSY-Hk/PLAN-2026-12-02.md` (plan and decisions), `AMSY-Hk/AUDIT-2026-12-02.md`
  (paper errors and revisions R1–R3), `AMSY-Hk/SPECTRAL-DESIGN.md` (§4 design),
  `AMSY-Hk/THM-1.1-COMPLETION.md` (route to finish Thm 1.1),
  `AMSY-Hk/THM-1.2-WITHOUT-SEC5.md` (splitting proof of Thm 1.2),
  `AMSY-Hk/THM-1.2-COMPLETION.md` (formalization plan for Thm 1.2),
  `AMSY-Hk/REFACTOR-ROADMAP.md` (structural refactor after Thm 1.2), `AMSY-Hk/WORK-LOG-2026-12-02.md`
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
in the docstring of `Boltzmann/WeakForm.lean`; it is updated at the next idle rebuild.
