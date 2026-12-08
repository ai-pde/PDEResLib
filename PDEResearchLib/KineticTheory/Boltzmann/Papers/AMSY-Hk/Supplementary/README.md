# Supplementary results of [11]

Results formalized during the [11] project that the main theorems (`localWellPosedness`,
Thm 1.1; `globalStabilityDecay`, Thm 1.2) do not use. They are kept compiling for future use.
Main folders never import this folder.

First pass (2026-12-03), at file level: files imported by no file of the Thm 1.1 / Thm 1.2 code
(closure of `Existence/Local*` and `Existence/Global*`). Declaration-level classification (moving
unused lemmas out of files that are otherwise used) follows when Thm 1.2 is complete; see
`Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/REFACTOR-ROADMAP.md`, Phase 3.

| Folder | Content | Origin |
|---|---|---|
| `Spectral/` | Thm 4.4 / Cor 4.2 enlargement (`Enlargement`), the grazing weight commutator (`GrazingCommutator`), the null space and essential spectrum of the paper route of §4.1 (`NullSpace`, `EssentialSpectrum`), the Thm 4.3 assembly (`Dissipativity`, `FormDomain`) | `Spectral/`, `Spectral/DMS/`, `Spectral/GaussianSpectrum/`, `Spectral/WeightedDissipation/` |
| `Energy/` | the extended-real route to the collision pairings on the viscous domain (`CutoffLimit`, `CollisionDifferenceBound`, `WeightedSpatial`), superseded energy pieces (`SpatialCommutator`, `SpatialVelocityDissipation`), and superseded linear-existence plumbing (`AdjointSource`, `ViscousDuality`) | `Energy/`, `Coercivity/`, `Existence/` |

Most of §4 stays in `Spectral/` for now, because the Thm 1.2 code imports it (Thm 4.1, the
Lemma 4.1 repair, the eigenbasis, Weyl, relative compactness, and the Thm 4.3 tail estimates via
`WeakFormBridge`); the declaration-level pass will separate the lemmas Thm 1.2 actually uses. Declarations keep their names;
only module paths changed.

## Declaration-level pass (2026-12-04)

After Thm 1.2 was proved, the closure of `localWellPosedness` and `globalStabilityDecay` was
recomputed at declaration level. Whole files with no used declaration moved here (49 files), and the
unused declarations of 37 mixed files moved to same-topic files here that import the slimmed main
file. New folders: `ProjectedPolynomial/` (the superseded projected f₁ chain of Thm 1.2),
`Existence/`, `Coercivity/`, `LinearInstance/`, `Spaces/`, `UpperBounds/`; `Spectral/` and `Energy/`
grew. Full record: `Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/SUPPLEMENTARY-MOVES-2026-12-04.md`. Size: 20,562 lines in
99 files (main: 70,419 lines).

**Status: frozen.** This folder is out of scope for the refactor of the main code. It is not
maintained; files that stop compiling after later changes are recorded here, not repaired. Main
code never imports it. Three files do not compile and never did (unfinished files of the abandoned
projected chain, no importer): `ProjectedPolynomial/GlobalPolynomialDualForce`,
`ProjectedPolynomial/GlobalPolynomialViscousTrace`, `ProjectedPolynomial/GlobalPolynomialCompactness`.
