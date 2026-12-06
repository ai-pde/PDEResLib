/-
Root import file for the formalization of Modena–Sattig, *Convex integration solutions to the
transport equation with full dimensional concentration*, Ann. Inst. H. Poincaré C Anal. Non
Linéaire 37 (2020) 1075–1108, built on `ConvexIntegration/Library/`.

* `Step`              — Proposition 2.1 as a step property
* `Proposition21/`     — the proof of Proposition 2.1 (Sections 4–6)
* `Iteration`, `Limit*`, `MainTheorem` — Theorems 1.2 and 1.1 assuming Proposition 2.1
* `MainProposition`    — the unconditional Theorems 1.1 and 1.2

The generic layers this paper introduced live in `ConvexIntegration/Library/`: the moving bumps
(`BuildingBlocks/MovingBump`, Lemma 4.1), the directional bilinear antidivergence `R_N`
(`Operators/DirectionalAntidiv`, without Calderón–Zygmund theory), the bump estimate toolkits
(`BuildingBlocks/BumpEstimates`, `BumpDerivEstimates`) and the `C([0,1]; L^r)` limit sequences
(`Scheme/LpSummable`). This folder imports only the library.
-/
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.MainProposition
