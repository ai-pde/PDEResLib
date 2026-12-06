/-
Root import file for the formalization of Modena–Székelyhidi, *Non-renormalized solutions to the
continuity equation*, Calc. Var. (2019) 58:208, built on `ConvexIntegration/Library/`.

* `Step`            — Proposition 4.1 as a step property; the initial state (via the library's
                      `residualDefect`)
* `Iteration`       — the iteration and the estimates (40)–(42)
* `LimitDensity`    — `ρ ∈ C([0,1]; L¹)` and the bound (43)
* `LimitField`      — `u ∈ C([0,1] × 𝕋^d)` and the bound (44)
* `LimitWeak`       — the limit is a weak solution
* `LimitSobolev`    — `u ∈ ⋂_{p < d−1} C([0,1]; W^{1,p})`
* `MainTheorem`     — Theorems 1.2 and 1.1 assuming Proposition 4.1
* `Mikado`          — the Mikado blocks with `a = d − 1`, `b = 0` (Section 5.1)
* `MainProposition` — Proposition 4.1 and the unconditional Theorems 1.1, 1.2
* `Proposition41/`  — the proof of Proposition 4.1 (Sections 5–7)

The generic layers this paper introduced now live in `ConvexIntegration/Library/`: the `Φ`-layer
(`Library/Diffeo/`), smooth flows (`Library/Flow/`), the time partition and defect cutoff
(`Library/Transport/TimePartition`, `DefectCutoff`), the estimate toolkit (`Library/Torus/EstimateTools`)
and the exact-preservation tools (`Library/Scheme/ExactPreservation`, `LpSummable`). This folder
imports only the library.
-/
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Step
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Iteration
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.LimitDensity
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.LimitField
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.LimitWeak
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.LimitSobolev
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.MainTheorem
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Mikado
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.MainProposition
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Proposition41.Main
import PDEResearchLib.ConvexIntegration.Library.Diffeo.TimeDependent
import PDEResearchLib.ConvexIntegration.Library.Diffeo.Oscillation
import PDEResearchLib.ConvexIntegration.Library.Flow.TwoTime
