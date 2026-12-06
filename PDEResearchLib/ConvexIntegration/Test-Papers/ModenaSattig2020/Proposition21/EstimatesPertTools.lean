import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.Proposition21.Setup
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.BumpDerivEstimates
import PDEResearchLib.ConvexIntegration.Library.Operators.ImprovedHolder

/-!
# Tools for the estimates on the perturbations (Section 4.3)

* `dbump_ep φ m μ λ c`: the bump `gbump` whose `i`-th slot carries the profile `φ^{(mᵢ)}`; it is
  closed under partial derivatives (`pd_dbump_ep`, `pdIter_dbump_ep`) and has the `L^r` bound
  `μ^{−d/r} K^d` (`eLpNorm_dbump_le_ep`) when `K` bounds the derivatives of `φ` up to order `M ≥ mᵢ`;
* `eLpNorm_pdIter_term_le_ep`: the Leibniz bound (Lemma 4.10) for `∂_σ^k (b · a · dbump_ep m)`;
* `exists_bound_pdIter_ep`: uniform bounds on `[0, 1]` for directional derivatives of smooth
  periodic families;
* the abstract consequences `eLpNorm_dirAntidiv_le_osc_ep`, `eLpNorm_pd_dirAntidiv_le_osc_ep` of
  `(3.10)` for functions with derivative bounds `A L^{k+1}` (Lemmas 4.11, 4.12).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.ModenaSattig


end ConvexIntegration.ModenaSattig
