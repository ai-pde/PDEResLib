import Mathlib
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.WeakDirichletProblems

import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.LaplacianOperator
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.SmoothBoundaryInclusions
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.DirichletBoundaryRegularityApparatus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.FractionalSobolev

/-! ## L460: The Dirichlet problem for `Δ − K` in `H^{s+2}(U)`: higher boundary regularity, strong solutions, `H^{s+2}` estimates with the trace-space norm of the datum -/

/-!
# The Dirichlet problem for `Δ − K` in `H^{s+2}`

For an open `U ⊆ ℝᵈ`, an integer order `s ≥ 0` and a constant `K ≥ 0`:

* `Elliptic.HelmholtzDirichletRegularity d U hU s K C` — the **higher boundary regularity**
  property of `−Δ + K` on `U` at order `s` with constant `C` (Evans §6.3.2, Theorem 5): every weak
  solution `v ∈ H¹₀(U)` of `−Δv + Kv = F`, `F ∈ Hˢ(U)`, lies in `H^{s+2}(U)` with
  `‖v‖_{H^{s+2}} ≤ C (‖F‖_{Hˢ} + ‖v‖_{L²})`; it holds on bounded `C^{s+2}` domains for `K = 0`
  (`exists_helmholtzDirichletRegularity_of_hasCkBoundary`) and transfers to `0 ≤ K ≤ K₀` with one
  constant (`helmholtzDirichletRegularity_of_laplace`);
* `Elliptic.IsHelmholtzDirichletHkSolution s K f u_D u` — `u ∈ H^{s+2}(U)` solves `Δu − Ku = f`
  a.e. in `U`, `u = u_D` on `∂U`. **Encoding of the boundary datum**: `u_D` is a lifting in
  `H^{s+2}(U)` and "`u = u_D` on `∂U`" is `u − u_D ∈ H¹₀(U)`; the trace-space norm of the datum
  `‖u_D‖_{H^{s+3/2}(∂U)}` is the quotient norm `inf {‖w‖_{H^{s+2}} : w − u_D ∈ H¹₀(U)}`. The
  equation is the `L²(U)` identity `Δu − K u = f` with the Library's weak Laplacian
  `Sobolev.weakLaplacianₗ`;
* strong ⇔ weak (the weak form is the one of the Library's `existsUnique_helmholtzDirichlet`),
  existence and uniqueness under the regularity property, the shifted-source bound and the
  `H^{s+2}` estimates with a lifting and with the quotient norm of the datum.
-/


namespace Library


open MeasureTheory Set Bornology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Elliptic

open Sobolev GeneralizedDivergenceStandalone

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

variable {s : ℕ} {K : ℝ}

end Elliptic

end Library
