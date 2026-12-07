import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Regularity.DivergenceForm.InteriorH2Estimate
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.MaximumPrinciples.WeakMaximumPrinciple
import PDEResearchLib.Toolkit.FunctionSpaces.Holder.C2NormDecomposition
import PDEResearchLib.Toolkit.FunctionSpaces.Holder.Library.HolderSpaces

/-!
# Calculus of the coordinate partial derivatives `∂ᵢ = Elliptic.pd i`

Pointwise sum/product/power rules for the partial derivatives `pd i f x = Df(x) eᵢ` on
`EuclideanSpace ℝ (Fin d)` (with `DifferentiableAt` side conditions, so that they can be used as
`simp` rewrite rules with `fun_prop` as discharger), congruence of `pd` under local equality of
functions, differentiability of iterated partials of `C^n` functions on open sets, symmetry of
iterated partials on open sets, and the bridge

  `ellipticOp 1 0 0 f x = −Σᵢ ∂ᵢ∂ᵢ f (x)`   (`f` `C²` at `x`),

identifying the library's non-divergence operator with identity coefficients (used in the weak
maximum principle) with minus the sum of the second coordinate partials.
-/

open Filter Topology

namespace Elliptic

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)


section regularity

variable {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin d) → ℝ}
include hU

end regularity

end Elliptic
