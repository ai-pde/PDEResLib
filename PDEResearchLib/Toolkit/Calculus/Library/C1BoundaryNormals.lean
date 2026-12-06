import Mathlib
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.C1DomainGeometry
import PDEResearchLib.Toolkit.Calculus.Library.BoundaryGeometry
import PDEResearchLib.Toolkit.Calculus.GraphHausdorffMeasure.Library.HypersurfaceIntegration

/-! ## L130: Outward normals of `C¹` boundaries: continuous unit normal fields; functions vanishing on the boundary have normal gradients -/

/-!
# Normal gradients on `C¹` boundaries

At a boundary point `x` of an open `Ω ⊆ EN m` with `C¹` boundary, every vector orthogonal to an
outward unit normal `ν` is tangent to `∂Ω`; hence a function vanishing on `∂Ω` and differentiable
at `x` has `∇ρ(x) = ⟪∇ρ(x), ν⟫ ν` (vocabulary of L97: `HasC1Boundary`,
`OutwardNormal.IsOutwardNormalAt`). Every open set with `C¹` boundary carries an outward unit normal
field continuous on `∂Ω` (`exists_continuous_isOutwardNormal`). On `EuclideanSpace ℝ (Fin (m + 1))`
the same fact reads `|∇ρ(x)| = |∂_ν ρ(x)|`
(`EuclideanModel.norm_gradient_eq_abs_fderiv_normal_of_eqOn_zero_frontier`), and every direction
`ξ` with `⟪ξ, ν⟫ < 0` enters `Ω` (`eventually_add_smul_mem_of_inner_neg`).
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Library

namespace GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

end GeneralizedDivergenceStandalone

end Library

namespace Library

section
open Set Filter Topology
open scoped RealInnerProductSpace

namespace GeneralizedDivergenceStandalone.EuclideanModel

variable {m : ℕ}

end GeneralizedDivergenceStandalone.EuclideanModel

end

section
open Set Filter Topology Metric Bornology
open scoped ContDiff Laplacian RealInnerProductSpace

end

section

namespace GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

end GeneralizedDivergenceStandalone

end

end Library

namespace Library

section
open Set Filter Topology Metric Bornology
open scoped RealInnerProductSpace

namespace GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

end GeneralizedDivergenceStandalone

namespace OutwardNormal

open GeneralizedDivergenceStandalone

variable {m : ℕ} {A : Set (EN m)}

end OutwardNormal

end

end Library
