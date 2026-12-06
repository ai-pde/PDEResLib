import Mathlib
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.Calculus.Library.InteriorCutoffs
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheoremApparatus
import PDEResearchLib.Toolkit.Calculus.Library.TaylorFormula
import PDEResearchLib.Toolkit.MeasureTheory.Library.LocalConstancy

/-!
# Outward unit normals, interior touching balls of smooth domains, boundaries of components

The Library's domain vocabulary (`Library/Domains/SmoothDomains.lean`, L4) has `C^k`/smooth
boundaries (`GeneralizedDivergenceStandalone.HasSmoothBoundary`) but no notion of the outward
unit normal used in Neumann/Robin boundary conditions. This file adds it, on an arbitrary real
inner product space (so it applies to `EN m`, `EuclideanSpace ℝ (Fin n)`, …).

Encoding. The normal is a *geometric* property of a vector at a boundary point
(unit length, orthogonal to the tangent cone of `∂Ω`, pointing out of `Ω̄`, with the backward ray
entering `Ω`), not a value computed from a chart; a field `ν : E → E` is an outward normal field
when it has this property at every boundary point. Callers supply `ν` as data, exactly as in
`∂_ν u = ⟪∇u, ν⟫`.
Reference: `OutwardNormal.IsOutwardNormalAt`, `OutwardNormal.IsOutwardNormal`
(`PDE/Background/CalculusMeasureTheory/OutwardNormalTouchingBall.lean`).

Also: on a domain with smooth boundary every boundary point has an interior touching ball whose
radial direction is the outward normal (L46), and the boundary of a connected component of an
open set lies in the boundary of the set, a nonempty bounded set has nonempty boundary and the
boundary of a bounded set in a proper space is compact (L42),
and interior parallel sets
`U^ε = {x ∈ U : dist(x, ∂U) > ε}` with the distance to the boundary (L58).
-/

namespace Library

/-! ## L41: Outward unit normals -/

section
open Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace OutwardNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `v` is an **outward unit normal** to `Ω` at `x`: `‖v‖ = 1`, `v` is orthogonal to every
tangent direction of `∂Ω` at `x`, the forward ray `x + t v` leaves `Ω̄` and the backward ray
`x − t v` lies in `Ω` for all small `t > 0`. -/
def IsOutwardNormalAt (Ω : Set E) (x v : E) : Prop :=
  ‖v‖ = 1 ∧
  (∀ y ∈ tangentConeAt ℝ (frontier Ω) x, ⟪v, y⟫ = 0) ∧
  (∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • v ∉ closure Ω) ∧
  (∀ᶠ t in 𝓝[>] (0 : ℝ), x - t • v ∈ Ω)

/-- `ν` is an **outward unit normal field** on `∂Ω`. -/
def IsOutwardNormal (Ω : Set E) (ν : E → E) : Prop :=
  ∀ x ∈ frontier Ω, IsOutwardNormalAt Ω x (ν x)

end OutwardNormal
end


section
open Set Filter Topology
open scoped RealInnerProductSpace

namespace OutwardNormal

end OutwardNormal

end

section
open Set Filter Topology

end

section
open Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace OutwardNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end OutwardNormal

end


section
open Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace OutwardNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end OutwardNormal

end

section
open Set Filter Topology

end

section
open scoped RealInnerProductSpace

namespace OutwardNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end OutwardNormal

end

/-! ## L46: Interior touching balls of smooth domains -/

section
open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

namespace GeneralizedDivergenceStandalone

namespace InteriorBall

variable {m : ℕ}

end InteriorBall

end GeneralizedDivergenceStandalone
end

/-! ### Uniform interior balls of bounded `C²` domains

`Library.GeneralizedDivergenceStandalone.InteriorBall.exists_uniform_interior_ball`: a bounded
open set with `C²` boundary (`HasCkBoundary 2`) has interior balls of a uniform radius `R`
touching near every boundary point, with `‖x − y‖ ≤ R − κ · dist(x, ∂Ω)`; the chart-local step
is `InteriorBall.exists_chart_constant`. Pointwise consequence:
`InteriorBall.exists_touching_ball_of_hasCkBoundary`, an interior touching ball at every boundary
point.
Ported from `PDE/Background/CalculusMeasureTheory/DivergenceTheorem/UniformInteriorBall.lean`. -/

section
open Set Metric InnerProductSpace
open scoped RealInnerProductSpace

namespace GeneralizedDivergenceStandalone

namespace InteriorBall

variable {m : ℕ}

/-! ### The uniform interior ball condition -/

end InteriorBall

end GeneralizedDivergenceStandalone

end


/-! ## L42: Boundaries of connected components of open sets -/

section
open Set

namespace OpenComponents

variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] {Ω : Set X}

end OpenComponents
end

section
open Set Bornology

end

section
open Set Bornology

end

/-! ## L58: Interior parallel sets and the distance to the boundary -/

section
open Set Metric EMetric
open scoped Pointwise ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end

section
open Set Metric

end

end Library

open Set Metric EMetric

namespace Library

end Library
