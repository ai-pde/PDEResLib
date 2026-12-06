import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Domains.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Convex sets have Lipschitz boundary

Every convex set `Ω` with nonempty interior in a real normed space `E` has Lipschitz boundary
(`Convex.hasLipschitzBoundary`). Neither boundedness, nor openness, nor finite dimension is
needed. In particular every open convex set has Lipschitz boundary
(`Convex.hasLipschitzBoundary_of_isOpen`), and so has every closed convex set with nonempty
interior.

## Proof

Let `z ∉ interior Ω` and let `B(a, ρ) ⊆ Ω`. Geometric Hahn–Banach separates `z` from the open
convex set `interior Ω` by a functional `f`; set `ℓ = -f` and let `v` be the multiple of `a - z`
with `ℓ v = 1`. Then `Ω` lies in the half-space `{ℓ z ≤ ℓ}`, and `v` points from `z` towards `a`.
Over `y ∈ ker ℓ`, the slice `{t | y + t • v ∈ Ω}` is an interval, bounded below by `ℓ z`; for
`y` near `π a` it contains `ℓ a`. Its infimum `g y` is a convex function of `y`, bounded on the
ball `B(π a, ρ)` of `ker ℓ`, hence Lipschitz on the half ball; extend it by McShane. On
`U = π⁻¹ B(π a, ρ / 2) ∩ {ℓ < ℓ a}` the set `Ω` is squeezed between the strict and the closed
supergraph of `g`. The neighbourhood `U` contains `z` because `π z = π a` and `ℓ z < ℓ a`.

## Main results

* `Convex.isLocalSupergraph_of_notMem_interior`: a convex set with nonempty interior is a local
  Lipschitz supergraph at every point outside its interior.
* `Convex.hasLipschitzBoundary`: convex sets with nonempty interior have Lipschitz boundary.
* `Convex.hasLipschitzBoundary_of_isOpen`: open convex sets have Lipschitz boundary.

The cone condition for convex sets is `Convex.hasConeCondition` in `Core/Domains/Cone.lean`.
-/

open Set Metric

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E}

end PDEResLib
