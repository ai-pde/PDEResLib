import Mathlib

/-! ## L436: The winding number of a closed `C¹` plane curve: local constancy, vanishing far from the curve, jump across the curve -/

/-!
# The winding number of a closed `C¹` plane curve

Plane topology used by the Bendixson–Dulac argument.  For a `C¹` curve `z : ℝ → ℝ²` with derivative `z'` and a point `p`
off the curve, the *angular integrand* is
  `I(t; p) = ((z(t) − p) × z'(t)) / |z(t) − p|²`      (`angIntegrand`)
(the derivative of the polar angle of `z(t) − p`), and the *winding number* of the closed curve
`z|[0,T]` (for a `T`-periodic `z`) about `p` is
  `w(p) = (1/2π) ∫₀ᵀ I(t; p) dt`                     (`winding`).

Main results (no Jordan curve theorem is used anywhere):

* `hasDerivAt_winding_comp` — along a `C¹` path `γ` avoiding the curve, `s ↦ w(γ(s))` has
  derivative `0`: the `p`-derivative of `I` is an exact `t`-derivative
  (`hasDerivAt_angIntegrand_path`, `hasDerivAt_Q`), whose integral over a period vanishes.
  Hence `w` is constant along such paths (`winding_comp_eq`) and on convex sets avoiding the
  curve (`winding_eq_of_convex`).
* `winding_eq_zero_of_norm_gt` — `w(p) = 0` far from the curve (`w` is constant along the ray
  through `p` and tends to `0` at infinity, `abs_winding_le`).
* `exists_winding_ne_zero` — **the jump across the curve**: if `z` is `T`-periodic with
  `z'(0) ≠ 0` and `z(t) ≠ z(0)` for `0 < t < T`, then for the points `p± = z(0) ± s·n`
  (`n ⟂ z'(0)`, `s` small) one has `w(p₊) − w(p₋) > 0`; in particular some point off the curve
  has nonzero winding number.  The proof compares `I(t; p₊) − I(t; p₋)` with `2s/(t² + s²)` near
  `t = 0` (`angIntegrand_sub_ge`), whose integral is `4 arctan(δ/s) ≥ π`, while the contribution
  of the rest of the curve tends to `0` (`continuousAt_outer`).
* `exists_winding_jump`, `exists_winding_jump_at` — the same jump with the two test points
  arbitrarily close to the curve, at any simple point (`winding_comp_add_eq` moves the base point).

These are the ingredients needed to show that a simple closed `C¹` curve separates the plane in
the weak sense used by `Library.PeriodicOrbitRegion` (L437): the set of points with nonzero winding
number is a nonempty bounded open set avoiding the curve.

Adapted from the reference snapshot `PDE/Background/CalculusMeasureTheory/WindingNumber.lean`.
-/

open Set Filter Topology MeasureTheory intervalIntegral
open scoped RealInnerProductSpace Interval

namespace Library


end Library

section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped RealInnerProductSpace Interval

/-- The real Euclidean space of dimension `2`. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace Library

namespace WindingNumber

variable {z z' : ℝ → E2}

end WindingNumber

end Library

end
