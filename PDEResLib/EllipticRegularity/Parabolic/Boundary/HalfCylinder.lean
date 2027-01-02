import PDEResLib.EllipticRegularity.Elliptic.Boundary.FlatHessianEstimate
import PDEResLib.EllipticRegularity.Parabolic.Boundary.Reflection
import PDEResLib.EllipticRegularity.Parabolic.Schauder.FrozenCoefficients

/-!
# Cylinders at a flat lateral boundary

Let `H = {c < ℓ(x)}` be a half-space, as a set in the space-time. On the sets `Q_r(z) ∩ H` with
`z ∈ H` the variation of the gradient of a function of class `C^{2,1}` is bounded by `D²u` and
`∂ₜu`, uniformly up to the hyperplane.

## Main results

* `cylinder_inter_halfSpace`: the set `Q_r(z) ∩ H` is a product.
* `IsC21On.norm_spaceFDeriv_sub_le_halfSpace`: the variation of `Du` for the parabolic distance.
-/

open MeasureTheory TopologicalSpace Set Metric Module Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

/-- The part of a backward cylinder in a half-space is a product. -/
theorem cylinder_inter_halfSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : ℝ × E) (r : ℝ) (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    cylinder z r ∩ halfSpace (spaceForm ℓ) c =
      Ioc (z.1 - r ^ 2) z.1 ×ˢ (ball z.2 r ∩ halfSpace ℓ c) := by
  ext y
  exact and_assoc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ℓ : E →L[ℝ] ℝ} {c : ℝ} {u : ℝ × E → ℝ} {U : Set (ℝ × E)}

/-- **The variation of `Du` up to a flat boundary**: if `|D²u| ≤ M₂` and `|∂ₜu| ≤ M₃` on
`Q̄_r(z) ∩ H`, then `|Du(y) − Du(z)| ≤ (5 M₂ + 8 M₃) d(y, z)` with the parabolic distance `d`. -/
theorem IsC21On.norm_spaceFDeriv_sub_le_halfSpace (hu : IsC21On u U) (_hU : IsOpen U) (hℓ : ℓ ≠ 0)
    {z y : ℝ × E} {r M₂ M₃ : ℝ} (hr : 0 ≤ r) (hzH : c < ℓ z.2)
    (hsub : closedCylinder z r ∩ halfSpace (spaceForm ℓ) c ⊆ U)
    (h2 : ∀ w ∈ closedCylinder z r ∩ halfSpace (spaceForm ℓ) c,
      ‖spaceFDeriv (spaceFDeriv u) w‖ ≤ M₂)
    (h3 : ∀ w ∈ closedCylinder z r ∩ halfSpace (spaceForm ℓ) c, |timeDeriv u w| ≤ M₃)
    (hy : y ∈ closedCylinder z r ∩ halfSpace (spaceForm ℓ) c) :
    ‖spaceFDeriv u y - spaceFDeriv u z‖ ≤ (5 * M₂ + 8 * M₃) * parabolicDist y z :=
  hu.norm_spaceFDeriv_sub_le_within (convex_coe_halfSpace ℓ c)
    (fun ρ ↦ hasInteriorBalls_halfSpace hℓ c ρ Subset.rfl) hr hzH hsub h2 h3 hy

end EllipticRegularity.Parabolic
