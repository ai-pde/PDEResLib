import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Divergence
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Examples.Basic

/-!
# The divergence theorem on balls

For a Euclidean ball `B = ball c r` (`r > 0`) in a finite-dimensional real inner product space,
the outward unit normal at `x ∈ ∂B = sphere c r` is `(x - c) / r`, and the divergence theorem
reads `∫_B div V dx = ∫_{∂B} ⟪V, (x - c) / r⟫ dσ`.

## Main results

* `isOutwardNormal_ball`, `outwardNormal_ball`: the outward normal of `ball c r`.
* `setIntegral_divergence_ball_eq`: the divergence theorem on balls;
  `setIntegral_divergence_ball_eq_zero`: `∫_B div V = 0` when `⟪V x, x - c⟫ = 0` on the sphere
  (the old layer assumed this vanishing to first order).

## Implementation notes

* Design: `Core/Design-Note/TRACES-DESIGN-2026-11-25.md`, wave T3d. Balls have `C^∞` boundary
  (`hasCkBoundary_ball`, `Domains/Examples/Basic.lean`); the normal is verified directly against the
  defining property `IsOutwardNormal`.
-/

open MeasureTheory Set Filter Metric Topology Bornology
open scoped RealInnerProductSpace

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The outward normal of a ball**: at `x ∈ sphere c r`, `r > 0`, the outward unit normal of
`ball c r` is `r⁻¹ • (x - c)`. -/
theorem isOutwardNormal_ball {c x : E} {r : ℝ} (hr : 0 < r) (hx : x ∈ sphere c r) :
    IsOutwardNormal (ball c r) x (r⁻¹ • (x - c)) := by
  have hxc : ‖x - c‖ = r := by rwa [mem_sphere, dist_eq_norm] at hx
  refine isOutwardNormal_of_hasFDerivAt (F := fun y ↦ ‖y - c‖ ^ 2 - r ^ 2) (a := 2 * r)
    (by positivity) ?_ ((((hasFDerivAt_id x).sub_const c).norm_sq.sub_const _).congr_fderiv ?_)
    (by simp [hxc]) (.of_forall fun y hy ↦ ?_) (.of_forall fun y hy ↦ ?_)
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, hxc, inv_mul_cancel₀ hr.ne']
  · ext w
    simp [hr.ne', mul_assoc]
  · rw [isOpen_ball.interior_eq, mem_ball, dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hr.le (sub_neg.1 hy)
  · rw [closure_ball c hr.ne', mem_closedBall, dist_eq_norm, not_le]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (sub_pos.1 hy)

/-- **The outward normal field of a ball**: `outwardNormal (ball c r) x = r⁻¹ • (x - c)` on
`sphere c r`, `r > 0`. -/
theorem outwardNormal_ball {c x : E} {r : ℝ} (hr : 0 < r) (hx : x ∈ sphere c r) :
    outwardNormal (ball c r) x = r⁻¹ • (x - c) :=
  (isOutwardNormal_ball hr hx).outwardNormal_eq

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The divergence theorem on a ball**: for a vector field `V` of class `C¹` on an open set
containing `closedBall c r`, `r > 0`, `∫_{ball c r} div V dx = ∫_{∂B} ⟪V, (x - c) / r⟫ dσ`. -/
theorem setIntegral_divergence_ball_eq {c : E} {r : ℝ} (hr : 0 < r) {O : Set E} (hO : IsOpen O)
    (hBO : closedBall c r ⊆ O) {V : E → E} (hV : ContDiffOn ℝ 1 V O) :
    ∫ x in ball c r, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) =
      ∫ x, ⟪V x, r⁻¹ • (x - c)⟫ ∂boundaryMeasure (ball c r) := by
  rw [(hasCkBoundary_ball c r 1).setIntegral_divergence_eq isBounded_ball hO
    (by rwa [closure_ball c hr.ne']) hV]
  refine integral_congr_ae (ae_mem_frontier_boundaryMeasure.mono fun x hx ↦ ?_)
  rw [frontier_ball c hr.ne'] at hx
  simp only [outwardNormal_ball hr hx]

/-- On a ball, `∫_B div V = 0` for a vector field `V` of class `C¹` near `closedBall c r` with
`⟪V x, x - c⟫ = 0` on `sphere c r`. -/
theorem setIntegral_divergence_ball_eq_zero {c : E} {r : ℝ} (hr : 0 < r) {O : Set E}
    (hO : IsOpen O) (hBO : closedBall c r ⊆ O) {V : E → E} (hV : ContDiffOn ℝ 1 V O)
    (hV0 : ∀ x ∈ sphere c r, ⟪V x, x - c⟫ = 0) :
    ∫ x in ball c r, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) = 0 := by
  rw [setIntegral_divergence_ball_eq hr hO hBO hV]
  refine integral_eq_zero_of_ae (ae_mem_frontier_boundaryMeasure.mono fun x hx ↦ ?_)
  rw [frontier_ball c hr.ne'] at hx
  simp [inner_smul_right, hV0 x hx]

end PDEResLib
