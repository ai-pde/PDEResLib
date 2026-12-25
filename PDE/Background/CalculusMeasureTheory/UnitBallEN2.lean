import PDE.Background.CalculusMeasureTheory.C1BoundaryGeometry

/-!
# The unit ball of `ℝ³ ≅ EN 2` as a divergence-theorem domain

The divergence-theorem layer works on `EN m = WithLp 2 (EM m × ℝ)`; for `m = 2` this is `ℝ³`,
isometric to `E = EuclideanSpace ℝ (Fin 3)` via `E_to_EN2`.  We transport the ℝ³ facts
`PDEDomain.hasC1Boundary_ball` and `ball_outward_normal` to the unit ball `Metric.ball 0 1 ⊆ EN 2`:
it has `C¹` boundary and `x ↦ x` is its outward unit normal.
-/

open GeneralizedDivergenceStandalone

namespace GeneralizedDivergenceStandalone

/-- The unit ball of `EN 2 ≅ ℝ³` has `C¹` boundary. -/
theorem hasC1Boundary_unitBall_EN2 : HasC1Boundary (Metric.ball (0 : EN 2) 1) := by
  have h := PDEDomain.hasC1Boundary_ball (0 : E) 1 one_pos
  unfold PDEDomain.HasC1Boundary at h
  rw [image_ball_E_to_EN2, map_zero] at h
  exact h

/-- `x ↦ x` is the outward unit normal of the unit ball of `EN 2 ≅ ℝ³`. -/
theorem isOutwardNormal_unitBall_EN2 : IsOutwardNormal (Metric.ball (0 : EN 2) 1) (fun x => x) := by
  have h := ball_outward_normal (0 : E) 1
  unfold IsOutwardUnitNormal at h
  rw [image_ball_E_to_EN2, map_zero] at h
  simpa using h

end GeneralizedDivergenceStandalone
