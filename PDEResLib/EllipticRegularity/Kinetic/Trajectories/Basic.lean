import PDEResLib.EllipticRegularity.Kinetic.Geometry.GalileanGroup

/-!
# Kinetic trajectories

The curve `σ ↦ z ∘ trajectory σ (a, b)` starts at `z`, runs backwards in time with time `t - σ⁴`,
has the relative velocity `σ² a + σ³ b`, and its position follows the velocity. For `σ > 0` the map
from the parameters `(a, b)` to the position and the velocity is a linear isomorphism with
determinant of order `σ^{9d}`.

## Main definitions

* `trajectory σ m`: the end point of the curve from the origin.
* `trajectoryMeasure R M`: the image of the Lebesgue measure on `(0, R] × B_M` under `trajectory`.
-/

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- The point `(-σ⁴, -(2/3 σ⁶ a + 4/7 σ⁷ b), σ² a + σ³ b)` of the curve with parameters `(a, b)`. -/
def trajectory (σ : ℝ) (m : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : Phase d :=
  (-σ ^ 4, -((2 / 3 * σ ^ 6) • m.1 + (4 / 7 * σ ^ 7) • m.2), σ ^ 2 • m.1 + σ ^ 3 • m.2)

/-- The trajectories depend smoothly on all variables. -/
theorem contDiff_trajectory : ContDiff ℝ ∞
    fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ trajectory q.1 q.2 := by
  unfold trajectory; fun_prop

/-- The image of the Lebesgue measure on `(0, R] × B_M` under `trajectory`. -/
def trajectoryMeasure (d : ℕ) (R M : ℝ) : Measure (Phase d) :=
  (volume.restrict (Ioc 0 R ×ˢ closedBall 0 M)).map fun q ↦ trajectory q.1 q.2

end EllipticRegularity.Kinetic
