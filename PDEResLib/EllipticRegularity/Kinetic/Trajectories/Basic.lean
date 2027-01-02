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

## Main results

* `exists_isCompact_trajectory`: the curves from a compact set stay in a compact set.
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

/-- Trajectories depend continuously on a parameter. -/
@[fun_prop]
theorem _root_.Continuous.trajectory {X : Type*} [TopologicalSpace X] {σ : X → ℝ}
    {m : X → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (hσ : Continuous σ)
    (hm : Continuous m) : Continuous fun x ↦ trajectory (σ x) (m x) :=
  contDiff_trajectory.continuous.comp (hσ.prodMk hm)

/-- Trajectories are measurable functions of a parameter. -/
@[fun_prop]
theorem _root_.Measurable.trajectory {X : Type*} [MeasurableSpace X] {σ : X → ℝ}
    {m : X → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (hσ : Measurable σ)
    (hm : Measurable m) : Measurable fun x ↦ trajectory (σ x) (m x) :=
  contDiff_trajectory.continuous.measurable.comp (hσ.prodMk hm)

/-- The trajectories for times in `[0, R]` and parameters in `B_M` from a compact set of starting
points stay in a compact set. -/
theorem exists_isCompact_trajectory {V : Set (Phase d)} (hV : IsCompact V) (R M : ℝ) :
    ∃ K, IsCompact K ∧ ∀ z ∈ V, ∀ σ ∈ Icc 0 R, ∀ m ∈ closedBall 0 M,
      kmul z (trajectory σ m) ∈ K :=
  ⟨_, (hV.prod (isCompact_Icc.prod (isCompact_closedBall 0 M))).image
    (by fun_prop : Continuous fun q : Phase d × ℝ × _ ↦ kmul q.1 (trajectory q.2.1 q.2.2)),
    fun z hz σ hσ m hm ↦ ⟨(z, σ, m), ⟨hz, hσ, hm⟩, rfl⟩⟩

/-- The image of the Lebesgue measure on `(0, R] × B_M` under `trajectory`. -/
def trajectoryMeasure (d : ℕ) (R M : ℝ) : Measure (Phase d) :=
  (volume.restrict (Ioc 0 R ×ˢ closedBall 0 M)).map fun q ↦ trajectory q.1 q.2

end EllipticRegularity.Kinetic
