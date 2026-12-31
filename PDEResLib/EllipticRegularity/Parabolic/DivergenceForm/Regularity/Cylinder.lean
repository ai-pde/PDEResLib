import PDEResLib.EllipticRegularity.Elliptic.Euclidean.Setting
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Equation.Operations
import PDEResLib.EllipticRegularity.Parabolic.Energy.Setting

/-!
# Backward cylinders in Euclidean space

The backward cylinders `Q_R(t, x) = (t − R², t] × B_R(x)` and their relation to the open cylinders
of the weak formulation and to the parabolic ball family.

## Main definitions

* `openBall x R`: the open ball as an element of `Opens`.
* `cylinder z R`: the backward cylinder `Q_R(z)`.

## Main results

* `parabolicCyl_eq_cylinder`: the backward cylinders are those of the ball family.
* `restrict_cylinder`: `Q_R(z)` and the open cylinder differ by a null set.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

/-- An open ball as an element of `Opens`. -/
abbrev openBall (x : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball x R, isOpen_ball⟩

/-- A small cylinder has finite measure. -/
theorem volume_cylinder_ne_top (T₀ T₁ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    volume (timeCylinder T₀ T₁ (openBall x R) : Set (ℝ × EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
  change (volume.prod volume) (Ioo T₀ T₁ ×ˢ ball x R) ≠ ⊤
  rw [Measure.prod_prod, Real.volume_Ioo]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne

/-- The backward cylinder `Q_R(t, x) = (t − R², t] × B_R(x)`. -/
def cylinder {E : Type*} [NormedAddCommGroup E] (z : ℝ × E) (R : ℝ) : Set (ℝ × E) :=
  Ioc (z.1 - R ^ 2) z.1 ×ˢ ball z.2 R

/-- Backward cylinders are measurable. -/
theorem measurableSet_cylinder (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    MeasurableSet (cylinder z R) :=
  measurableSet_Ioc.prod measurableSet_ball

/-- The backward cylinders are those of the ball family of Euclidean balls. -/
theorem parabolicCyl_eq_cylinder (z : ℝ × EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 ≤ R) :
    parabolicCyl (euclideanBallFamily d) z R = cylinder z R := by
  rw [parabolicCyl, max_eq_left hR, cylinder, euclideanBallFamily_ball]

/-- Concentric backward cylinders are nested. -/
theorem cylinder_subset_cylinder {E : Type*} [NormedAddCommGroup E] (z : ℝ × E) {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) : cylinder z r ⊆ cylinder z R :=
  prod_mono (Ioc_subset_Ioc_left (by gcongr)) (ball_subset_ball hrR)

/-- The center belongs to the cylinder. -/
theorem mem_cylinder_self {E : Type*} [NormedAddCommGroup E] (z : ℝ × E) {r : ℝ} (hr : 0 < r) :
    z ∈ cylinder z r :=
  ⟨⟨sub_lt_self _ (by positivity), le_rfl⟩, mem_ball_self hr⟩

/-- The backward cylinder and the open cylinder differ by a null set. -/
theorem restrict_cylinder (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    volume.restrict (cylinder z R) =
      volume.restrict (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) := by
  rw [restrict_timeCylinder, Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.prod_restrict]
  rfl

/-- A backward cylinder contained in `[T₀, T₁] × Ω` is contained in `(T₀, T₁) × Ω` up to a null
set. -/
theorem restrict_cylinder_le {T₀ T₁ : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {z : ℝ × EuclideanSpace ℝ (Fin d)} {R : ℝ} (h0 : T₀ ≤ z.1 - R ^ 2) (h1 : z.1 ≤ T₁)
    (hΩ : ball z.2 R ⊆ Ω) :
    volume.restrict (cylinder z R) ≤ volume.restrict (timeCylinder T₀ T₁ Ω) := by
  rw [restrict_cylinder]
  exact Measure.restrict_mono (timeCylinder_mono h0 h1 (show openBall z.2 R ≤ Ω from hΩ)) le_rfl

end EllipticRegularity.Parabolic
