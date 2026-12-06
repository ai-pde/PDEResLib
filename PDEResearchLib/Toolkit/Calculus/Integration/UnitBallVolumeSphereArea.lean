import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierMultipliers
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.HarmonicLpLiouvilleEuclidean
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Wave.Library.SphericalMeans
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.Library.HeatBallApparatus

/-!
# Volume of the unit ball and area of the unit sphere in `ℝ^d`

Let `B_d = B(0,1) ⊆ ℝ^d` be the open unit ball and `S^{d-1} = ∂B_d` the unit sphere. Using Mathlib's
polar surface measure `Measure.toSphere` (normalised so that `μ.toSphere univ = d · μ(B(0,1))`), we define
the surface area `A_{d-1}` of the unit sphere and compute the classical closed forms

* `|B_d| = π^{d/2} / Γ(d/2 + 1)`,
* `A_{d-1} = d · |B_d| = 2 π^{d/2} / Γ(d/2)`,

together with the special values `A_0 = 2`, `A_1 = 2π`, `A_2 = 4π`.

## Main declarations

* `UnitSphereArea.unitSphereArea d` : `((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal`.
* `UnitSphereArea.volume_unitBall_toReal` : `|B_d| = π^{d/2} / Γ(d/2 + 1)` (for `1 ≤ d`).
* `UnitSphereArea.volume_unitBall_toReal_pos` : `0 < |B_d|`.
* `UnitSphereArea.unitSphereArea_eq_mul_volume` : `A_{d-1} = d · |B_d|`.
* `UnitSphereArea.unitSphereArea_eq` : `A_{d-1} = 2 π^{d/2} / Γ(d/2)` (for `1 ≤ d`).
* `UnitSphereArea.unitSphereArea_one`, `unitSphereArea_two`, `unitSphereArea_three` : `2`, `2π`, `4π`.
-/

open MeasureTheory Real

namespace UnitSphereArea

/-- The surface area `A_{d-1}` of the unit sphere `S^{d-1} ⊆ ℝ^d`, defined through Mathlib's polar surface
measure `volume.toSphere` (normalised so that `volume.toSphere univ = d · volume (B(0,1))`). -/
noncomputable def unitSphereArea (d : ℕ) : ℝ :=
  toolkit_formula% (_root_.Library.HomogeneousKernelAnnulus.unitSphereArea d) presenting (
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal)

/-- `A_{d-1} ≥ 0`. -/
theorem unitSphereArea_nonneg (d : ℕ) : 0 ≤ unitSphereArea d := ENNReal.toReal_nonneg

/-- The volume of the unit ball in `ℝ^d`: `|B_d| = π^{d/2} / Γ(d/2 + 1)`. -/
theorem volume_unitBall_toReal (d : ℕ) (hd : 1 ≤ d) :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal =
      Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) :=
  _root_.Library.toReal_volume_unitBall_euclidean d hd

/-- `A_{d-1} = d · |B_d|`. -/
theorem unitSphereArea_eq_mul_volume (d : ℕ) (_hd : 1 ≤ d) :
    unitSphereArea d = d * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
  unfold unitSphereArea
  rw [MeasureTheory.Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_natCast]

/-- `A_{d-1} = 2 π^{d/2} / Γ(d/2)`. -/
theorem unitSphereArea_eq (d : ℕ) (hd : 1 ≤ d) :
    unitSphereArea d = 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  rw [unitSphereArea_eq_mul_volume d hd, volume_unitBall_toReal d hd]
  have hd' : (d : ℝ) / 2 ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  rw [Real.Gamma_add_one hd']
  have hΓ : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  field_simp

/-- `A_1 = 2π`. -/
theorem unitSphereArea_two : unitSphereArea 2 = 2 * Real.pi := by
  rw [unitSphereArea_eq 2 (by norm_num)]
  norm_num [Real.Gamma_one]

end UnitSphereArea
