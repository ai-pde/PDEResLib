import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Kernel
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.AngularMoments
/-! # The radial bound for the Gaussian correction in AA Proposition 2.4 -/
open MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open NonCutoff
local notation "V" => Vel 3
/-- The local inverse-distance term in the radial cancellation bound. -/
def localInverseSpeed (z : V) : ℝ := (closedBall (0 : V) 1).indicator (fun y => ‖y‖⁻¹) z
/-- The local radial moment is nonnegative. -/
theorem localInverseSpeed_nonneg (z : V) : 0 ≤ localInverseSpeed z :=
  indicator_nonneg (fun y _ => inv_nonneg.mpr (norm_nonneg y)) z
/-- The local radial moment is measurable. -/
theorem measurable_localInverseSpeed : Measurable localInverseSpeed :=
  measurable_norm.inv.indicator isClosed_closedBall.measurableSet
/-- The clipped angular moment is sufficient for the Gaussian Taylor remainder
throughout the hard-potential range. -/
theorem hard_remainderWeight_le {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (hK : IsPowerLawNonCutoff K s γ) (hC : HasAngularTailBound K s C)
    (hhard : HardPotential s γ) (z : V) :
    (1 + ‖z‖⁻¹) * remainderWeight K z ≤
      (2 * C * angularMomentConst 3 s) *
        (localInverseSpeed z + bracket z ^ (γ + 2 * s)) := by
  have ha : 0 ≤ (C : ℝ) * angularMomentConst 3 s :=
    mul_nonneg C.coe_nonneg (angularMomentConst_nonneg hK.s_lt_one)
  have hβ : 0 < γ + 2 * s := hhard
  have hγ : 0 < γ + 2 := by linarith [hK.s_lt_one]
  let r := ‖z‖
  have hr₀ : 0 ≤ r := norm_nonneg _
  have hpow₁ : 1 ≤ bracket z ^ (γ + 2 * s) :=
    by simpa only [Real.rpow_zero] using bracket_rpow_mono (ξ := z) hβ.le
  have hRad : (1 + r⁻¹) * (K.kin r * min (r ^ 2) (r ^ (2 * s))) ≤
      2 * (localInverseSpeed z + bracket z ^ (γ + 2 * s)) := by
    rcases hr₀.eq_or_lt with hr | hr
    · have hloc := localInverseSpeed_nonneg z
      have hs : 2 * s ≠ 0 := by linarith [hK.s_pos]
      simp only [← hr, inv_zero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        Real.zero_rpow hs, min_self, mul_zero]
      positivity
    by_cases hnear : r ≤ 1
    · have hloc : localInverseSpeed z = r⁻¹ := by
        rw [localInverseSpeed, indicator_of_mem]
        exact mem_closedBall_zero_iff.mpr hnear
      have h₂ : r ^ (γ + 2) ≤ 1 := Real.rpow_le_one hr.le hnear hγ.le
      calc
        _ ≤ (1 + r⁻¹) * (K.kin r * r ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (min_le_left _ _) (K.kin_nonneg _)) (by positivity)
        _ = (1 + r⁻¹) * r ^ (γ + 2) := by
          rw [hK.kinetic_power _ hr, ← Real.rpow_two, ← Real.rpow_add hr]
        _ ≤ 1 + r⁻¹ := mul_le_of_le_one_right (by positivity) h₂
        _ ≤ 2 * (localInverseSpeed z + bracket z ^ (γ + 2 * s)) := by
          rw [hloc]
          linarith [inv_nonneg.mpr hr.le]
    · have hloc : localInverseSpeed z = 0 := by
        rw [localInverseSpeed, indicator_of_notMem]
        exact fun h => hnear (mem_closedBall_zero_iff.mp h)
      have hinv : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_not_ge hnear)
      have hnorm : r ≤ bracket z := norm_le_bracket z
      calc
        _ ≤ 2 * (K.kin r * r ^ (2 * s)) := by
          exact mul_le_mul (by linarith only [hinv])
            (mul_le_mul_of_nonneg_left (min_le_right _ _) (K.kin_nonneg _))
            (mul_nonneg (K.kin_nonneg _) (le_min (sq_nonneg _) (Real.rpow_nonneg hr.le _)))
            (by norm_num)
        _ = 2 * r ^ (γ + 2 * s) := by
          rw [hK.kinetic_power _ hr, ← Real.rpow_add hr]
        _ ≤ 2 * (localInverseSpeed z + bracket z ^ (γ + 2 * s)) := by
          rw [hloc, zero_add]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hnorm hβ.le) (by norm_num)
  calc
    _ ≤ (1 + ‖z‖⁻¹) * ((C : ℝ) * angularMomentConst 3 s *
        (K.kin ‖z‖ * min (‖z‖ ^ 2) (‖z‖ ^ (2 * s)))) :=
      mul_le_mul_of_nonneg_left (hC.remainderWeight_le (by decide) hK.s_lt_one z) (by positivity)
    _ = ((C : ℝ) * angularMomentConst 3 s) *
        ((1 + r⁻¹) * (K.kin r * min (r ^ 2) (r ^ (2 * s)))) := by dsimp only [r]; ring
    _ ≤ (2 * C * angularMomentConst 3 s) *
        (localInverseSpeed z + bracket z ^ (γ + 2 * s)) := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left hRad ha
end KineticTheory.Boltzmann.AMUXY.AA
