import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.WeightGeometry
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.AngularMoments

/-! # Second angular moment in the Appendix B weight error -/

open MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Uniform mass of the squared deflection sine for nonzero incoming relative velocity. -/
theorem lintegral_ang_mul_sin_half_sq_le {d : ℕ} {K : CollisionKernel d}
    {s : ℝ} {C : ℝ≥0} (h : NonCutoff.HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs : s < 1) (z : Vel d) (hz : z ≠ 0) :
    (∫⁻ σ : sphere (0 : Vel d) 1,
      ENNReal.ofReal (K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) *
        Real.sin (deviationAngle z σ / 2) ^ 2) ∂sphereMeasure d) ≤
      C * ENNReal.ofReal (angularMomentConst d s) := by
  let X := sphere (0 : Vel d) 1
  let D (σ : X) := ENNReal.ofReal (K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) *
    Real.sin (deviationAngle z σ / 2) ^ 2)
  let U := ENNReal.ofReal (‖z‖ ^ 2)
  have hU : U ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos (norm_pos_iff.mpr hz))
  have hUt : U ≠ ⊤ := ENNReal.ofReal_ne_top
  have he (σ : X) : ENNReal.ofReal (K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) *
      ‖postVelStar z 0 σ‖ ^ 2) = U * D σ := by
    have hh := norm_postVel_sub_eq_mul_sin_half z 0 σ (norm_eq_of_mem_sphere σ)
    rw [postVel_sub_self_eq_neg, norm_neg, sub_zero] at hh
    rw [hh, mul_pow, ← ENNReal.ofReal_mul (sq_nonneg (‖z‖ : ℝ))]
    congr 1
    ring
  have hh := h.lintegral_sphere_postVelStar_sq_le hd hs z
  simp_rw [he] at hh
  rw [lintegral_const_mul' _ _ hUt, ENNReal.ofReal_mul (angularMomentConst_nonneg hs)] at hh
  have hbound : U * (∫⁻ σ : X, D σ ∂sphereMeasure d) ≤
      U * (C * ENNReal.ofReal (angularMomentConst d s)) := hh.trans_eq (by dsimp [U]; ac_rfl)
  have hcancel := mul_le_mul_right hbound U⁻¹
  rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hU hUt, one_mul, one_mul] at hcancel
  exact hcancel

end KineticTheory.Boltzmann.AMSY
