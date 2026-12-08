import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.TruncatedFirstMoment

/-!
# Angular first and second moments for the Gaussian polynomial tests

The proof of (6.7) (p. 992) Taylor-expands the polynomial test `q` at `v` and uses the symmetry
`∫_{S²} b(σ·k) (σ − (σ·k) k) dσ = 0` to cancel the transverse part of `v' − v`. This file proves the
corresponding bound for the angular-truncated kernel: the first angular moment of the displacement
is of order one in the relative speed, uniformly in the truncation.

## Main results

* `norm_integral_angularTruncation_displacement_le`: the first moment bound.
-/

open MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- The full truncated displacement first moment has order one in the
relative speed. Its transverse part cancels, and its bound is uniform
in the angular truncation. -/
theorem norm_integral_angularTruncation_displacement_le
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    {ε : ℝ} (hε : 0 < ε) (z : Vel d) :
    ‖∫ σ : sphere (0 : Vel d) 1, (K.angularTruncation ε).ang (⟪z, (σ : Vel d)⟫ / ‖z‖) •
        postVelStar z 0 σ ∂sphereMeasure d‖ ≤ C * angularMomentConst d s * ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [postVelStar]
  let r := ‖z‖⁻¹
  have hz₀ : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hr : 0 < r := inv_pos.mpr hz₀
  let ψ (a : ℝ) := if a ≤ 1 then (1 : ℝ) else 0
  have hψ : Measurable ψ := measurable_const.ite (measurableSet_Iic) measurable_const
  obtain h₀ := h.norm_scaled_integral_displacement_cutoff_postVelStar_le hd hs hε hr hz
    hψ (M := 1) (R := 1) (by norm_num)
    (fun a => by dsimp [ψ]; split_ifs <;> norm_num)
    (fun a ha => if_neg ha.not_ge)
  have hψ' (σ : sphere (0 : Vel d) 1) : ψ (r * ‖postVelStar z 0 σ‖) = 1 := by
    apply if_pos
    exact (mul_le_mul_of_nonneg_left (norm_postVelStar_zero_le z (norm_eq_of_mem_sphere σ))
      hr.le).trans_eq (inv_mul_cancel₀ hz₀.ne')
  have hscale : r ^ (2 - 2 * s) * ‖z‖ ^ (-2 * s) = (‖z‖ ^ 2)⁻¹ := by
    dsimp only [r]
    rw [Real.inv_rpow hz₀.le, ← Real.rpow_neg hz₀.le, ← Real.rpow_add hz₀,
      show -(2 - 2 * s) + (-2 * s) = (-2 : ℝ) by ring, Real.rpow_neg hz₀.le, Real.rpow_two]
  simp only [hψ', mul_one, hscale, norm_smul, Real.norm_eq_abs, one_mul, Real.one_rpow,
    abs_of_nonneg (by positivity : 0 ≤ (‖z‖ ^ 2)⁻¹)] at h₀
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (‖z‖ ^ 2)⁻¹)
  have he : (C : ℝ) * angularMomentConst d s * ‖z‖⁻¹ =
      (‖z‖ ^ 2)⁻¹ * (C * angularMomentConst d s * ‖z‖) := by
    field_simp [hz₀.ne']
  rwa [he] at h₀

end KineticTheory.Boltzmann.AMUXY.JFA
