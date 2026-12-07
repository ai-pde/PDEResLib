import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.WeightGeometry
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Products.MultiplicationCommutator

/-! # The weight transfer error in AMSY Lemma B.2 -/

open PDEResLib
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {d : ℕ}

/-- If `‖z‖ ≤ 2 * (‖x‖ + ‖w‖)`, then the velocity bracket of `z` is bounded above by `5 * bracket
w * bracket x`. -/
private theorem bracket_relative_le_mul_of_norm_le {z x w : Vel d}
    (h : ‖z‖ ≤ 2 * (‖x‖ + ‖w‖)) :
    bracket z ≤ 5 * bracket w * bracket x := by
  have hx : bracket x ≤ bracket w * bracket x :=
    le_mul_of_one_le_left (bracket_pos x).le (one_le_bracket w)
  have hw : bracket w ≤ bracket w * bracket x :=
    le_mul_of_one_le_right (bracket_pos w).le (one_le_bracket x)
  have h₁ : 1 ≤ bracket w * bracket x := (one_le_bracket w).trans hw
  linarith [bracket_le_one_add z, norm_le_bracket x, norm_le_bracket w]

/-- Forward support gives the bracket comparison needed for moving the kinetic power
onto the outgoing test velocity in Appendix B. -/
theorem bracket_relative_le_mul_postVel {v w σ : Vel d} (hσ : ‖σ‖ = 1)
    (hfwd : 0 ≤ ⟪v - w, σ⟫) :
    bracket (v - w) ≤ 5 * bracket w * bracket (postVel v w σ) := by
  have h := half_norm_le_norm_postVel_zero hσ hfwd
  rw [← postVel_sub] at h
  exact bracket_relative_le_mul_of_norm_le (by
    linarith [norm_sub_le (postVel v w σ) w])

/-- The weight commutator in the proof of AMSY Lemma B.2. For (0 ≤ a ≤ 1),
the background velocity costs only one bracket before squaring. -/
theorem abs_bracket_rpow_postVel_sub_le_sin_half {v w σ : Vel d} (hσ : ‖σ‖ = 1)
    (hfwd : 0 ≤ ⟪v - w, σ⟫) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    |bracket (postVel v w σ) ^ a - bracket v ^ a| ≤
      5 * a * bracket v ^ a * bracket w * Real.sin (deviationAngle (v - w) σ / 2) := by
  let z := v - w
  let p := postVel v w σ
  let τ := Real.sin (deviationAngle z σ / 2)
  have hR : 0 < 5 * bracket w := mul_pos (by norm_num) (bracket_pos _)
  have hRpow : 0 ≤ (5 * bracket w) ^ (1 - a) := Real.rpow_nonneg hR.le _
  have hθ₀ : 0 ≤ deviationAngle z σ := Real.arccos_nonneg _
  have hθπ : deviationAngle z σ ≤ Real.pi := Real.arccos_le_pi _
  have hτ : 0 ≤ τ := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith) (by linarith [Real.pi_pos])
  have hv : bracket z ≤ 5 * bracket w * bracket v :=
    bracket_relative_le_mul_of_norm_le (by
      dsimp [z]
      linarith [norm_sub_le v w, norm_nonneg v, norm_nonneg w])
  have hp : bracket z ≤ 5 * bracket w * bracket p := bracket_relative_le_mul_postVel hσ hfwd
  have hpow (x : Vel d) (hx : bracket z ≤ 5 * bracket w * bracket x) :
      bracket x ^ (a - 1) ≤ (5 * bracket w) ^ (1 - a) * bracket z ^ (a - 1) := by
    have h0 : 0 < 5 * bracket w := mul_pos (by norm_num) (bracket_pos _)
    have h1 := Real.rpow_le_rpow_of_nonpos (bracket_pos z) hx (sub_nonpos.mpr ha')
    rw [Real.mul_rpow h0.le (bracket_pos x).le] at h1
    have he : -(a - 1) = 1 - a := by ring
    have hpp : 0 < (5 * bracket w) ^ (a - 1) := Real.rpow_pos_of_pos h0 _
    rw [show (5 * bracket w) ^ (1 - a) = ((5 * bracket w) ^ (a - 1))⁻¹ by
      rw [← he, Real.rpow_neg h0.le]]
    rw [inv_mul_eq_div, le_div_iff₀ hpp]
    simpa only [mul_comm (bracket x ^ (a - 1))] using h1
  have hd : |bracket p - bracket v| ≤ ‖p - v‖ := by
    rw [abs_sub_le_iff]
    exact ⟨by linarith [bracket_le_add_norm_sub p v],
      by linarith [bracket_le_add_norm_sub v p, norm_sub_rev v p]⟩
  have hz : ‖z‖ * bracket z ^ (a - 1) ≤ bracket z ^ a := by
    refine (mul_le_mul_of_nonneg_right (norm_le_bracket z) (bracket_rpow_nonneg _ _)).trans_eq ?_
    conv_lhs => arg 1; rw [← Real.rpow_one (bracket z)]
    rw [← Real.rpow_add (bracket_pos z)]
    congr 1
    ring
  have hwv : bracket z ≤ 5 * bracket w * bracket v := hv
  calc
    _ ≤ a * max (bracket p ^ (a - 1)) (bracket v ^ (a - 1)) * |bracket p - bracket v| := by
      simpa only [abs_of_nonneg ha] using abs_rpow_sub_rpow_le (bracket_pos p) (bracket_pos v) a
    _ ≤ a * ((5 * bracket w) ^ (1 - a) * bracket z ^ (a - 1)) * ‖p - v‖ := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (max_le (hpow p hp) (hpow v hv)) ha)
        hd (abs_nonneg _) (mul_nonneg ha (mul_nonneg hRpow (bracket_rpow_nonneg _ _)))
    _ = a * (5 * bracket w) ^ (1 - a) * τ * (‖z‖ * bracket z ^ (a - 1)) := by
      rw [show ‖p - v‖ = ‖z‖ * τ from norm_postVel_sub_eq_mul_sin_half v w σ hσ]
      ring
    _ ≤ a * (5 * bracket w) ^ (1 - a) * τ * bracket z ^ a :=
      mul_le_mul_of_nonneg_left hz (mul_nonneg (mul_nonneg ha hRpow) hτ)
    _ ≤ a * (5 * bracket w) ^ (1 - a) * τ * (5 * bracket w * bracket v) ^ a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (bracket_pos z).le hwv ha)
        (mul_nonneg (mul_nonneg ha hRpow) hτ)
    _ = _ := by
      rw [Real.mul_rpow hR.le (bracket_pos v).le]
      calc
        _ = a * τ * bracket v ^ a * ((5 * bracket w) ^ (1 - a) * (5 * bracket w) ^ a) := by ring
        _ = _ := by
          rw [← Real.rpow_add hR, sub_add_cancel, Real.rpow_one]
          ring

end KineticTheory.Boltzmann.AMSY
