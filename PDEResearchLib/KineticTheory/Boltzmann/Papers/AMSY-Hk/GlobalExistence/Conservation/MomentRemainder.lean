import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Conservation.MomentDerivatives

/-! # A uniform angular majorant for the localized hydrodynamic tests -/

open Metric Set PDEResLib
open scoped NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- If `φ` is differentiable and `fderiv ℝ φ` is Lipschitz with constant `L`, then the norm of `φ
y - φ x - fderiv ℝ φ x (y - x)` is bounded above by `(L : ℝ) * ‖y - x‖ ^ 2`. -/
private theorem norm_sub_sub_fderiv_le {φ : V → ℂ} (hφ : Differentiable ℝ φ)
    {L : ℝ≥0} (hL : LipschitzWith L (fderiv ℝ φ)) (x y : V) :
    ‖φ y - φ x - fderiv ℝ φ x (y - x)‖ ≤ (L : ℝ) * ‖y - x‖ ^ 2 := by
  have h := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => φ z - fderiv ℝ φ x z)
    (f' := fun z => fderiv ℝ φ z - fderiv ℝ φ x)
    (fun z _ => ((hφ z).hasFDerivAt.sub (fderiv ℝ φ x).hasFDerivAt).hasFDerivWithinAt)
    (fun z hz => by
      have h := hL.dist_le_mul z x
      rw [dist_eq_norm, dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) L.property))
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have he : φ y - φ x - fderiv ℝ φ x (y - x) =
      φ y - fderiv ℝ φ x y - (φ x - fderiv ℝ φ x x) := by
    rw [map_sub]
    abel
  rw [he, pow_two, ← mul_assoc]
  exact h

/-- With first derivative bounded at the origin and second derivative bounded
uniformly, the angular remainder has a majorant that grows only linearly
in the incoming velocity and quadratically in the collision displacement. -/
theorem norm_angularRemainder_le_of_lipschitz_fderiv
    (K : CollisionKernel 3) {φ : V → ℂ} (hφ : Differentiable ℝ φ)
    {L : ℝ≥0} (hL : LipschitzWith L (fderiv ℝ φ)) {M : ℝ}
    (hM : ‖fderiv ℝ φ 0‖ ≤ M) (v w : V) (σ : sphere (0 : V) 1) :
    ‖angularRemainder K φ v w σ‖ ≤ K.B (v - w) σ *
      (M + (L : ℝ) * ‖v‖ + L) * ‖postVel v w σ - v‖ ^ 2 := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  have hv : ‖fderiv ℝ φ v‖ ≤ M + (L : ℝ) * ‖v‖ := by
    have hd := hL.dist_le_mul v 0
    rw [dist_eq_norm, dist_zero_right] at hd
    have he : fderiv ℝ φ v = (fderiv ℝ φ v - fderiv ℝ φ 0) + fderiv ℝ φ 0 := by abel
    exact (congrArg norm he).le.trans ((norm_add_le _ _).trans
      ((add_le_add hd hM).trans_eq (add_comm _ _)))
  let y := postVel v w σ
  let q := ‖y - v‖
  have hC : 0 ≤ M + (L : ℝ) * ‖v‖ := add_nonneg hM₀ (by positivity)
  unfold angularRemainder
  rw [norm_smul, Real.norm_of_nonneg (K.B_nonneg _ _), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (K.B_nonneg _ _)
  change ‖φ y - φ v - (if q ≤ 1 then fderiv ℝ φ v (y - v) else 0)‖ ≤ _
  by_cases hq : q ≤ 1
  · rw [if_pos hq]
    exact (norm_sub_sub_fderiv_le hφ hL v y).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (sq_nonneg _))
  · rw [if_neg hq, sub_zero]
    have he : φ y - φ v =
        (φ y - φ v - fderiv ℝ φ v (y - v)) + fderiv ℝ φ v (y - v) := by abel
    have hqq : q ≤ q ^ 2 := by nlinarith [lt_of_not_ge hq]
    calc
      _ ≤ ‖φ y - φ v - fderiv ℝ φ v (y - v)‖ + ‖fderiv ℝ φ v (y - v)‖ :=
        (congrArg norm he).le.trans (norm_add_le _ _)
      _ ≤ (L : ℝ) * q ^ 2 + (M + (L : ℝ) * ‖v‖) * q ^ 2 :=
        add_le_add (norm_sub_sub_fderiv_le hφ hL v y)
          (((fderiv ℝ φ v).le_opNorm _).trans
            ((mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans
              (mul_le_mul_of_nonneg_left hqq hC)))
      _ = _ := by ring

end KineticTheory.Boltzmann.AMSY
