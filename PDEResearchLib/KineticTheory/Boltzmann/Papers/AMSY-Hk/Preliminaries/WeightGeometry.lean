import PDEResearchLib.KineticTheory.Boltzmann.CollisionGeometry.Geometry
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket

/-! # The angular decomposition of the post-collisional velocity weight -/

open PDEResLib
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {d : ℕ}

/-- The relative velocity is bounded by the product of the two velocity weights. -/
theorem norm_sub_le_bracket_mul (v w : Vel d) : ‖v - w‖ ≤ bracket v * bracket w := by
  apply le_of_sq_le_sq _ (mul_nonneg (bracket_pos v).le (bracket_pos w).le)
  rw [mul_pow, bracket_sq, bracket_sq]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v w) 2
  nlinarith [sq_nonneg (‖v‖ * ‖w‖ - 1)]

/-- Component of the first particle's displacement perpendicular to the incoming relative
velocity. In AMSY (2.2) this is `cos (θ/2) sin (θ/2) |v - v⋆| ω`. -/
def tangentialDisplacement (v w σ : Vel d) : Vel d :=
  (postVel v w σ - v) + (Real.sin (deviationAngle (v - w) σ / 2) ^ 2) • (v - w)

/-- If `‖σ‖ = 1`, then `Real.sin (deviationAngle z σ / 2) ^ 2` equals `(1 - ⟪z, σ⟫ / ‖z‖) / 2`. -/
private theorem sin_half_deviation_sq (z σ : Vel d) (hσ : ‖σ‖ = 1) :
    Real.sin (deviationAngle z σ / 2) ^ 2 =
      (1 - ⟪z, σ⟫ / ‖z‖) / 2 := by
  have hc := abs_le.mp (abs_inner_div_norm_le_one z hσ)
  rw [Real.sin_sq_eq_half_sub, show 2 * (deviationAngle z σ / 2) = deviationAngle z σ by ring]
  unfold deviationAngle
  rw [Real.cos_arccos hc.1 hc.2]
  ring

/-- The tangential term has the same inner product with either incoming velocity. This is
the orthogonality used to switch from `v · ω` to `v⋆ · ω` in AMSY Remark 2.1. -/
theorem inner_tangentialDisplacement (v w σ : Vel d) (hσ : ‖σ‖ = 1) :
    ⟪v - w, tangentialDisplacement v w σ⟫ = 0 := by
  let z := v - w
  have hdiv : ‖z‖ * (⟪z, σ⟫ / ‖z‖) = ⟪z, σ⟫ := by
    by_cases hz : z = 0
    · simp [hz]
    · field_simp [norm_ne_zero_iff.mpr hz]
  rw [tangentialDisplacement, postVel_sub_self, inner_add_right, real_inner_smul_right,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    sin_half_deviation_sq _ _ hσ]
  change 1 / 2 * (‖z‖ * ⟪z, σ⟫ - ‖z‖ ^ 2) +
    ((1 - ⟪z, σ⟫ / ‖z‖) / 2) * ‖z‖ ^ 2 = 0
  linear_combination -(‖z‖ / 2) * hdiv

/-- AMSY (2.2), with the perpendicular displacement in place of a normalized azimuthal
direction. This formulation includes the degenerate angles and zero relative velocity. -/
theorem bracket_sq_postVel (v w σ : Vel d) (hσ : ‖σ‖ = 1) :
    bracket (postVel v w σ) ^ 2 =
      bracket v ^ 2 * Real.cos (deviationAngle (v - w) σ / 2) ^ 2 +
      bracket w ^ 2 * Real.sin (deviationAngle (v - w) σ / 2) ^ 2 +
      2 * ⟪v, tangentialDisplacement v w σ⟫ := by
  let θ := deviationAngle (v - w) σ
  let t := Real.sin (θ / 2) ^ 2
  let p := postVel v w σ
  have hp : ‖p - v‖ ^ 2 = ‖v - w‖ ^ 2 * t := by
    rw [show p - v = postVel v w σ - v from rfl, postVel_sub_self_eq_neg, norm_neg,
      norm_postVelStar_zero_sq_eq _ hσ]
    dsimp only [t, θ]
    rw [sin_half_deviation_sq _ _ hσ]
    ring
  have hpv : ‖p‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v, p - v⟫ + ‖p - v‖ ^ 2 := by
    rw [← norm_add_sq_real, add_sub_cancel]
  have hc : Real.cos (θ / 2) ^ 2 = 1 - t := by
    dsimp only [t]
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hb (u : Vel d) : bracket u ^ 2 = 1 + ‖u‖ ^ 2 := by
    unfold bracket
    exact Real.sq_sqrt (by positivity)
  simp only [hb]
  change 1 + ‖p‖ ^ 2 = (1 + ‖v‖ ^ 2) * Real.cos (θ / 2) ^ 2 +
    (1 + ‖w‖ ^ 2) * t + 2 * ⟪v, tangentialDisplacement v w σ⟫
  rw [hpv, hp, hc, norm_sub_sq_real]
  change _ = (1 + ‖v‖ ^ 2) * (1 - t) + (1 + ‖w‖ ^ 2) * t +
    2 * ⟪v, p - v + t • (v - w)⟫
  simp only [inner_add_right, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
  ring

/-- The angular displacement factor in AMSY Appendix B. -/
theorem norm_postVel_sub_eq_mul_sin_half (v w σ : Vel d) (hσ : ‖σ‖ = 1) :
    ‖postVel v w σ - v‖ = ‖v - w‖ * Real.sin (deviationAngle (v - w) σ / 2) := by
  have hθ₀ : 0 ≤ deviationAngle (v - w) σ := Real.arccos_nonneg _
  have hθπ : deviationAngle (v - w) σ ≤ Real.pi := Real.arccos_le_pi _
  have hs : 0 ≤ Real.sin (deviationAngle (v - w) σ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hs)).mp
  rw [postVel_sub_self_eq_neg, norm_neg, norm_postVelStar_zero_sq_eq _ hσ,
    mul_pow, sin_half_deviation_sq _ _ hσ]
  ring

/-- The size of the tangential displacement, including at the degenerate angles. -/
theorem norm_tangentialDisplacement_eq (v w σ : Vel d) (hσ : ‖σ‖ = 1) :
    let θ := deviationAngle (v - w) σ
    ‖tangentialDisplacement v w σ‖ =
      ‖v - w‖ * Real.sin (θ / 2) * Real.cos (θ / 2) := by
  intro θ
  let y := tangentialDisplacement v w σ
  let a := Real.sin (θ / 2)
  let b := Real.cos (θ / 2)
  have hθ₀ : 0 ≤ θ := Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
  have ha : 0 ≤ a :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hb : 0 ≤ b := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have hδ : postVel v w σ - v = y - (a ^ 2) • (v - w) := by
    unfold y tangentialDisplacement a θ
    abel
  have horth : ⟪y, v - w⟫ = 0 := by
    rw [real_inner_comm]
    exact inner_tangentialDisplacement v w σ hσ
  have hsq : (‖v - w‖ * a) ^ 2 = ‖y‖ ^ 2 + a ^ 4 * ‖v - w‖ ^ 2 := by
    rw [← norm_postVel_sub_eq_mul_sin_half v w σ hσ, hδ, norm_sub_sq_real, real_inner_smul_right,
      horth, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    ring
  have htrig : a ^ 2 + b ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  change ‖y‖ = ‖v - w‖ * a * b
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    ‖y‖ ^ 2 = (‖v - w‖ * a) ^ 2 - a ^ 4 * ‖v - w‖ ^ 2 := by linarith
    _ = ‖v - w‖ ^ 2 * a ^ 2 * (1 - a ^ 2) := by ring
    _ = (‖v - w‖ * a * b) ^ 2 := by
      rw [show 1 - a ^ 2 = b ^ 2 by linarith]
      ring

/-- The first-order term is bounded by the product of the two bracket weights
with their respective half-angle factors. -/
theorem abs_twice_inner_tangentialDisplacement_le (v w σ : Vel d) (hσ : ‖σ‖ = 1) :
    let θ := deviationAngle (v - w) σ
    |2 * ⟪v, tangentialDisplacement v w σ⟫| ≤
      4 * (bracket v * Real.cos (θ / 2)) * (bracket w * Real.sin (θ / 2)) := by
  intro θ
  let y := tangentialDisplacement v w σ
  let a := Real.sin (θ / 2)
  let b := Real.cos (θ / 2)
  have hθ₀ : 0 ≤ θ := Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
  have ha : 0 ≤ a :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hb : 0 ≤ b := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have he : ⟪v, y⟫ = ⟪w, y⟫ := by
    have h := inner_tangentialDisplacement v w σ hσ
    rw [inner_sub_left] at h
    exact sub_eq_zero.mp h
  have hmin : |⟪v, y⟫| ≤ min ‖v‖ ‖w‖ * ‖y‖ := by
    rw [min_mul_of_nonneg _ _ (norm_nonneg y)]
    exact le_min (abs_real_inner_le_norm v y) (he.symm ▸ abs_real_inner_le_norm w y)
  have hm : min ‖v‖ ‖w‖ * ‖v - w‖ ≤ 2 * bracket v * bracket w := by
    have hnorm : min ‖v‖ ‖w‖ * (‖v‖ + ‖w‖) ≤ 2 * ‖v‖ * ‖w‖ := by
      rcases le_total ‖v‖ ‖w‖ with h | h
      · rw [min_eq_left h]
        nlinarith [mul_nonneg (norm_nonneg v) (sub_nonneg.mpr h)]
      · rw [min_eq_right h]
        nlinarith [mul_nonneg (norm_nonneg w) (sub_nonneg.mpr h)]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _)
      (le_min (norm_nonneg _) (norm_nonneg _))).trans (hnorm.trans ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_le_bracket v) (by norm_num))
      (norm_le_bracket w) (norm_nonneg _) (mul_nonneg (by norm_num) (bracket_pos v).le)
  rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  change 2 * |⟪v, y⟫| ≤ 4 * (bracket v * b) * (bracket w * a)
  refine (mul_le_mul_of_nonneg_left hmin (by norm_num)).trans ?_
  rw [show ‖y‖ = ‖v - w‖ * a * b from norm_tangentialDisplacement_eq v w σ hσ]
  calc
    _ = 2 * ((min ‖v‖ ‖w‖ * ‖v - w‖) * (a * b)) := by ring
    _ ≤ 2 * ((2 * bracket v * bracket w) * (a * b)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (mul_nonneg ha hb)) (by norm_num)
    _ = _ := by ring

end KineticTheory.Boltzmann.AMSY
