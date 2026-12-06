import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.WeightGeometry
import PDEResearchLib.KineticTheory.Boltzmann.CollisionGeometry.FirstOrderTerms

/-! # The first-order angular term in AMSY Proposition 3.1 -/

open MeasureTheory Metric PDEResLib
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {d : ℕ}

/-- Resolve the incoming tangential displacement into the outgoing
relative velocity and the odd displacement used in (3.8)–(3.10). -/
theorem tangentialDisplacement_eq_outgoing_sub (v w σ : Vel d) :
    let θ := deviationAngle (v - w) σ
    tangentialDisplacement v w σ =
      (Real.sin (θ / 2) ^ 2) • (postVel v w σ - w) +
        (Real.cos (θ / 2) ^ 2) • (postVel v w σ - v) := by
  intro θ
  have h : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := by
    linarith only [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [h, sub_smul, one_smul]
  unfold tangentialDisplacement
  module

/-- The azimuthal term with both velocity factors evaluated at the outgoing
velocity has zero integral at fixed partner velocity. The radial and angular
coefficient may already include a positive angular truncation. -/
theorem integral_outgoing_displacement_eq_zero (w : Vel d) (A : ℝ → ℝ → ℝ)
    (H : Vel d → ℝ) :
    let I (p : Vel d × sphere (0 : Vel d) 1) :=
      A ‖p.1 - w‖ (⟪p.1 - w, (p.2 : Vel d)⟫ / ‖p.1 - w‖) *
        ⟪w, postVel p.1 w p.2 - p.1⟫ * H (postVel p.1 w p.2)
    Integrable I (volume.prod (sphereMeasure d)) →
      ∫ p, I p ∂volume.prod (sphereMeasure d) = 0 := by
  intro I hI
  let F (v : Vel d) (r t : ℝ) (y : Vel d) := -A r t * ⟪w, y⟫ * H v
  have hOdd (v : Vel d) (r t : ℝ) (y : Vel d) : F v r t (-y) = -F v r t y := by
    simp only [F, inner_neg_right]
    ring
  have hIeq (p : Vel d × sphere (0 : Vel d) 1) :
      F (postVel p.1 w p.2) ‖p.1 - w‖ (⟪p.1 - w, (p.2 : Vel d)⟫ / ‖p.1 - w‖)
        (p.1 - postVel p.1 w p.2) = I p := by
    simp only [F, I, inner_sub_right]
    ring
  have h := integral_prod_eq_zero_of_odd w hOdd
    (hI.congr (ae_of_all _ fun p => (hIeq p).symm))
  simpa only [hIeq] using h

/-- After angular cutoff, the odd term can be written with a first
difference of the weighted incoming test, as in (3.10). -/
theorem integral_displacement_eq_integral_difference (w : Vel d)
    (A : ℝ → ℝ → ℝ) (G H : Vel d → ℝ) :
    let I (p : Vel d × sphere (0 : Vel d) 1) :=
      A ‖p.1 - w‖ (⟪p.1 - w, (p.2 : Vel d)⟫ / ‖p.1 - w‖) *
        ⟪w, postVel p.1 w p.2 - p.1⟫ * H (postVel p.1 w p.2)
    Integrable (fun p => I p * G p.1) (volume.prod (sphereMeasure d)) →
    Integrable (fun p => I p * G (postVel p.1 w p.2)) (volume.prod (sphereMeasure d)) →
      (∫ p, I p * G p.1 ∂volume.prod (sphereMeasure d)) =
        ∫ p, I p * (G p.1 - G (postVel p.1 w p.2)) ∂volume.prod (sphereMeasure d) := by
  intro I hIn hOut
  have he (p : Vel d × sphere (0 : Vel d) 1) :
      I p * G (postVel p.1 w p.2) =
        A ‖p.1 - w‖ (⟪p.1 - w, (p.2 : Vel d)⟫ / ‖p.1 - w‖) *
          ⟪w, postVel p.1 w p.2 - p.1⟫ * (H (postVel p.1 w p.2) * G (postVel p.1 w p.2)) := by
    simp only [I, mul_assoc]
  have hz := integral_outgoing_displacement_eq_zero w A (fun v => H v * G v)
    (hOut.congr (ae_of_all _ he))
  simp_rw [mul_sub]
  rw [integral_sub hIn hOut, integral_congr_ae (ae_of_all _ he), hz, sub_zero]

end KineticTheory.Boltzmann.AMSY
