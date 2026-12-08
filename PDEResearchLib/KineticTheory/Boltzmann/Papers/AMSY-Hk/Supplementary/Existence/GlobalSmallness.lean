import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.VelocityProfileNorms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedCutoffDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointCollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.FormOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.SpatialCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.SpatialCollisionJetExtension

/-! # The velocity moment required for Theorem 1.2 -/

open MeasureTheory PDEResLib
open scoped NNReal ENNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The small (Y_l) ball gives the uniform (L^1_{3+gamma+2s}) velocity
moment required by Proposition 3.2 in the proof of (E1). -/
theorem exists_splitting_moment_radius {s γ k ε : ℝ} {m₀ : ℝ≥0}
    (hε : 0 < ε) (hw : 3 / 2 + (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ)) :
    ∃ δ > (0 : ℝ), ∀ f : WeightedJet 0 m₀ k, ‖f‖ ≤ δ →
      ∀ᵐ x : Position ∂volume,
        (eLpNorm (fun v : Vel 3 => bracket v ^ (3 + γ + 2 * s) * f.perturbation x v) 1
          volume).toReal < ε := by
  obtain ⟨C, hC, hB⟩ := exists_ae_low_velocity_moment_le (m₀ := m₀) hw
  let δ := ε / (2 * (1 + C))
  have hd : 0 < 2 * (1 + C) := by linarith
  have hδ : 0 < δ := div_pos hε hd
  refine ⟨δ, hδ, fun f hf => (hB f).mono fun x hx => ?_⟩
  have hle : C * ‖f.val‖ ≤ (1 + C) * δ :=
    mul_le_mul (by linarith) hf (norm_nonneg _) (by linarith)
  have he : (1 + C) * δ = ε / 2 := by
    dsimp only [δ]
    field_simp
  rw [he] at hle
  exact hx.trans_lt (hle.trans_lt (by linarith))


/-- The order-zero trilinear bound for the viscous source of (S1) can
take its first input from the polynomial energy and place the extra
weight on the viscous test. These are the three weights of Proposition 2.2. -/
theorem exists_polynomialViscous_source_weights {s γ w : ℝ} {m₀ : ℝ≥0}
    (hs : 0 < s) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (h₀ : max (4 * s) 1 < (m₀ : ℝ)) (hw : 3 / 2 + (3 + γ + 2 * s) < w) :
    ∃ m : ℝ, 0 ≤ m ∧
      (max (m - γ / 2) 0 + γ + 2 * s) + 3 / 2 < w ∧
      γ / 2 + 2 * s + m ≤ w ∧ 2 * w + (γ / 2 - m) ≤ w + 3 * m₀ := by
  have h₁ := (le_max_right (4 * s) 1).trans_lt h₀
  have h₄ := (le_max_left (4 * s) 1).trans_lt h₀
  have hd : 0 < 3 * (m₀ : ℝ) - (γ + 2 * s + 3 / 2) := by
    by_cases h : s ≤ 1 / 4
    · linarith
    · linarith
  let ε : ℝ := min (1 / 2) ((3 * (m₀ : ℝ) - (γ + 2 * s + 3 / 2)) / 2)
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε₁ : ε ≤ 1 / 2 := min_le_left _ _
  have hε₂ : ε ≤ (3 * (m₀ : ℝ) - (γ + 2 * s + 3 / 2)) / 2 := min_le_right _ _
  let m := w - γ / 2 - 2 * s - 3 / 2 - ε
  have hmg : 0 ≤ m - γ / 2 := by dsimp only [m]; linarith
  refine ⟨m, by linarith, ?_, ?_, ?_⟩
  · rw [max_eq_left hmg]
    dsimp only [m]
    linarith
  · dsimp only [m]
    linarith
  · dsimp only [m]
    linarith

end KineticTheory.Boltzmann.AMSY
