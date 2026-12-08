import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Bootstrap.EnergyClosure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianDecay
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.FormOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.SourceRepresentation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedGap
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.PhaseMacroProjection
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedMacroProjection

/-! # Absorption in the splitting estimate for AMSY Theorem 1.2 -/

open Filter Set PDEResLib

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The continuous bootstrap in Step F of the splitting plan, including
zero initial energy. -/
theorem energy_le_two_initial_of_cubic_bound {T E₀ C η : ℝ} {E : ℝ → ℝ}
    (hT : 0 ≤ T) (hη : 0 < η) (hC : 0 ≤ C) (hsmall : C * Real.sqrt η ≤ 1 / 2)
    (h₀ : E 0 ≤ E₀) (hE₀₀ : 0 ≤ E₀) (hE₀ : 2 * E₀ < η)
    (hcont : ContinuousOn E (Icc 0 T))
    (hbound : ∀ t ∈ Icc 0 T, E t ≤ E₀ + C * E t * Real.sqrt (E t)) :
    ∀ t ∈ Icc 0 T, E t ≤ 2 * E₀ := by
  have hthreshold (t : ℝ) (ht : t ∈ Icc 0 T) (hE : E t ≤ η) : E t ≤ 2 * E₀ := by
    by_cases hn : 0 ≤ E t
    · have hB := Real.sqrt_le_sqrt hE
      have hK := (mul_le_mul_of_nonneg_left hB hC).trans hsmall
      have h := mul_le_mul_of_nonneg_right hK hn
      nlinarith only [h, hbound t ht]
    · have hzero : Real.sqrt (E t) = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hn)
      have hN := hbound t ht
      rw [hzero, mul_zero, add_zero] at hN
      exact hN.trans (by linarith)
  intro t ht
  by_cases he : E t ≤ η
  · exact hthreshold t ht he
  have hstart : E 0 ≤ η := by linarith
  obtain ⟨u, hu, hEq⟩ := intermediate_value_Icc ht.1
    (hcont.mono (Icc_subset_Icc_right ht.2)) ⟨hstart, le_of_not_ge he⟩
  have hB := hthreshold u ⟨hu.1, hu.2.trans ht.2⟩ hEq.le
  linarith

/-- For the partner term of Proposition 3.2, the extra weight on the
background can be taken from its dissipation. The lower norm of the
polynomial summand supplies the small factor in the bootstrap. -/
theorem splitting_weighted_partner_le {E D₁ D₂ D C A : ℝ}
    (hE : 0 ≤ E) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hA : 0 ≤ A) (hsplit : D ≤ 2 * D₁ + 2 * A * D₂) :
    C * Real.sqrt E * Real.sqrt D * Real.sqrt D₁ ≤
      (3 / 2 * C) * Real.sqrt E * D₁ + (A * C) * Real.sqrt E * D₂ := by
  have hp : Real.sqrt D * Real.sqrt D₁ ≤ (D + D₁) / 2 := by
    nlinarith [sq_nonneg (Real.sqrt D - Real.sqrt D₁), Real.sq_sqrt hD, Real.sq_sqrt hD₁]
  have hK := hp.trans (show (D + D₁) / 2 ≤ (3 / 2) * D₁ + A * D₂ by linarith)
  calc
    _ = (C * Real.sqrt E) * (Real.sqrt D * Real.sqrt D₁) := by ring
    _ ≤ (C * Real.sqrt E) * ((3 / 2) * D₁ + A * D₂) :=
      mul_le_mul_of_nonneg_left hK (mul_nonneg hC (Real.sqrt_nonneg _))
    _ = _ := by ring

end KineticTheory.Boltzmann.AMSY
