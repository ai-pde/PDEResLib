import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.GaussianSpectrum.SourceRepresentation

/-! # Absorption in the splitting estimate for AMSY Theorem 1.2 -/

open Filter Set PDEResLib

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The growing velocity weight absorbs the polynomial energy error outside a ball.
A positive multiple of the same smooth cutoff used in (S2) absorbs it inside. -/
theorem exists_velocity_cutoff_absorption {γ c C : ℝ}
    (hγ : 0 < γ) (hc : 0 < c) :
    ∃ R : ℕ, ∃ M > (0 : ℝ),
      ∀ v : Vel 3, C ≤ c * bracket v ^ γ + M * Landau.cutoff R v := by
  let A := max 1 (C / c)
  obtain ⟨R, hR⟩ := exists_nat_ge (A ^ γ⁻¹)
  refine ⟨R, max 1 C, zero_lt_one.trans_le (le_max_left _ _), fun v => ?_⟩
  have hM : 0 ≤ max 1 C := zero_le_one.trans (le_max_left _ _)
  by_cases hv : ‖v‖ ≤ (R : ℝ) + 1
  · rw [cutoff_eq_one_of_le hv, mul_one]
    exact (le_max_right _ _).trans (le_add_of_nonneg_left
      (mul_nonneg hc.le (Real.rpow_nonneg (bracket_pos v).le _)))
  · have hAv : A ^ γ⁻¹ ≤ bracket v :=
      hR.trans (((le_add_of_nonneg_right zero_le_one).trans (le_of_not_ge hv)).trans
        (norm_le_bracket v))
    have hA : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
    have hP := Real.rpow_le_rpow (Real.rpow_nonneg hA _) hAv hγ.le
    rw [← Real.rpow_mul (zero_le_one.trans (le_max_left _ _)), inv_mul_cancel₀ hγ.ne',
      Real.rpow_one] at hP
    exact ((div_le_iff₀ hc).mp ((le_max_right 1 _).trans hP)).trans
      (by
        rw [mul_comm (bracket v ^ γ) c]
        exact le_add_of_nonneg_right (mul_nonneg hM (Landau.cutoff_nonneg _ _)))

/-- The time-weighted version of (E2) allows the error on the right of (E1)
to be absorbed as soon as the original solution stays in a small local ball. -/
theorem splitting_energy_absorption {E E₀ D G C σ A b : ℝ}
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hσ : 0 ≤ σ)
    (hGaussian : G ≤ A * D)
    (hSmall : C * σ * (1 + A) ≤ b / 2) (hEnergy : E + b * D ≤ E₀ + C * σ * (D + G)) :
    E + (b / 2) * D ≤ E₀ := by
  have h1 : C * σ * (D + G) ≤ (C * σ * (1 + A)) * D := by
    calc
      _ ≤ C * σ * (D + A * D) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hGaussian _) (mul_nonneg hC hσ)
      _ = _ := by ring
  have h2 := mul_le_mul_of_nonneg_right hSmall hD
  linarith

/-- The finite-horizon form of (E1) closes using the local bound on the
full solution and (E2). The same estimate controls the weighted supremum
and the integrated dissipation, including for zero initial energy. -/
theorem splitting_energy_sup_and_integral_le
    {E₀ D G C ρ A b : ℝ} {E : ℝ → ℝ} {endTime : ℝ}
    (hE₀ : 0 ≤ E₀) (hD : 0 ≤ D) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hb : 0 < b)
    (hG : G ≤ A * D) (hsmall : C * ρ * (1 + A) ≤ b / 2)
    (hEnd : 0 ≤ E endTime)
    (hEnergy : E endTime + b * D ≤ E₀ + C * ρ * (D + G))
    (hSup : ∀ t ∈ Ioo 0 endTime, E t ≤ E₀ + C * ρ * (D + G)) :
    D ≤ 2 / b * E₀ ∧ ∀ t ∈ Ioo 0 endTime, E t ≤ 2 * E₀ := by
  have hs := splitting_energy_absorption hD hC hρ hG hsmall hEnergy
  have hD' : b / 2 * D ≤ E₀ := (le_add_of_nonneg_left hEnd).trans hs
  have hR : C * ρ * (D + G) ≤ b / 2 * D := by
    have hh := mul_le_mul_of_nonneg_left (add_le_add (le_refl D) hG) (mul_nonneg hC hρ)
    refine hh.trans ?_
    calc
      _ = (C * ρ * (1 + A)) * D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hD
  refine ⟨?_, fun t ht => (hSup t ht).trans ?_⟩
  · calc
      D ≤ E₀ / (b / 2) := (le_div_iff₀ (show 0 < b / 2 by positivity)).2
        ((mul_comm D (b / 2)).le.trans hD')
      _ = 2 / b * E₀ := by field_simp
  · linarith only [hR.trans hD']

end KineticTheory.Boltzmann.AMSY
