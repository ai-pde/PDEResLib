import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Kernel
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Collision.LocalDyadic
import PDEResearchLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundLaplacianSchwartz

/-! # The trilinear bound for the local kinetic factor -/

open MeasureTheory PDEResLib Besov.Cutoff
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3

/-- Proposition 2.1 in the full range `s - 1 ≤ m ≤ s`.
The radial low block is a valid relative-velocity cutoff in the paper's decomposition. -/
theorem exists_enorm_localCollision_le {K : CollisionKernel 3} {s γ m : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hm₀ : s - 1 ≤ m) (hm₁ : m ≤ s) :
    ∃ (B : ℝ≥0∞) (χ : Besov.Cutoff V) (φ : ℝ → ℝ), B ≠ ⊤ ∧ Measurable φ ∧
      (∀ z : V, φ ‖z‖ = ‖z‖ ^ γ * χ.block 0 z) ∧
      (∀ (A : V ≃ₗᵢ[ℝ] V) v, χ (A v) = χ v) ∧
      ∀ F G H : 𝓢(V, ℂ),
        (∀ v, (F v).im = 0) → (∀ v, (G v).im = 0) → (∀ v, (H v).im = 0) →
        ‖signedWeakCollision K φ (fun v => (F v).re) (fun v => (G v).re) H‖ₑ ≤
          B * eLpNorm F 2 volume *
            (‖(BesselPotentialSpace.ofSchwartz G : BesselPotentialSpace V ℂ (s + m) 2)‖ₑ *
             ‖(BesselPotentialSpace.ofSchwartz H : BesselPotentialSpace V ℂ (s - m) 2)‖ₑ) := by
  obtain ⟨C, hC⟩ := hK.exists_angular_tail_bound
  obtain ⟨ρ, hρ⟩ := CZLaplacianSchwartz.exists_isProfile
  obtain ⟨χ, hχ⟩ := Besov.Cutoff.exists_radial («V» := V) hρ
  have hγs : -(3 / 2 : ℝ) < γ + 2 * s := by
    have h' := (max_lt_iff.mp hγ).2
    linarith
  let r := min (γ + 2 * s + 3 / 2) (3 / 4)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have hpick :
      ∃ t R : ℝ, s ≤ t ∧ 0 < t ∧ t < 1 ∧ R ≤ γ + 2 * t + 3 / 2 ∧
        R < 1 ∧ 0 < R + (s + m) ∧ 2 * t - R ≤ 2 * s := by
    by_cases hs : 1 / 2 ≤ s
    · refine ⟨s, r, le_rfl, hK.s_pos, hK.s_lt_one, min_le_left _ _,
        (min_le_right _ _).trans_lt (by norm_num), ?_, by linarith⟩
      linarith
    · let q := min (γ + 5 / 2) 1
      let R := ((1 - 2 * s) + q) / 2
      have hq : 1 - 2 * s < q :=
        lt_min (by linarith) (by linarith [hK.s_pos])
      have hq₁ : q ≤ 1 := min_le_right _ _
      have hqγ : q ≤ γ + 5 / 2 := min_le_left _ _
      refine ⟨1 / 2, R, by linarith, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
      all_goals dsimp only [R]; linarith [hK.s_pos]
  obtain ⟨t, R, hst, ht₀, ht, hRb, hR, hRm, horder⟩ := hpick
  obtain ⟨B, hB, φ, hφ, hφeq, h⟩ :=
    exists_enorm_signedWeakCollision_local_le_of_rates
      hC hK.forward_supported hK.s_pos hK.s_lt_one hK.neg_three_lt_gamma hγs
      (r := r) le_rfl hr (hC.of_order_le hst) ht₀ ht (by linarith) hRb hR hRm horder
      (b := s - m) (by linarith) (by ring) χ hχ hρ
  exact ⟨B, χ, φ, hB, hφ, hφeq, hχ, h⟩

end KineticTheory.Boltzmann.AMUXY.ARMA
