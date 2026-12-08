import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.RadialDensity
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestEnergy

/-! # Local relative powers in the collision cancellation estimate -/

open MeasureTheory Metric PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

local notation "V" => Vel 3

/-- The first case of Lemma 2.6, (2.8), for measurable velocity functions.
The parameter `γ` corresponds to `-λ` in the paper. -/
theorem exists_lintegral_local_relative_power_mul_sq_le_l2 {γ : ℝ} (hγ : -(3 / 2 : ℝ) < γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g : V → ℝ}, Measurable f → Measurable g →
      (∫⁻ u : V, ‖f u‖ₑ * ∫⁻ v in closedBall u 1, ‖v - u‖ₑ ^ γ * ‖g v‖ₑ ^ 2) ≤
        C * eLpNorm f 2 volume * (eLpNorm g 2 volume) ^ 2 := by
  let C := (∫⁻ z in ball (0 : V) 2, ‖z‖ₑ ^ (2 * γ)) ^ (1 / 2 : ℝ)
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (lintegral_ball_norm_rpow_lt_top (volume : Measure V) (by
      simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat]
      linarith)).ne
  refine ⟨C, hC, fun {f g} hf hg => ?_⟩
  rw [eLpNorm_two_sq]
  exact JFA.lintegral_localRadial_mul_partner_le γ hf (hg.enorm.pow_const 2)

/-- The singular case of Lemma 2.6 on the Schwartz test core.
The global Riesz-potential bound also controls the restriction to relative speeds at most one. -/
theorem exists_lintegral_local_relative_power_mul_sq_le_sobolev {γ : ℝ}
    (hγ : -3 < γ) (hγ' : γ < -(3 / 2 : ℝ)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : V → ℝ}, Measurable f → ∀ g : 𝓢(V, ℝ),
      (∫⁻ u : V, ‖f u‖ₑ * ∫⁻ v in closedBall u 1, ‖v - u‖ₑ ^ γ * ‖g v‖ₑ ^ 2) ≤
        C * eLpNorm f 2 volume *
          ‖(BesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM) :
            BesselPotentialSpace V ℂ (-γ / 2 - 3 / 4) 2)‖ₑ ^ 2 := by
  obtain ⟨C, hC, h⟩ := JFA.exists_lintegral_relative_power_test_sq_le hγ hγ'
  refine ⟨C, hC, fun {f} hf g => ?_⟩
  have hmeas : Measurable (fun p : V × V => ‖f p.1‖ₑ *
      (‖p.2 - p.1‖ₑ ^ γ * ‖g p.2‖ₑ ^ 2)) :=
    (hf.enorm.comp measurable_fst).mul (((measurable_snd.sub measurable_fst).enorm.pow_const _).mul
      ((g.continuous.measurable.enorm.pow_const 2).comp measurable_snd))
  calc
    _ ≤ ∫⁻ u : V, ‖f u‖ₑ * ∫⁻ v : V, ‖v - u‖ₑ ^ γ * ‖g v‖ₑ ^ 2 :=
      lintegral_mono fun u => mul_le_mul_right
        (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)) _
    _ = ∫⁻ v : V, ‖g v‖ₑ ^ 2 * ∫⁻ u : V, ‖v - u‖ₑ ^ γ * ‖f u‖ₑ := by
      calc
        _ = ∫⁻ u : V, ∫⁻ v : V, ‖f u‖ₑ * (‖v - u‖ₑ ^ γ * ‖g v‖ₑ ^ 2) := by
          apply lintegral_congr
          intro u
          exact (lintegral_const_mul' _ _ enorm_ne_top).symm
        _ = ∫⁻ v : V, ∫⁻ u : V, ‖g v‖ₑ ^ 2 * (‖v - u‖ₑ ^ γ * ‖f u‖ₑ) := by
          rw [lintegral_lintegral_swap hmeas.aemeasurable]
          exact lintegral_congr fun v => lintegral_congr fun u => by ac_rfl
        _ = _ := by
          apply lintegral_congr
          intro v
          exact lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top)
    _ ≤ _ := h hf g

end KineticTheory.Boltzmann.AMUXY.ARMA
