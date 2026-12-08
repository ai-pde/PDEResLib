import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.CompactParticleRemainder
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.WeightedParticlePhase
/-! # The leading particle coercivity on weighted smooth phase fields -/
open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal ContDiff SchwartzMap
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "W" => weightedSchwartzCLM
/-- Use the compact velocity remainder from Part I and integrate it over
position. This retains a positive diagonal constant also for hard potentials. -/
theorem exists_phaseParticleDiagonal {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Phase → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      (1 / 20 : ℝ) * (sliceDissipation K (phaseBracketMul ℓ f)).toReal -
          C * (eLpNorm (phaseBracketMul ℓ f) 2 volume).toReal ^ 2 ≤
        -FixedCollisionInput.first.pairing K [] [] f (phaseBracketMul (2 * ℓ) f) := by
  obtain ⟨R, C, _, hC, hB⟩ := hK.exists_weightedParticleForm_coercive_compact ℓ
  refine ⟨C, hC, fun {f} hf hfc => ?_⟩
  let F := phaseBracketMul ℓ f
  let H := phaseBracketMul (2 * ℓ) f
  have hF := contDiff_phaseBracketMul ℓ hf
  have hFc := hasCompactSupport_phaseBracketMul ℓ hfc
  have hH := contDiff_phaseBracketMul (2 * ℓ) hf
  have hHc := hasCompactSupport_phaseBracketMul (2 * ℓ) hfc
  let P (x : V) := backgroundCollisionPairing K (maxwellianDerivative []) (maxwellianDerivative [])
    (fun v => f (x, v)) (fun v => H (x, v))
  have hP : Integrable P volume :=
    FixedCollisionInput.integrable_fixedPairingSlice hK .first [] [] hf hH hfc hHc
  have hF₂ := hF.continuous.memLp_of_hasCompactSupport hFc (p := 2) (μ := (volume : Measure Phase))
  obtain ⟨hD, D, hDfin, hDle⟩ := hK.exists_smoothSliceEnergy_le (hF.of_le (by simp)) hFc
  let G (x : V) := ∫⁻ v : V, ‖F (x, v)‖ₑ ^ (2 : ℕ)
  have hGfin (x : V) : G x ≠ ⊤ := by
    dsimp only [G]
    rw [← eLpNorm_two_sq]
    exact ENNReal.pow_ne_top ((smoothVelocitySlice F hF hFc x).memLp 2 volume).eLpNorm_ne_top
  have hpoint (x : V) :
      (1 / 20 : ℝ) * (nonIsotropicEnergy K (fun v => F (x, v))).toReal -
        C * (G x).toReal ≤ -P x := by
    let u := smoothVelocitySlice f hf hfc x
    have hU : (W ℓ u : V → ℝ) = fun v => F (x, v) :=
      funext fun v => weightedSchwartzCLM_apply ℓ u v
    have hT : (W (2 * ℓ) u : V → ℝ) = fun v => H (x, v) :=
      funext fun v => weightedSchwartzCLM_apply (2 * ℓ) u v
    have hLoc : (∫⁻ v in closedBall (0 : V) R, ENNReal.ofReal (u v ^ 2)) ≤ G x := by
      refine (setLIntegral_le_lintegral (closedBall (0 : V) R)
        (fun v => ENNReal.ofReal (u v ^ 2))).trans (lintegral_mono fun v => ?_)
      have hw : 1 ≤ bracket v ^ ℓ := by
        simpa only [Real.rpow_zero] using bracket_rpow_mono (ξ := v) hℓ
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← congrFun hU v,
        weightedSchwartzCLM_apply, norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.norm_eq_abs, mul_pow, sq_abs]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hw)
    have hW : (fun v => bracket v ^ ℓ * u v) = fun v => F (x, v) := by
      rw [← hU]
      exact (funext (weightedSchwartzCLM_apply ℓ u)).symm
    have hDiag := hB u.continuous.measurable
      (by rw [hW]; exact ne_top_of_le_ne_top hDfin (hDle x))
    have he : weightedParticleForm K ℓ u = -P x := by
      rw [hK.weightedParticleForm_eq_collisionForm,
        ← hK.backgroundCollisionPairing_nil_eq_collisionForm, hT]
      rfl
    rw [hW, he] at hDiag
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (hGfin x) hLoc)
      hC) _).trans hDiag
  have hDm := measurable_sliceEnergy K hF.continuous.measurable
  have hGm : Measurable G :=
    (hF.continuous.measurable.enorm.pow_const (2 : ℕ)).lintegral_prod_right'
  have hGInt : (∫⁻ x : V, G x) = eLpNorm F 2 volume ^ 2 := by
    rw [eLpNorm_two_sq]
    exact (lintegral_prod _ (hF.continuous.measurable.enorm.pow_const (2 : ℕ)).aemeasurable).symm
  have hi₁ := integrable_toReal_of_lintegral_ne_top hDm.aemeasurable hD
  have hi₂ := integrable_toReal_of_lintegral_ne_top hGm.aemeasurable
    (by rw [hGInt]; exact ENNReal.pow_ne_top hF₂.eLpNorm_ne_top)
  have hi := integral_mono ((hi₁.const_mul _).sub (hi₂.const_mul C)) hP.neg hpoint
  change (∫ x : V, (1 / 20 : ℝ) * (nonIsotropicEnergy K (fun v => F (x, v))).toReal -
      C * (G x).toReal) ≤ ∫ x : V, -P x at hi
  rw [integral_sub (hi₁.const_mul _) (hi₂.const_mul _), integral_const_mul, integral_const_mul,
    integral_toReal hDm.aemeasurable (ae_of_all _ fun x => (hDle x).trans_lt hDfin.lt_top),
    integral_toReal hGm.aemeasurable (ae_of_all _ fun x => (hGfin x).lt_top),
    hGInt, ENNReal.toReal_pow, integral_neg] at hi
  exact hi
end KineticTheory.Boltzmann.AMUXY.AA
