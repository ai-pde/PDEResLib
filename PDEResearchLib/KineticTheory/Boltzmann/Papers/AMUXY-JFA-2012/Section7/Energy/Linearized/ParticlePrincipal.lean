import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Velocity.PhaseVelocityAbsorption

/-! # The lower velocity weight in the principal part of K4

This file treats the principal part of the first linearized pairing on one weighted component. By
(4.9) of Proposition 4.8 (p. 983), with the weight commutator `I` of p. 1004 included,
`(W^l L₁ g, W^l g) ≥ (η₀/2) |||W^l g|||² - C ‖W^l g‖²_{L²_{γ/2}}`. This file integrates the velocity
estimate over position for a compact smooth phase field. The `L²_{γ/2}` remainder is kept, to be
absorbed by (6.14)–(6.15).

## Main result

* `IsPowerLawNonCutoff.exists_phaseParticlePrincipal_coercive`.

## Implementation notes

The velocity input is the weighted coercivity for one velocity slice from Section 4
(`Section4/Coercivity/WeightedParticlePhase.lean`). It is applied to the Schwartz slices of
`⟨v⟩^p f` and integrated in `x`.
-/

open MeasureTheory PDEResLib
open scoped ContDiff ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3

/-- Integrate the principal weighted particle estimate over position while retaining the paper's
`L²_{γ/2}` remainder for (6.15):
`(1/10) ∫ |||⟨v⟩^p f|||² - C ‖⟨v⟩^p f‖²_{L²_{γ/2}} ≤ -(first pairing of f against ⟨v⟩^{2p} f)`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_phaseParticlePrincipal_coercive
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (p : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Phase → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      (1 / 10 : ℝ) * (sliceDissipation K (phaseBracketMul p f)).toReal -
        C * (phaseVelocityEnergy γ (phaseBracketMul p f)).toReal ≤
          - FixedCollisionInput.first.pairing K [] [] f (phaseBracketMul (2 * p) f) := by
  obtain ⟨C, hC, h⟩ := hK.exists_weightedParticleForm_coercive p
  refine ⟨C, hC, fun {f} hf hc => ?_⟩
  let F := phaseBracketMul p f
  let g := phaseBracketMul (2 * p) f
  let d (x : V) := nonIsotropicEnergy K (fun v => F (x, v))
  let r (x : V) := weightedVelocityEnergy γ (fun v => F (x, v))
  let B (x : V) := backgroundCollisionPairing K (maxwellianDerivative []) (maxwellianDerivative [])
    (fun v => f (x, v)) (fun v => g (x, v))
  have hF := contDiff_phaseBracketMul p hf
  have hFc := hasCompactSupport_phaseBracketMul p hc
  have hg := contDiff_phaseBracketMul (2 * p) hf
  have hgc := hasCompactSupport_phaseBracketMul (2 * p) hc
  have hm := hF.continuous.measurable
  have hd := hK.exists_smoothSliceEnergy_le (hF.of_le (by simp)) hFc
  obtain ⟨A, hA, hPoint⟩ := hd.2
  have hD (x : V) : d x ≠ ⊤ := ne_top_of_le_ne_top hA (hPoint x)
  have hR (x : V) : r x ≠ ⊤ := by
    change weightedVelocityEnergy γ (smoothVelocitySlice F hF hFc x) ≠ ⊤
    exact weightedVelocityEnergy_ne_top_ofSchwartz _ _
  have hRint : (∫⁻ x, r x) ≠ ⊤ := by
    change phaseVelocityEnergy γ F ≠ ⊤
    rw [phaseVelocityEnergy_eq_eLpNorm_sq γ hm]
    have hFc' := hasCompactSupport_phaseBracketMul (γ / 2) hFc
    have hMem := (contDiff_phaseBracketMul (γ / 2) hF).continuous.memLp_of_hasCompactSupport
      hFc' (p := 2) (μ := (volume : Measure Phase))
    exact ENNReal.pow_ne_top hMem.eLpNorm_ne_top
  have hp (x : V) : (1 / 10 : ℝ) * (d x).toReal - C * (r x).toReal ≤ -B x := by
    let ψ := smoothVelocitySlice f hf hc x
    have hgSlice : (weightedSchwartzCLM (2 * p) ψ : V → ℝ) = fun v => g (x, v) :=
      funext fun v => weightedSchwartzCLM_apply (2 * p) ψ v
    have he : weightedParticleForm K p ψ = -B x := by
      rw [hK.weightedParticleForm_eq_collisionForm,
        ← hK.backgroundCollisionPairing_nil_eq_collisionForm, hgSlice]
      rfl
    have hR' : weightedVelocityEnergy (γ + 2 * p) ψ = r x :=
      (weightedVelocityEnergy_weight γ p ψ).symm
    have h' := h ψ.continuous.measurable (hD x) (hR'.symm ▸ hR x)
    rw [hR', he] at h'
    exact h'
  have hdm := measurable_sliceEnergy K hm
  have hrm := measurable_weightedVelocityEnergy_slice γ hm
  have hdi := integrable_toReal_of_lintegral_ne_top hdm.aemeasurable hd.1
  have hri := integrable_toReal_of_lintegral_ne_top hrm.aemeasurable hRint
  have hbi := FixedCollisionInput.integrable_fixedPairingSlice hK .first [] [] hf hg hc hgc
  have hb := integral_mono ((hdi.const_mul _).sub (hri.const_mul C)) hbi.neg hp
  change (∫ x : V, (1 / 10 : ℝ) * (d x).toReal - C * (r x).toReal) ≤
    ∫ x, -B x at hb
  rw [integral_sub (hdi.const_mul _) (hri.const_mul C), integral_const_mul, integral_const_mul,
    integral_toReal hdm.aemeasurable (ae_of_all _ fun x => (hD x).lt_top),
    integral_toReal hrm.aemeasurable (ae_of_all _ fun x => (hR x).lt_top), integral_neg] at hb
  exact hb

end KineticTheory.Boltzmann
