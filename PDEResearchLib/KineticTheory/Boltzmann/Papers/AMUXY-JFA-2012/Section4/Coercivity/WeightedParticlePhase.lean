import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedPhase.FixedPhaseLeibniz
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.WeightedLinearizedBound

/-!
# Spatial integral of the weighted particle form

The weighted coercivity (4.9) of Proposition 4.8 is a velocity estimate. The local existence energy
inequality (5.3) uses it integrated over position, for the weighted mixed derivatives
`W^{ℓ−|β|} ∂^α_β g`. This file integrates the velocity estimates slice by slice.

## Main results

* `IsPowerLawNonCutoff.exists_phaseParticlePairing_le`: the off-diagonal particle form with one
  weighted derivative is bounded by the two integrated collision norms.
* `particlePairing_velocity_slice_diagonal`: the velocity coercivity on each spatial slice.
* `IsPowerLawNonCutoff.exists_phaseParticlePairing_diagonal`: the integrated principal part of
  (4.9).
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA

open NonCutoff AMUXY.JFA.FixedCollisionInput

local notation "V" => Vel 3
local notation "W" => weightedSchwartzCLM
local notation "J" => velocityDissipationProfile

/-- Cauchy–Schwarz in position for the slice dissipation profiles `J f x = |||f(x, ·)|||`:
`∫ J f · J g dx ≤ ‖f‖_{X⁰} ‖g‖_{X⁰}`, where `‖f‖²_{X⁰}` is `sliceDissipation`. -/
private theorem AMUXY.JFA.lintegral_velocityDissipationProfile_mul_le (K : CollisionKernel 3)
    {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x : V, J K f x * J K g x) ≤
      sliceDissipation K f ^ (1 / 2 : ℝ) * sliceDissipation K g ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure V) Real.HolderConjugate.two_two
    (measurable_velocityDissipationProfile (K := K) hf).aemeasurable
    (measurable_velocityDissipationProfile (K := K) hg).aemeasurable
  have hRoot (u : Phase → ℝ) : (∫⁻ x : V, J K u x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      sliceDissipation K u ^ (1 / 2 : ℝ) := by
    simp only [ENNReal.rpow_two, ← eLpNorm_ennreal_two_sq]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    exact eLpNorm_velocityDissipationProfile K u
  simpa only [hRoot, Pi.mul_apply] using h

/-- The off-diagonal form with one weighted particle derivative is
bounded by the two collision norms in phase space. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_phaseParticlePairing_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (p : ℝ) (hp : 0 ≤ p) (E₁ E₂ : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f h : Phase → ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ h → HasCompactSupport f → HasCompactSupport h →
      ‖(FixedCollisionInput.first).pairing K E₁ E₂ f (phaseBracketMul p h)‖ₑ ≤
        C * sliceDissipation K (phaseBracketMul p f) ^ (1 / 2 : ℝ) *
          sliceDissipation K h ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hB⟩ := hK.exists_enorm_weightedLinearizedPairing_le p hp E₁ E₂
  refine ⟨C, hC, fun {f h} hf hh hfc hhc => ?_⟩
  let F := phaseBracketMul p f
  let P (x : V) := backgroundCollisionPairing K (maxwellianDerivative E₂) (maxwellianDerivative E₁)
    (fun v => f (x, v)) (fun v => phaseBracketMul p h (x, v))
  have hb (x : V) : ‖P x‖ₑ ≤ C * (J K F x * J K h x) := by
    let f₀ := smoothVelocitySlice f hf hfc x
    let h₀ := smoothVelocitySlice h hh hhc x
    have hW :
        (W p h₀ : V → ℝ) = fun v => phaseBracketMul p h (x, v) := by
      funext v
      rw [weightedSchwartzCLM_apply]
      rfl
    have hFW : (W p f₀ : V → ℝ) = fun v => F (x, v) := by
      funext v
      rw [weightedSchwartzCLM_apply]
      rfl
    have h := hB f₀ h₀
    rw [hW, hFW, mul_assoc] at h
    exact h
  change ‖∫ x, P x‖ₑ ≤ _
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono hb).trans ?_)
  rw [lintegral_const_mul' _ _ hC, mul_assoc C]
  exact mul_le_mul' le_rfl (lintegral_velocityDissipationProfile_mul_le K
    (contDiff_phaseBracketMul p hf).continuous.measurable hh.continuous.measurable)

/-- Apply velocity coercivity to the individual spatial slices. -/
private theorem AMUXY.JFA.particlePairing_velocity_slice_diagonal :
    ∀ {K : CollisionKernel 3} {s γ : ℝ},
      IsPowerLawNonCutoff K s γ →
        ∀ (p C : ℝ),
          0 ≤ C →
            (∀ {g : V → ℝ},
                Measurable g →
                  (nonIsotropicEnergy K fun v => bracket v ^ p * g v) ≠ (∞ : ℝ≥0∞) →
                    weightedVelocityEnergy (γ + 2 * p) g ≠ (∞ : ℝ≥0∞) →
                      1 / 10 * (nonIsotropicEnergy K fun v => bracket v ^ p * g v).toReal -
                          C * (weightedVelocityEnergy (γ + 2 * p) g).toReal ≤
                        weightedParticleForm K p g) →
              ∀ {f : Phase → ℝ},
                ContDiff ℝ ∞ f →
                  HasCompactSupport f →
                    let F := phaseBracketMul p f;
                    let H := phaseBracketMul (2 * p) f;
                    let P := fun x =>
                      backgroundCollisionPairing K (⇑(maxwellianDerivative []))
                        (⇑(maxwellianDerivative []))
                        (fun v => f (x, v)) fun v => H (x, v);
                    (∀ (x : V), (nonIsotropicEnergy K fun v => F (x, v)) ≠ (∞ : ℝ≥0∞)) →
                      γ ≤ 0 →
                        ∀ (x : V),
                          1 / 10 * (nonIsotropicEnergy K fun v => F (x, v)).toReal -
                              C * (∫⁻ (v : V), ‖F (x, v)‖ₑ ^ 2).toReal ≤
                            -P x := by
  intro K s γ hK p C hC hB f hf hfc F H P hDn hγ x
  let u := smoothVelocitySlice f hf hfc x
  have hU : (W p u : V → ℝ) = fun v => F (x, v) := by
    funext v
    rw [weightedSchwartzCLM_apply]
    rfl
  have hT : (W (2 * p) u : V → ℝ) = fun v => H (x, v) := by
    funext v
    rw [weightedSchwartzCLM_apply]
    rfl
  have hle : weightedVelocityEnergy (γ + 2 * p) u ≤
      ∫⁻ v : V, ‖F (x, v)‖ₑ ^ (2 : ℕ) := by
    rw [← eLpNorm_two_sq, ← hU, ← weightedVelocityEnergy_weight]
    have hz : weightedVelocityEnergy 0 (W p u) = eLpNorm (W p u : V → ℝ) 2 volume ^ 2 := by
      simp [weightedVelocityEnergy_eq_eLpNorm_sq]
    rw [← hz]
    refine lintegral_mono fun v => ?_
    have hv : bracket v ^ γ ≤ 1 := by
      simpa only [Real.rpow_zero] using (bracket_rpow_mono (ξ := v) hγ)
    rw [weightedSchwartzCLM_apply]
    exact ENNReal.ofReal_le_ofReal
      (by simpa only [Real.rpow_zero, one_mul] using
        mul_le_mul_of_nonneg_right hv (sq_nonneg (bracket v ^ p * u v)))
  have hfin : (∫⁻ v : V, ‖F (x, v)‖ₑ ^ (2 : ℕ)) ≠ ⊤ := by
    rw [← eLpNorm_two_sq, ← hU]
    exact ENNReal.pow_ne_top ((W p u).memLp 2 volume).eLpNorm_ne_top
  have hFinD : nonIsotropicEnergy K (fun v => bracket v ^ p * u v) ≠ ⊤ := by
    simpa only [← weightedSchwartzCLM_apply p u, hU] using hDn x
  have hb := hB u.continuous.measurable hFinD (ne_top_of_le_ne_top hfin hle)
  have he : weightedParticleForm K p u = -P x := by
    rw [hK.weightedParticleForm_eq_collisionForm,
      ← hK.backgroundCollisionPairing_nil_eq_collisionForm,
      hT]
    rfl
  rw [he, ← show (W p u : V → ℝ) = fun v => bracket v ^ p * u v from
    funext (weightedSchwartzCLM_apply p u), hU] at hb
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin hle) hC) _).trans hb

/-- The integrated principal part of (4.9). The soft potential
remainder is bounded by the ordinary weighted energy. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_phaseParticlePairing_diagonal
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) (p : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Phase → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      (1 / 10 : ℝ) * (sliceDissipation K (phaseBracketMul p f)).toReal -
          C * (eLpNorm (phaseBracketMul p f) 2 volume).toReal ^ 2 ≤
        -(FixedCollisionInput.first).pairing K [] [] f (phaseBracketMul (2 * p) f) := by
  obtain ⟨C, hC, hB⟩ := hK.exists_weightedParticleForm_coercive p
  refine ⟨C, hC, fun {f} hf hfc => ?_⟩
  let F := phaseBracketMul p f
  let H := phaseBracketMul (2 * p) f
  have hF := contDiff_phaseBracketMul p hf
  have hFC := hasCompactSupport_phaseBracketMul p hfc
  have hH := contDiff_phaseBracketMul (2 * p) hf
  have hHC := hasCompactSupport_phaseBracketMul (2 * p) hfc
  let P (x : V) := backgroundCollisionPairing K (maxwellianDerivative []) (maxwellianDerivative [])
    (fun v => f (x, v)) (fun v => H (x, v))
  have hP : Integrable P volume := integrable_fixedPairingSlice hK .first [] [] hf hH hfc hHC
  have hF₂ := hF.continuous.memLp_of_hasCompactSupport hFC (p := 2) (μ := (volume : Measure Phase))
  have hD := (hK.exists_smoothSliceEnergy_le (hF.of_le (by simp)) hFC).1
  have hDn (x : V) : nonIsotropicEnergy K (fun v => F (x, v)) ≠ ⊤ := by
    obtain ⟨B, hB, hS⟩ := (hK.exists_smoothSliceEnergy_le (hF.of_le (by simp)) hFC).2
    exact ne_top_of_le_ne_top hB (hS x)
  have hγ : γ ≤ 0 := by
    have hs : γ + 2 * s ≤ 0 := hsoft
    linarith [hK.s_pos]
  have hpoint (x : V) :
      (1 / 10 : ℝ) * (nonIsotropicEnergy K (fun v => F (x, v))).toReal -
          C * (∫⁻ v : V, ‖F (x, v)‖ₑ ^ (2 : ℕ)).toReal ≤ -P x := by
    exact @particlePairing_velocity_slice_diagonal K s γ hK p C hC hB f hf hfc hDn hγ x
  have hDm := measurable_sliceEnergy K hF.continuous.measurable
  have hGm : Measurable (fun x : V => ∫⁻ v : V, ‖F (x, v)‖ₑ ^ (2 : ℕ)) :=
    (hF.continuous.measurable.enorm.pow_const (2 : ℕ)).lintegral_prod_right'
  have hFInt : (∫⁻ x : V, ∫⁻ v : V, ‖F (x, v)‖ₑ ^ (2 : ℕ)) =
      eLpNorm F 2 volume ^ 2 := by
    rw [eLpNorm_two_sq]
    exact (lintegral_prod _ (hF.continuous.measurable.enorm.pow_const (2 : ℕ)).aemeasurable).symm
  have hi₁ := integrable_toReal_of_lintegral_ne_top hDm.aemeasurable hD
  have hi₂ := integrable_toReal_of_lintegral_ne_top hGm.aemeasurable
    (by rw [hFInt]; exact ENNReal.pow_ne_top hF₂.eLpNorm_ne_top)
  have hi := integral_mono ((hi₁.const_mul _).sub (hi₂.const_mul C)) hP.neg hpoint
  change (∫ x : V, (1 / 10 : ℝ) * (nonIsotropicEnergy K (fun v => F (x, v))).toReal -
      C * (∫⁻ v : V, ‖F (x, v)‖ₑ ^ (2 : ℕ)).toReal) ≤ ∫ x : V, -P x at hi
  rw [integral_sub (hi₁.const_mul _) (hi₂.const_mul _), integral_const_mul, integral_const_mul,
    integral_toReal hDm.aemeasurable (Eventually.of_forall (fun x => (hDn x).lt_top)),
    integral_toReal hGm.aemeasurable, hFInt, ENNReal.toReal_pow, integral_neg] at hi
  · exact hi
  · apply Eventually.of_forall
    intro x
    rw [← eLpNorm_two_sq]
    exact (ENNReal.pow_ne_top ((smoothVelocitySlice F hF hFC x).memLp 2
      volume).eLpNorm_ne_top).lt_top

end KineticTheory.Boltzmann
