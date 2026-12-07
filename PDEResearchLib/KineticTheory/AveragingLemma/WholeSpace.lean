import PDEResearchLib.KineticTheory.AveragingLemma.Estimate
import PDEResearchLib.KineticTheory.AveragingLemma.TensorTransport

/-!
# Bouchut's Proposition 1.1 on the whole space

A weak (L^2) solution of `∂ₜ f + v·∇ₓ f = g` gains spatial regularity of
order `s/(1+s)` from (s) homogeneous velocity derivatives and a source
in (L^2). The energies use the multipliers `|k|^s` and `|η|^s` under the
Fourier convention `exp(-2πi⟪x,k⟫)`.
-/

open MeasureTheory PDEResLib FourierTransform
open scoped ENNReal

noncomputable section

namespace KineticTheory.AveragingLemma

variable {d : ℕ}

/-- The space of square-integrable functions `Lp ℂ 2 (volume : Measure (Vel d))`. -/
local notation "L²ᵥ" => Lp ℂ 2 (volume : Measure (Vel d))
/-- The space of square-integrable functions `Lp L²ᵥ 2 (volume : Measure (TimeSpace d))`. -/
local notation "L²ₜₓ" => Lp L²ᵥ 2 (volume : Measure (TimeSpace d))

/-- `fun p => velocityFrequencyEnergy s (𝓕 (F p) : L²ᵥ)` is almost everywhere measurable with
respect to `volume`. -/
private theorem aemeasurable_velocityEnergy (s : ℝ) (F : L²ₜₓ) :
    AEMeasurable (fun p => velocityFrequencyEnergy s (𝓕 (F p) : L²ᵥ)) volume := by
  let T : L²ᵥ →L[ℂ] L²ᵥ := (Lp.fourierTransformₗᵢ (Vel d) ℂ).toContinuousLinearEquiv
  let Q := T.compLp F
  let q := TimeDependent.lpUncurry ℂ (by simp : (2 : ℝ≥0∞) ≠ ⊤) Q
  have hq : ∀ᵐ p ∂volume, (fun η => q (p, η)) =ᵐ[volume] Q p :=
    TimeDependent.lpUncurry_apply_ae ℂ (by simp) Q
  let W : TimeSpace d × Vel d → ℝ≥0∞ := fun z => ‖z.2‖ₑ ^ (2 * s) * ‖q z‖ₑ ^ 2
  have hW : Measurable W := ((measurable_enorm.comp measurable_snd).pow_const _).mul
    ((Lp.stronglyMeasurable q).measurable.enorm.pow_const _)
  refine (hW.lintegral_prod_right' (ν := (volume : Measure (Vel d)))).aemeasurable.congr ?_
  filter_upwards [hq, T.coeFn_compLp F] with p hp hTp
  simp only [W, velocityFrequencyEnergy]
  apply lintegral_congr_ae
  rw [show Q p = (𝓕 (F p) : L²ᵥ) from hTp] at hp
  filter_upwards [hp] with η hη
  rw [hη]

/-- The squared homogeneous spatial Sobolev seminorm of the time-dependent
phase-space function, measured using its time-space Fourier transform. -/
def wholeSpaceSpatialEnergy (s : ℝ) (f : L²ₜₓ) : ℝ≥0∞ :=
  ∫⁻ p, ‖spatialWaveVector p‖ₑ ^ (2 * s) * ‖(𝓕 f : L²ₜₓ) p‖ₑ ^ 2

/-- The squared homogeneous velocity Sobolev seminorm, measured using the
velocity Fourier transform of the (L^2_v) time-space Fourier profiles. -/
def wholeSpaceVelocityEnergy (s : ℝ) (f : L²ₜₓ) : ℝ≥0∞ :=
  ∫⁻ p, velocityFrequencyEnergy s (𝓕 ((𝓕 f : L²ₜₓ) p) : L²ᵥ)

/-- Bouchut's Proposition 1.1, in squared homogeneous (L^2) seminorms.
The transport equation is distributional and both input functions are
phase-space (L^2) functions. -/
theorem wholeSpaceSpatialEnergy_le_of_weakTransport
    {s : ℝ} (hs : 0 ≤ s) {f g : L²ₜₓ} (hfg : IsWeakWholeSpaceTransport f g)
    (hf : wholeSpaceVelocityEnergy s f ≠ ⊤) :
    wholeSpaceSpatialEnergy (s / (1 + s)) f ≤
      11 * (wholeSpaceVelocityEnergy s f ^ (1 / (1 + s)) *
        (‖g‖ₑ ^ 2 : ℝ≥0∞) ^ (s / (1 + s))) := by
  rcases eq_or_lt_of_le hs with rfl | hs
  · have hv (F : L²ᵥ) : velocityFrequencyEnergy 0 (𝓕 F : L²ᵥ) = ‖F‖ₑ ^ 2 := by
      simp only [velocityFrequencyEnergy, mul_zero, ENNReal.rpow_zero, one_mul]
      rw [lintegral_enorm_fourier_sq, lintegral_enorm_sq_eq_enorm_sq]
    simp only [wholeSpaceSpatialEnergy, wholeSpaceVelocityEnergy, mul_zero,
      ENNReal.rpow_zero, one_mul, add_zero, div_one, ENNReal.rpow_one, mul_one, hv]
    conv_lhs => rw [← one_mul (∫⁻ p, ‖(𝓕 f : L²ₜₓ) p‖ₑ ^ 2)]
    gcongr
    norm_num
  have hg : (∫⁻ p, ‖(𝓕 g : L²ₜₓ) p‖ₑ ^ 2) = ‖g‖ₑ ^ 2 := by
    rw [lintegral_enorm_fourier_sq, lintegral_enorm_sq_eq_enorm_sq]
  have hfin : (∫⁻ p, ‖(𝓕 g : L²ₜₓ) p‖ₑ ^ 2) ≠ ⊤ := by
    rw [hg]
    exact ENNReal.pow_ne_top (by simp)
  have h := lintegral_spatialFrequencyEnergy_le_of_transport hs
    hfg.ae_fourier_mode (aemeasurable_velocityEnergy s (𝓕 f : L²ₜₓ)) hf hfin
  rwa [hg] at h

end KineticTheory.AveragingLemma
