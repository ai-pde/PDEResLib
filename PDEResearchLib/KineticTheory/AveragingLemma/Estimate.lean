import PDEResearchLib.KineticTheory.AveragingLemma.Interpolation
import PDEResearchLib.KineticTheory.AveragingLemma.TimeFrequency
import PDEResearchLib.KineticTheory.AveragingLemma.FrequencyMode
import PDEResearchLib.KineticTheory.AveragingLemma.TransportMode

/-!
# Kinetic regularity in time and spatial Fourier variables

The spatial datum is an (L^2) family of velocity profiles indexed by
spatial frequencies. The estimate sums over lattice modes for a torus
and integrates over continuous modes for Euclidean space.
-/

open MeasureTheory PDEResLib FourierTransform
open scoped ENNReal

noncomputable section

namespace KineticTheory.AveragingLemma

variable {d : ℕ} {ι : Type*} [MeasurableSpace ι]

/-- The space of square-integrable functions `Lp ℂ 2 (volume : Measure (Vel d))`. -/
local notation "L²ᵥ" => Lp ℂ 2 (volume : Measure (Vel d))

/-- Bouchut's estimate in time and spatial Fourier variables. The spatial
frequency multiplier gains order `s / (1 + s)` from `s` velocity derivatives
and a square-integrable source. Both sides are squared (L^2) energies. -/
theorem lintegral_spatialFrequencyEnergy_le_of_transport
    {μ : Measure ι} {τ : ι → ℝ} {k : ι → Vel d} {f g : ι → L²ᵥ} {s : ℝ} (hs : 0 < s)
    (htransport : ∀ᵐ j ∂μ, IsWeakTransportMode (τ j) (k j) (f j) (g j))
    (hv : AEMeasurable (fun j => velocityFrequencyEnergy s (𝓕 (f j) : L²ᵥ)) μ)
    (hvfin : (∫⁻ j, velocityFrequencyEnergy s (𝓕 (f j) : L²ᵥ) ∂μ) ≠ ⊤)
    (hgfin : (∫⁻ j, ‖g j‖ₑ ^ 2 ∂μ) ≠ ⊤) :
    (∫⁻ j, ‖k j‖ₑ ^ (2 * (s / (1 + s))) * ‖f j‖ₑ ^ 2 ∂μ) ≤
      11 * ((∫⁻ j, velocityFrequencyEnergy s (𝓕 (f j) : L²ᵥ) ∂μ) ^ (1 / (1 + s)) *
        (∫⁻ j, ‖g j‖ₑ ^ 2 ∂μ) ^ (s / (1 + s))) := by
  apply le_frequencyEnergy_interpolate hs hvfin hgfin
  intro b hb
  let c : ℝ≥0∞ := 3 * ((b : ℝ≥0∞) ^ (2 * s))⁻¹
  let c' : ℝ≥0∞ := 8 * (b : ℝ≥0∞) ^ 2
  have hc : c ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.mpr
    (ENNReal.rpow_pos (by exact_mod_cast (pos_iff_ne_zero.mpr hb))
      ENNReal.coe_ne_top).ne')
  have hc' : c' ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  calc
    _ ≤ ∫⁻ j, c * velocityFrequencyEnergy s (𝓕 (f j) : L²ᵥ) + c' * ‖g j‖ₑ ^ 2 ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [htransport] with j hj
      by_cases hk : k j = 0
      · simp [hk, ENNReal.zero_rpow_of_pos (by positivity : 0 < 2 * (s / (1 + s)))]
      · obtain ⟨F, G, hF, hFG, hnormF, hnormG⟩ :=
          exists_hasWeakLineDeriv_of_imaginary_transport hk
            (Lp.stronglyMeasurable (𝓕 (f j) : L²ᵥ)).measurable hj.hasWeakLineDeriv_fourier
        have hbound := spatialFrequencyEnergy_le_velocityFrequencyEnergy_add_source hs.le hk
          hF hFG hb
        simp only [velocityFrequencyEnergy, hnormF, hnormG, lintegral_enorm_fourier_sq] at hbound
        simpa only [velocityFrequencyEnergy, lintegral_enorm_sq_eq_enorm_sq, c, c'] using hbound
    _ = _ := by
      have hcv : AEMeasurable (fun j => c * velocityFrequencyEnergy s (𝓕 (f j) : L²ᵥ)) μ :=
        aemeasurable_const.mul hv
      rw [lintegral_add_left' hcv, lintegral_const_mul' _ _ hc, lintegral_const_mul' _ _ hc']

end KineticTheory.AveragingLemma
