import PDEResearchLib.KineticTheory.Foundations.MaxwellianMoments

/-!
# A velocity-frequency shift estimate for kinetic transport

Translating by a vector of length at least twice the cutoff radius moves every
point in the low-frequency ball to the high-frequency region. A transport
characteristic supplies the error in this translation. This is the
low/high frequency estimate used for Bouchut's Proposition 1.1.
-/

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace KineticTheory.AveragingLemma

variable {d : ℕ}

/-- The squared Fourier-side moment of order `s`. -/
def velocityFrequencyEnergy (s : ℝ) (F : Vel d → ℂ) : ℝ≥0∞ :=
  ∫⁻ η, ‖η‖ₑ ^ (2 * s) * ‖F η‖ₑ ^ 2

/-- A shift of length at least `2R` bounds the unweighted energy by the
velocity moment and the squared shift error, which is only needed on the
low-frequency ball `‖η‖ < R`. -/
theorem lintegral_enorm_sq_le_velocityFrequencyEnergy_add_shiftError_of_lt
    {F : Vel d → ℂ} {D : Vel d → ℝ≥0∞} {a : Vel d} {R : ℝ≥0}
    {s : ℝ} (hs : 0 ≤ s) (hR : R ≠ 0) (ha : 2 * R ≤ ‖a‖₊)
    (hF : Measurable F) (hD : Measurable D)
    (hshift : ∀ᵐ η ∂volume, ‖η‖₊ < R → ‖F η‖ₑ ^ 2 ≤ 2 * (‖F (η + a)‖ₑ ^ 2 + D η)) :
    ∫⁻ η, ‖F η‖ₑ ^ 2 ≤
      3 * ((R : ℝ≥0∞) ^ (2 * s))⁻¹ * velocityFrequencyEnergy s F +
        2 * ∫⁻ η, D η := by
  let W : Vel d → ℝ≥0∞ := fun η => ‖η‖ₑ ^ (2 * s) * ‖F η‖ₑ ^ 2
  let c : ℝ≥0∞ := ((R : ℝ≥0∞) ^ (2 * s))⁻¹
  have hpow₀ : (R : ℝ≥0∞) ^ (2 * s) ≠ 0 :=
    (ENNReal.rpow_pos (by exact_mod_cast (pos_iff_ne_zero.mpr hR))
      ENNReal.coe_ne_top).ne'
  have hc : c ≠ ⊤ := ENNReal.inv_ne_top.mpr hpow₀
  have hW : Measurable W := (measurable_enorm.pow_const _).mul (hF.enorm.pow_const _)
  have htail (η : Vel d) (hη : R ≤ ‖η‖₊) : ‖F η‖ₑ ^ 2 ≤ c * W η := by
    have hpow : (R : ℝ≥0∞) ^ (2 * s) ≤ ‖η‖ₑ ^ (2 * s) :=
      ENNReal.rpow_le_rpow (by exact_mod_cast hη) (by positivity)
    calc
      ‖F η‖ₑ ^ 2 = c * ((R : ℝ≥0∞) ^ (2 * s) * ‖F η‖ₑ ^ 2) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel, one_mul]
        · exact hpow₀
        · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp)
      _ ≤ c * W η := by dsimp [W]; gcongr
  have hpoint : ∀ᵐ η ∂volume,
      ‖F η‖ₑ ^ 2 ≤ c * W η + (2 * c * W (η + a) + 2 * D η) := by
    filter_upwards [hshift] with η hη
    by_cases hhigh : R ≤ ‖η‖₊
    · exact (htail η hhigh).trans le_self_add
    · have ha' : R ≤ ‖η + a‖₊ := by
        have htriangle := nnnorm_sub_le (η + a) η
        rw [add_sub_cancel_left] at htriangle
        exact le_of_lt (lt_of_add_lt_add_left
          (calc
            ‖η‖₊ + R < 2 * R := by rw [two_mul]; gcongr; exact lt_of_not_ge hhigh
            _ ≤ ‖a‖₊ := ha
            _ ≤ ‖η‖₊ + ‖η + a‖₊ := by simpa [add_comm] using htriangle))
      calc
        ‖F η‖ₑ ^ 2 ≤ 2 * (‖F (η + a)‖ₑ ^ 2 + D η) := hη (lt_of_not_ge hhigh)
        _ ≤ 2 * (c * W (η + a) + D η) := by gcongr; exact htail _ ha'
        _ ≤ c * W η + (2 * c * W (η + a) + 2 * D η) := by
          rw [mul_add, mul_assoc]
          exact le_add_self
  have hcW : Measurable (fun η => c * W η) := measurable_const.mul hW
  have hcD : Measurable (fun η => 2 * D η) := measurable_const.mul hD
  calc
    _ ≤ ∫⁻ η, c * W η + (2 * c * W (η + a) + 2 * D η) := lintegral_mono_ae hpoint
    _ = _ := by
      rw [lintegral_add_left hcW, lintegral_add_right (fun η => 2 * c * W (η + a)) hcD,
        lintegral_const_mul' _ _ hc,
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) hc),
        lintegral_const_mul' _ _ (by simp : (2 : ℝ≥0∞) ≠ ⊤), lintegral_add_right_eq_self]
      change c * velocityFrequencyEnergy s F +
        (2 * c * velocityFrequencyEnergy s F + 2 * ∫⁻ η, D η) = _
      rw [← add_assoc, ← add_mul, ← one_add_mul]
      norm_num [c]

/-- A shift of length at least `2R` bounds the unweighted energy by the
velocity moment and the squared shift error. The error can include a
unit-modulus phase, as in time-dependent free transport. -/
theorem lintegral_enorm_sq_le_velocityFrequencyEnergy_add_shiftError
    {F : Vel d → ℂ} {D : Vel d → ℝ≥0∞} {a : Vel d} {R : ℝ≥0}
    {s : ℝ} (hs : 0 ≤ s) (hR : R ≠ 0) (ha : 2 * R ≤ ‖a‖₊)
    (hF : Measurable F) (hD : Measurable D)
    (hshift : ∀ᵐ η ∂volume, ‖F η‖ₑ ^ 2 ≤ 2 * (‖F (η + a)‖ₑ ^ 2 + D η)) :
    ∫⁻ η, ‖F η‖ₑ ^ 2 ≤
      3 * ((R : ℝ≥0∞) ^ (2 * s))⁻¹ * velocityFrequencyEnergy s F +
        2 * ∫⁻ η, D η :=
  lintegral_enorm_sq_le_velocityFrequencyEnergy_add_shiftError_of_lt hs hR ha hF hD
    (hshift.mono fun _ h _ => h)

end KineticTheory.AveragingLemma
