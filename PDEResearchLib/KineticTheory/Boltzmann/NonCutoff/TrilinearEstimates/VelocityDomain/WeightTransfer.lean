import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Maxwellian.MaxwellianWidth
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.TrilinearRange

/-! # Changing the kinetic exponent on the finite-energy domain -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- Squared energies converge along strong approximation in the form norm. -/
theorem AMUXY.JFA.tendsto_nonIsotropicEnergy_of_formCore (K : CollisionKernel 3)
    {F : ℕ → V → ℝ} {g : V → ℝ} (hF : ∀ n, Measurable (F n)) (hg : Measurable g)
    (hf : ∀ n, nonIsotropicEnergy K (F n) ≠ ⊤) (hgE : nonIsotropicEnergy K g ≠ ⊤)
    (h : Tendsto (fun n => (nonIsotropicEnergy K (F n - g)) ^ (1 / 2 : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n => nonIsotropicEnergy K (F n)) atTop (𝓝 (nonIsotropicEnergy K g)) := by
  have hh := (tendsto_nonIsotropicEnergy_rpow_half_of_tendsto_sub K hF hg hf hgE h).ennrpow_const 2
  simpa only [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    using hh

/-- Proposition 2.4, one direction, for measurable velocity fields.
The Schwartz comparison extends by form-core approximation and Fatou's lemma. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_bracket_weight_energy_le
    {K R : CollisionKernel 3} {s γ β : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hR : IsPowerLawNonCutoff R s β) (hang : R.ang = K.ang) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {g : V → ℝ}, Measurable g →
      nonIsotropicEnergy R (fun v => bracket v ^ ((γ - β) / 2) * g v) ≤
        C * nonIsotropicEnergy K g := by
  obtain ⟨b, hb, hb'⟩ := hK.grazing_asymptotic
  obtain ⟨C, hC, h⟩ := exists_nonIsotropicEnergy_bracket_rpow_le
    K R hK.s_pos hK.s_lt_one hK.neg_three_lt_gamma hR.neg_three_lt_gamma hb
    hK.forward_supported hK.measurable_angular hang hK.angular_mass_finite
    hK.kinetic_power hR.kinetic_power hb'
  let D := C + 1
  have hD : D ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hC, by simp⟩
  refine ⟨D, hD, fun {g} hg => ?_⟩
  by_cases hE : nonIsotropicEnergy K g = ⊤
  · rw [hE, ENNReal.mul_top (by simp [D])]
    exact le_top
  obtain ⟨U, hU, hUlim, hpt⟩ := hK.exists_velocityFormCore hg hE
  let w (v : V) := bracket v ^ ((γ - β) / 2)
  have hw : Measurable w := (continuous_bracket_rpow _).measurable
  have hUm (n : ℕ) : Measurable (U n : V → ℝ) := (U n).continuous.measurable
  have hpt' : ∀ᵐ v ∂(volume : Measure V),
      Tendsto (fun n => w v * U n v) atTop (𝓝 (w v * g v)) :=
    hpt.mono fun v hv => hv.const_mul (w v)
  have hl := nonIsotropicEnergy_le_liminf R (hw.mul hg)
    (fun n => hw.mul (hUm n)) hpt'
  have ht := tendsto_nonIsotropicEnergy_of_formCore K hUm hg hU hE hUlim
  have ht' := ENNReal.Tendsto.const_mul (a := D) ht (Or.inr hD)
  change nonIsotropicEnergy R (fun v => w v * g v) ≤ D * nonIsotropicEnergy K g
  refine hl.trans ?_
  rw [← ht'.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n => (h (U n)).trans ?_)
    (isBoundedUnder_of ⟨0, fun _ => bot_le⟩)
    (isCoboundedUnder_ge_of_le atTop (fun _ => le_top))
  exact mul_le_mul_left (le_self_add : C ≤ D) _

/-- AMUXY JFA (2012), Proposition 2.4, on the full measurable velocity domain. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_bracket_weight_energy_comparison
    {K R : CollisionKernel 3} {s γ β : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hR : IsPowerLawNonCutoff R s β) (hang : R.ang = K.ang) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {g : V → ℝ}, Measurable g →
      let f := fun v => bracket v ^ ((γ - β) / 2) * g v
      nonIsotropicEnergy R f ≤ C * nonIsotropicEnergy K g ∧
        nonIsotropicEnergy K g ≤ C * nonIsotropicEnergy R f := by
  obtain ⟨A, hA, h₁⟩ := hK.exists_bracket_weight_energy_le hR hang
  obtain ⟨B, hB, h₂⟩ := hR.exists_bracket_weight_energy_le hK hang.symm
  refine ⟨max A B, (max_lt hA.lt_top hB.lt_top).ne,
    fun {g} hg => ⟨(h₁ hg).trans (mul_le_mul_left (le_max_left _ _) _), ?_⟩⟩
  let f (v : V) := bracket v ^ ((γ - β) / 2) * g v
  have hf : Measurable f := (continuous_bracket_rpow _).measurable.mul hg
  have he : (fun v => bracket v ^ ((β - γ) / 2) * f v) = g := by
    funext v
    rw [show f v = bracket v ^ ((γ - β) / 2) * g v from rfl, ← mul_assoc,
      ← Real.rpow_add (bracket_pos v),
      show (β - γ) / 2 + (γ - β) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have hh := h₂ hf
  rw [he] at hh
  exact hh.trans (mul_le_mul_left (le_max_right _ _) _)

end KineticTheory.Boltzmann
