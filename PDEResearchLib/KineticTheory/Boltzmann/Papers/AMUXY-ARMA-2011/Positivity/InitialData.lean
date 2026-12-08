import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.IteratePositivity

/-! # The perturbative initial value and the hard smallness criterion -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "q" => stdMaxwellianPowerRealSchwartz 3 (1 / 2) (by norm_num)

/-- The stationary Gaussian and perturbation in the fixed hard-potential gauge. -/
theorem frozen_gaussianProfile_of_perturbation {P p : ℝ → Phase → ℝ}
    (h : ∀ t z, P t z = stdMaxwellian 3 z.2 + Real.sqrt (stdMaxwellian 3 z.2) * p t z)
    (t : ℝ) (z : Phase) :
    gaussianProfile (1 / 4) 0 P t z = frozenMaxwellianScale * (q z.2 + p t z) := by
  let c := frozenMaxwellianScale
  have he : q z.2 = Real.sqrt (stdMaxwellian 3 z.2) := by
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.sqrt_eq_rpow]
  have hq : gaussianGauge (1 / 4) 0 (t, z) * q z.2 = c := by
    rw [he, sqrt_maxwellian_eq_scaled_frozenGauge t z.2, ← mul_assoc, mul_comm
      (gaussianGauge _ _ _) c, mul_assoc, mul_comm (gaussianGauge _ _ _) (muKappa _ _ _ _),
      muKappa_mul_gaussianGauge, mul_one]
  rw [gaussianProfile, h, ← he, ← Real.sq_sqrt (stdMaxwellian_pos z.2).le, ← he]
  rw [pow_two, ← mul_add, ← mul_assoc, hq]

/-- The perturbative initial datum has the localized phase L² trace used by
renormalization at every Gaussian exponent up to the fixed hard exponent. -/
theorem memLp_spatialGaussian_initial {ρ κ α : ℝ}
    (hr : ρ ≤ 1 / 4) (hα : 3 / 2 < α) {g₀ : Phase → ℝ} (hg₀ : MemLp g₀ 2 volume)
    {F₀ : Phase → ℝ}
    (hF₀ : ∀ z, F₀ z = stdMaxwellian 3 z.2 + Real.sqrt (stdMaxwellian 3 z.2) * g₀ z) :
    MemLp (fun z => spatialEnergyWeight α z * (gaussianGauge ρ κ (0, z) * F₀ z)) 2 volume := by
  let c := frozenMaxwellianScale
  let w (z : Phase) := spatialEnergyWeight α z
  have hw : Measurable w := (contDiff_spatialEnergyWeight α).continuous.measurable
  have hw₀ (z : Phase) : 0 ≤ w z := bracket_rpow_nonneg _ _
  have hw₁ (z : Phase) : w z ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by linarith)
  have hp : MemLp (fun z : Phase => w z * q z.2) 2 volume := by
    have hmeas := hw.mul ((q).continuous.measurable.comp measurable_snd)
    apply (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2
    change Integrable (fun z : Phase => (w z * q z.2) ^ 2) (volume.prod volume)
    simpa only [w, spatialEnergyWeight, mul_pow] using
      (memLp_spatialDecay hα).integrable_sq.mul_prod ((q).memLp 2 volume).integrable_sq
  have hg : MemLp (fun z : Phase => w z * g₀ z) 2 volume :=
    hg₀.of_le (hw.aestronglyMeasurable.mul hg₀.1) (ae_of_all _ fun z => by
      rw [norm_mul, Real.norm_of_nonneg (hw₀ z)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hw₁ z))
  have hmem : MemLp (fun z : Phase => w z * (gaussianGauge (1 / 4) 0 (0, z) * F₀ z)) 2 volume := by
    refine ((hp.add hg).const_mul c).ae_eq (ae_of_all _ fun z => ?_)
    have he := frozen_gaussianProfile_of_perturbation
      (P := fun _ => F₀) (p := fun _ => g₀) (fun _ z => hF₀ z) 0 z
    change c * (w z * q z.2 + w z * g₀ z) =
      w z * (gaussianGauge (1 / 4) 0 (0, z) * F₀ z)
    change gaussianGauge (1 / 4) 0 (0, z) * F₀ z = _ at he
    rw [he]
    ring
  let χ (z : Phase) := Real.exp ((ρ - 1 / 4) * bracket z.2 ^ 2)
  have hχc : Continuous χ := Real.continuous_exp.comp
    (((continuous_bracket.comp continuous_snd).pow 2).const_mul _)
  have hχm : Measurable χ := hχc.measurable
  have hχ (z : Phase) : ‖χ z‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (sq_nonneg _)
  have hEq (z : Phase) :
      w z * (gaussianGauge ρ κ (0, z) * F₀ z) =
        χ z * (w z * (gaussianGauge (1 / 4) 0 (0, z) * F₀ z)) := by
    have he : gaussianGauge ρ κ (0, z) = χ z * gaussianGauge (1 / 4) 0 (0, z) := by
      unfold χ gaussianGauge
      simp only [mul_zero, sub_zero, bracket_sq]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    ring
  change MemLp (fun z => w z * (gaussianGauge ρ κ (0, z) * F₀ z)) 2 volume
  rw [funext hEq]
  exact hmem.of_le (hχm.aestronglyMeasurable.mul hmem.1)
    (ae_of_all _ fun z => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ z))

/-- Small non-isotropic energy implies the L² smallness used in the
hard-potential diagonal. -/
theorem exists_eLpNorm_le_of_small_nonIsotropicEnergy
    {K : CollisionKernel 3} {s γ ε : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : 0 ≤ γ + 2 * s) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {g : V → ℝ}, Measurable g →
      nonIsotropicEnergy K g ≤ ENNReal.ofReal (δ ^ 2) → eLpNorm g 2 volume ≤ ENNReal.ofReal ε := by
  obtain ⟨B, hB, hEnergy⟩ := hK.exists_weightedVelocityEnergy_le
  let δ := ε / Real.sqrt (B.toReal + 1)
  have hden : 0 < Real.sqrt (B.toReal + 1) := Real.sqrt_pos_of_pos (by positivity)
  refine ⟨δ, div_pos hε hden, fun {g} hg he => ?_⟩
  have h := (velocityEnergy_mono hβ g).trans (hEnergy hg)
  have hbound : B * ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal (ε ^ 2) := by
    rw [← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [δ]
    rw [div_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [sq_nonneg ε]
  have h₂ := h.trans ((mul_le_mul_right he B).trans hbound)
  rw [weightedVelocityEnergy_eq_eLpNorm_sq, zero_div] at h₂
  simp only [Real.rpow_zero, one_mul] at h₂
  rw [ENNReal.ofReal_pow hε.le] at h₂
  exact (ENNReal.pow_le_pow_left_iff (by decide : (2 : ℕ) ≠ 0)).mp h₂

end KineticTheory.Boltzmann.AMUXY.ARMA
