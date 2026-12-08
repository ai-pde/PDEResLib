import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.PolynomialSource
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.WeightedGraphField
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.CommutatorEnergy

/-! # Graph membership and velocity moments from polynomial slice bounds -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3

theorem spatialDecay_sq_ne_top {α : ℝ} (hα : 3 / 2 < α) :
    (∫⁻ x : V, ENNReal.ofReal (bracket x ^ (-α)) ^ 2) ≠ ⊤ := by
  simp_rw [← Real.enorm_of_nonneg (bracket_rpow_nonneg _ _), ← eLpNorm_two_sq]
  exact ENNReal.pow_ne_top (memLp_spatialDecay hα).eLpNorm_ne_top

/-- The phase weight sends polynomial velocity L² slices with a square-integrable
time majorant to phase spacetime L². -/
theorem memLp_phaseWeighted_of_polynomialSlices {T α ℓ : ℝ} (hα : 3 / 2 < α)
    {F : ℝ → Phase → ℝ} (hF : Measurable (fun p : ℝ × Phase => F p.1 p.2))
    {b : ℝ → ℝ} (hb : MemLp b 2 (volume.restrict (Ioo 0 T)))
    (hB : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      WeightedVelocitySobolevBound 0 ℓ (fun v => F t (x, v)) (b t)) :
    MemLp (fun p : ℝ × Phase => phaseVelocityWeight α ℓ p.2 * F p.1 p.2) 2
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  let f (p : ℝ × Phase) := phaseVelocityWeight α ℓ p.2 * F p.1 p.2
  have hf : Measurable f :=
    ((contDiff_phaseVelocityWeight α ℓ).continuous.measurable.comp measurable_snd).mul hF
  refine memLp_two_of_spatialDecay hb hf.aestronglyMeasurable (spatialDecay_sq_ne_top hα) ?_
  filter_upwards [hB] with t ht
  have hm : Measurable (fun z : Phase => ‖f (t, z)‖ₑ ^ 2) :=
    (hf.comp measurable_prodMk_left).enorm.pow_const 2
  change (∫⁻ z : Phase, ‖f (t, z)‖ₑ ^ 2 ∂(volume : Measure V).prod volume) ≤ _
  rw [lintegral_prod _ hm.aemeasurable,
    ← lintegral_mul_const' _ _ (by finiteness : ‖b t‖ₑ ^ 2 ≠ ⊤)]
  apply lintegral_mono_ae
  filter_upwards [ht] with x hx
  obtain ⟨u, U, hu, hU, hN⟩ := hx
  let L := weightedSobolevToL2 le_rfl U.1
  have hL := weightedRepresentation_of_distribution le_rfl hu hU
  have hp : ∀ᵐ v ∂volume, ‖f (t, x, v)‖ ≤ bracket x ^ (-α) * ‖L v‖ := by
    filter_upwards [hL] with v hv
    change ‖phaseVelocityWeight α ℓ (x, v) * F t (x, v)‖ ≤ bracket x ^ (-α) * ‖L v‖
    rw [hv, Complex.norm_real, norm_mul, norm_mul,
      Real.norm_of_nonneg (phaseVelocityWeight_pos α ℓ _).le,
      Real.norm_of_nonneg (bracket_rpow_nonneg _ _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (phaseVelocityWeight_le α ℓ (by linarith) _) (norm_nonneg _)
  have hle : eLpNorm (fun v => f (t, x, v)) 2 volume ≤
      ENNReal.ofReal (bracket x ^ (-α)) * ‖L‖ₑ := by
    rw [Lp.enorm_def]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hp 2
  have hn : ‖L‖ₑ ≤ ‖b t‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((BesselPotentialSpace.norm_toL2_le _ _).trans
      (hN.trans (le_abs_self _)))
  rw [← eLpNorm_two_sq, ← mul_pow]
  exact pow_le_pow_left' (hle.trans (mul_le_mul_right hn _)) 2

end KineticTheory.Boltzmann.AMUXY.ARMA
