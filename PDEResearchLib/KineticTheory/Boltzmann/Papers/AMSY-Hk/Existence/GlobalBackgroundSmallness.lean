import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseEnergyComponents
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedMoment

/-! # Pointwise-in-space smallness of the collision background -/

open MeasureTheory PDEResLib
open scoped NNReal ENNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

/-- For almost every `x` with respect to `μ`, the norm of `v x` is bounded above by the norm of
`v`. -/
private theorem ae_fibre_norm_le_essSup {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Position} (v : Lp E ⊤ μ) :
    ∀ᵐ x ∂μ, ‖v x‖ ≤ ‖v‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := (v : Position → E)) (μ := μ)] with x hx
  rw [Lp.norm_def, eLpNorm_exponent_top]
  exact ENNReal.toReal_mono (by simpa only [eLpNorm_exponent_top] using Lp.eLpNorm_ne_top v) hx

/-- The smallness used in Proposition 3.2 follows from the polynomial
phase norm by the spatial Sobolev embedding and velocity Cauchy–Schwarz. -/
theorem exists_ae_integrable_velocityMoment_le_phaseNorm {m₀ : ℝ≥0} {k p d : ℝ}
    (hpd : 3 / 2 + p < d) (hdk : d ≤ k - 2 * m₀) :
    ∃ C ≥ (0 : ℝ), ∀ f : WeightedJet 0 m₀ k, f.IsReal →
      ∀ᵐ x : Position ∂volume,
        Integrable (fun v => bracket v ^ p * f.perturbation x v) ∧
        (eLpNorm (fun v => bracket v ^ p * f.perturbation x v) 1 volume).toReal ≤ C * ‖f‖ := by
  obtain ⟨A, hA, hBound⟩ := exists_eLpNorm_weighted_one_le_two hpd
  let C := A.toReal * lowerBackgroundBound 0 hdk
  refine ⟨C, mul_nonneg ENNReal.toReal_nonneg (lowerBackgroundBound_pos 0 hdk).le,
    fun f hf => ?_⟩
  let G := lowerBackgroundComponent (s := 0) hdk f
  have hGnorm : ∀ᵐ x ∂(volume : Measure Position), ‖G x‖ ≤ ‖G‖ := by
    exact ae_fibre_norm_le_essSup
      (E := WeightedBesselPotentialSpace.realSubmodule (Vel 3) 0 d) (μ := volume) G
  have hGrep : ∀ᵐ x ∂(volume : Measure Position),
      (G x).val.toDistribution = (f.component none x).toDistribution :=
    ae_lowerBackgroundComponent hdk hf
  filter_upwards [hGrep, hGnorm] with x hx hG
  let g := (G x).val
  have hrep := velocityRepresentative_congr g (f.component none x) hx
  let q (v : Vel 3) := (velocityRepresentative g v).re
  have hq : (fun v => bracket v ^ p * f.perturbation x v) =ᵐ[volume]
      fun v => bracket v ^ p * q v :=
    hrep.symm.mono fun v hv => congrArg (fun z : ℂ => bracket v ^ p * z.re) hv
  have hg := ae_weightedVelocityReal d g
  have hNorm : (eLpNorm (fun v => bracket v ^ d * q v) 2 volume).toReal ≤ ‖g‖ := by
    rw [← eLpNorm_congr_ae hg, ← Lp.norm_def]
    exact ((weightedVelocityReal d).le_opNorm g).trans
      (by simpa using mul_le_mul_of_nonneg_right (norm_weightedVelocityReal_le d) (norm_nonneg g))
  have hfinite : eLpNorm (fun v => bracket v ^ d * q v) 2 volume ≠ ⊤ := by
    rw [← eLpNorm_congr_ae hg]
    exact Lp.eLpNorm_ne_top _
  have hqM : Measurable q := Complex.continuous_re.measurable.comp
    (measurable_velocityRepresentative g)
  have hqP : Measurable (fun v => bracket v ^ p * q v) :=
    ((continuous_bracket (E := Vel 3)).measurable.pow_const p).mul hqM
  refine ⟨(memLp_one_iff_integrable.1 ⟨hqP.aestronglyMeasurable,
    lt_of_le_of_lt (hBound hqM) (lt_top_iff_ne_top.2 (ENNReal.mul_ne_top hA hfinite))⟩).congr
      hq.symm, ?_⟩
  rw [eLpNorm_congr_ae hq]
  calc
    _ ≤ A.toReal * (eLpNorm (fun v => bracket v ^ d * q v) 2 volume).toReal := by
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hA hfinite) (hBound hqM)
    _ ≤ A.toReal * ‖g‖ := mul_le_mul_of_nonneg_left hNorm ENNReal.toReal_nonneg
    _ ≤ C * ‖f‖ := by
      exact (mul_le_mul_of_nonneg_left (hG.trans (lowerBackgroundComponent_norm_le hdk f))
        ENNReal.toReal_nonneg).trans_eq (mul_assoc ..).symm

/-- A bound for the real-valued first norm, retaining the original form used
in the polynomial energy estimate. -/
theorem exists_ae_velocityMoment_le_phaseNorm {m₀ : ℝ≥0} {k p d : ℝ}
    (hpd : 3 / 2 + p < d) (hdk : d ≤ k - 2 * m₀) :
    ∃ C ≥ (0 : ℝ), ∀ f : WeightedJet 0 m₀ k, f.IsReal →
      ∀ᵐ x : Position ∂volume,
        (eLpNorm (fun v => bracket v ^ p * f.perturbation x v) 1 volume).toReal ≤ C * ‖f‖ := by
  obtain ⟨C, hC, h⟩ := exists_ae_integrable_velocityMoment_le_phaseNorm hpd hdk
  exact ⟨C, hC, fun f hf => (h f hf).mono fun _ h => h.2⟩

end KineticTheory.Boltzmann.AMSY
