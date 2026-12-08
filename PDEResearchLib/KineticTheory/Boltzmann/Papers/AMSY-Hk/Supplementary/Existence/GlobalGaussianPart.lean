import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianMild
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Gaussian.Cutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianDecay
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.FormOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedGap
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.PhaseMacroProjection
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedMacroProjection

/-! # Construction of the Gaussian summand for a local weighted solution -/

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The Gaussian summand of a given local solution is the Volterra solution of (S2).
The polynomial summand is obtained by subtraction in the original weighted space. -/
theorem exists_gaussianPart {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {T : ℝ} (hT : 0 ≤ T) (S : C0Semigroup ℂ X) (hS : S.IsBound 1 0)
    (A : Y →L[ℂ] X) (E : X →L[ℂ] Y)
    {f : ℝ → Y} (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T))) :
    ∃ u : ℝ → X, ContinuousOn u (Icc 0 T) ∧ u 0 = 0 ∧
      ∀ t ∈ Icc 0 T,
        IntervalIntegrable (fun r => S (t - r) (A (f r - E (u r)))) volume 0 t ∧
        u t = ∫ r in (0 : ℝ)..t, S (t - r) (A (f r - E (u r))) := by
  let B := A.comp E
  have hF : IntegrableOn (fun r => A (f r)) (Icc 0 T) := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
    haveI : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
      isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
    exact ((A.comp_memLp' hf).mono_exponent (show (1 : ℝ≥0∞) ≤ ⊤ from le_top)).integrable le_rfl
  obtain ⟨u, hu, hEq⟩ := exists_gaussianVolterra S hS B hT hF
  refine ⟨u, hu, ?_, fun t ht => ?_⟩
  · simpa using (hEq 0 (left_mem_Icc.2 hT)).2
  · simpa only [B, map_sub, ContinuousLinearMap.comp_apply] using hEq t ht

end KineticTheory.Boltzmann.AMSY
