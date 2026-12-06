import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.SliceEnergy
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Weighted.Density

/-! # Velocity-weighted square integrability -/

open MeasureTheory PDEResLib TopologicalSpace
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- The density of the weighted phase-space measure with multiplier `⟨v⟩^p`. -/
def phaseL2Weight (p : ℝ) : ContinuousWeight (⊤ : Opens Phase) where
  toFun z := (bracket z.2 ^ p) ^ 2
  continuousOn := (((continuous_bracket_rpow p).comp continuous_snd).pow 2).continuousOn
  pos z _ := pow_pos (Real.rpow_pos_of_pos (bracket_pos z.2) p) _

/-- Velocity `L²` with multiplier `⟨v⟩^p`, in particular `p = s + γ / 2`. -/
abbrev WeightedVelocityL2 (p : ℝ) :=
  Lp ℝ 2 ((ContinuousWeight.bracketRpow (Vel 3) (2 * p)).measure volume)

/-- Phase `L²` with multiplier `⟨v⟩^p`. -/
abbrev WeightedPhaseL2 (p : ℝ) := Lp ℝ 2 ((phaseL2Weight p).measure volume)

/-- The weighted phase norm is the ordinary norm of the weighted function. -/
theorem eLpNorm_phaseL2Weight (p : ℝ) {f : Phase → ℝ} (_hf : Measurable f) :
    eLpNorm f 2 ((phaseL2Weight p).measure volume) =
      eLpNorm (fun z => bracket z.2 ^ p * f z) 2 volume := by
  rw [ContinuousWeight.measure_of_top]
  have h := eLpNorm_sqrt_smul (μ := (volume : Measure Phase))
    (phaseL2Weight p).continuous_of_top.measurable.aemeasurable
    (ae_of_all _ fun z => ((phaseL2Weight p).pos_of_top z).le) f
  simpa only [phaseL2Weight, Real.sqrt_sq (bracket_rpow_nonneg _ _), smul_eq_mul] using h.symm

end KineticTheory.Boltzmann.AMUXY.JFA
