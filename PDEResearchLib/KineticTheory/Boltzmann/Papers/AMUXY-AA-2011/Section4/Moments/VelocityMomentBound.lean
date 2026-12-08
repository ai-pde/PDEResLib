import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section2.VelocityEstimates
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Projection.PolynomialMomentExtension
/-! # Hard-potential Gaussian collision moments -/
open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap Topology
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
/-- Part I's Gaussian moment estimate at zero weights extends to the hard collision graph.
In (4.4) this allows both input factors of the moment to use ordinary velocity L². -/
theorem exists_hardVelocityMoment_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (i : MacroMomentIdx) {f g : V → ℝ},
      Measurable f → Measurable g → MemLp f 2 volume → MemLp g 2 volume →
      nonIsotropicEnergy K f ≠ ⊤ → nonIsotropicEnergy K g ≠ ⊤ →
      ‖collisionForm K f g (macroMomentSchwartz i)‖ₑ ≤
        C * (eLpNorm f 2 volume * eLpNorm g 2 volume) := by
  obtain ⟨C, hC, h⟩ := hK.exists_collisionForm_macroMoment_le 0 0
  obtain ⟨_, _, hForm⟩ := exists_hardCollisionForm_le hK hhard
  refine ⟨C, hC, fun i {f g} hf hg hf₂ hg₂ hfD hgD => ?_⟩
  let H := macroMomentSchwartz i
  have hH := hK.const_energy_approximation H
  obtain ⟨F, hF⟩ := hK.exists_energy_approximation hf hfD
  obtain ⟨G, hG⟩ := hK.exists_energy_approximation hg hgD
  have hp := (hForm hf hg H.continuous.measurable hfD hgD
    (hH.finite_energy 0)).1.tendsto_approximation hF hG hH
  have hp' := hp.congr fun n =>
    (hK.collisionForm_eq_smoothCollisionPairing (F n) (G n) H
      (hK.tendsto_symmetricPairing_schwartz (F n) (G n) H)).symm
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hF' := tendsto_eLpNorm_of_tendsto_eLpNorm_sub
    (fun n => (F n).continuous.aestronglyMeasurable) hf₂ (hF.lp_tendsto hf₂)
  have hG' := tendsto_eLpNorm_of_tendsto_eLpNorm_sub
    (fun n => (G n).continuous.aestronglyMeasurable) hg₂ (hG.lp_tendsto hg₂)
  have hlim := ENNReal.Tendsto.const_mul
    (ENNReal.Tendsto.mul hF' (Or.inr hg₂.eLpNorm_ne_top) hG' (Or.inr hf₂.eLpNorm_ne_top))
    (a := C) (Or.inr hC)
  apply le_of_tendsto_of_tendsto' hp'.enorm hlim
  intro n
  simpa only [Real.rpow_zero, one_mul, mul_assoc] using h i (F n) (G n)
end KineticTheory.Boltzmann.AMUXY.AA
