import PDEResearchLib.KineticTheory.Foundations.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.Approximation
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Real

/-! # Density of compact velocity tests in the real weighted Sobolev spaces -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped SchwartzMap Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V

private theorem denseRange_compactVelocitySchwartz :
    DenseRange (Subtype.val : {f : S // HasCompactSupport (f : V → ℝ)} → S) := by
  intro f
  let χ : Besov.Cutoff V := Classical.choice inferInstance
  let F := SchwartzMap.postcompCLM Complex.ofRealCLM f
  let R := SchwartzMap.postcompCLM (E := V) Complex.reCLM
  let G (n : ℕ) := R (SchwartzMap.smulLeftCLM ℂ (χ.lowSchwartz n : V → ℂ) F)
  have hId : R F = f := by
    ext v
    simp [R, F]
  have hlim := (R.continuous.tendsto F).comp (χ.tendsto_smulLeft_lowSchwartz F)
  rw [hId] at hlim
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  have hc : HasCompactSupport (χ.low n) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : V) (2 ^ (n + 1))) fun x hx =>
      χ.low_eq_zero (le_of_lt (not_le.mp (mem_closedBall_zero_iff.not.mp hx)))
  have he : (G n : V → ℝ) = fun v => χ.low n v * f v := by
    ext v
    simp [G, R, F, SchwartzMap.smulLeftCLM_apply_apply (χ.lowSchwartz n).hasTemperateGrowth]
  have hG : HasCompactSupport (G n : V → ℝ) := he ▸ hc.mul_right
  exact mem_range_self (⟨G n, hG⟩ : {f : S // HasCompactSupport (f : V → ℝ)})

/-- Compactly supported real Schwartz tests are dense after the Sobolev embedding. -/
theorem denseRange_compactVelocitySobolev (s w : ℝ) :
    DenseRange (fun f : {f : S // HasCompactSupport (f : V → ℝ)} =>
      WeightedBesselPotentialSpace.ofRealSchwartzₗ s w f.1) := by
  have hc : Continuous (WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V) s w) := by
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.2
    apply (WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ s w 2).isometry.isEmbedding.continuous_iff.2
    change Continuous (fun f : S =>
      (WeightedBesselPotentialSpace.ofSchwartz (f.postcompCLM Complex.ofRealCLM) :
        WeightedBesselPotentialSpace V ℂ s w 2).toBessel)
    simp_rw [WeightedBesselPotentialSpace.toBessel_ofSchwartz]
    exact BesselPotentialSpace.continuous_ofSchwartz.comp
      ((SchwartzMap.smulLeftCLM ℂ (bracketWeight w)).continuous.comp
        (SchwartzMap.postcompCLM Complex.ofRealCLM).continuous)
  exact (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ s w).comp
    denseRange_compactVelocitySchwartz hc

end KineticTheory.Boltzmann.AMUXY.ARMA
