import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Adjoint.CoreAdjoint
import PDEResearchLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.Approximation

/-!
# Compact test functions are dense among Schwartz phase functions

The physical weak equation is first proved for Schwartz tests that are exact lifts of energy tests,
and then for compactly supported smooth tests. To move between the two classes, this file records
that smooth compactly supported phase fields are dense in the Schwartz topology, using the
Littlewood–Paley approximation of the Toolkit. Working in the Schwartz topology lets the same cutoff
sequence converge both before and after the differential test adjoint is applied.

## Main results

* `denseRange_compactCoreSchwartz`: density of the compact smooth core in the Schwartz space.
-/

open Filter Metric PDEResLib Set SchwartzMap Topology
open scoped ContDiff

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Smooth compact fields are dense in Schwartz topology. Using this
topology makes the same cutoff work before and after the test adjoint. -/
theorem denseRange_compactCoreSchwartz : DenseRange compactCoreSchwartz := by
  intro f
  let E := WithLp 2 Phase
  let e : E ≃L[ℝ] Phase := WithLp.prodContinuousLinearEquiv 2 ℝ _ _
  let χ : Besov.Cutoff E := Classical.choice inferInstance
  have hc (n : ℕ) : HasCompactSupport (χ.low n ∘ e.symm) := by
    have h : HasCompactSupport (χ.low n) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : E) (2 ^ (n + 1))) fun x hx =>
        χ.low_eq_zero (le_of_lt (not_le.mp (mem_closedBall_zero_iff.not.mp hx)))
    exact h.comp_homeomorph e.symm.toHomeomorph
  let g (n : ℕ) : smoothCollisionCore :=
    ⟨fun z => χ.low n (e.symm z) * f z,
      ((χ.contDiff_low n).comp e.symm.contDiff).mul (f.smooth ⊤), (hc n).mul_right⟩
  let F : 𝓢(E, ℂ) := postcompCLM Complex.ofRealCLM (compCLMOfContinuousLinearEquiv ℝ e f)
  let R : 𝓢(E, ℂ) →L[ℝ] 𝓢(Phase, ℝ) :=
    (compCLMOfContinuousLinearEquiv ℝ e.symm).comp (postcompCLM Complex.reCLM)
  have hlim := (R.continuous.tendsto F).comp (χ.tendsto_smulLeft_lowSchwartz F)
  have hEq (n : ℕ) : R (smulLeftCLM ℂ (χ.lowSchwartz n : E → ℂ) F) =
      compactCoreSchwartz (g n) := by
    ext z
    simp [R, F, smulLeftCLM_apply_apply (χ.lowSchwartz n).hasTemperateGrowth,
      compactCoreSchwartz, g, Complex.mul_re]
  have hId : R F = f := by ext z; simp [R, F]
  rw [hId] at hlim
  exact mem_closure_of_tendsto (hlim.congr fun n => hEq n) (Eventually.of_forall fun n =>
    mem_range_self (g n))

end KineticTheory.Boltzmann.AMUXY.JFA
