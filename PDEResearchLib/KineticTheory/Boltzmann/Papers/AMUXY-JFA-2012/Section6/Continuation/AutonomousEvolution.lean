import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.EvolutionTrace

/-!
# Changing the horizon of an autonomous evolution equation

The continuation argument of Section 6.1 (p. 1000, after Proposition 6.5) restarts the local
solution of Theorem 5.5 repeatedly. The nonlinear problem with zero frozen input is autonomous: its
bilinear form does not depend on time. This file shows that the framework data of such a problem can
be transported to any other time horizon without changing the weak equation, and records the time
derivative of the trace as a function of the current state.

## Main results

* `autonomousRetime`, `autonomousRetime_weakSolutionDeriv`: the data on a new horizon.
* `autonomousDeriv`, `weakSolutionDeriv_eq_autonomousDeriv`: the trace derivative of an autonomous
  evolution as a function of the state.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace PDEResLib.LinearEvolutionData

variable {V W H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : LinearEvolutionData V W H)

/-- Change the time horizon while retaining the autonomous weak equation.
The Gårding constant in the energy term is chosen at an admissible time. -/
def autonomousRetime {S : ℝ} (hS : 0 < S)
    (hAut : ∀ t, P.gardingForm t = P.gardingForm 0) : LinearEvolutionData V W H := by
  haveI : NeZero P.μ := ⟨by
    intro hμ
    have hI := congrArg (fun m : Measure ℝ => m univ) hμ
    have hle : P.T ≤ 0 := by simpa [Real.volume_Ioo] using hI
    exact (not_le_of_gt P.T_pos) hle⟩
  let t := (P.gardingCoeff_nonneg.and P.garding).exists.choose
  have ht := (P.gardingCoeff_nonneg.and P.garding).exists.choose_spec
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 S)) := by
    apply isFiniteMeasure_restrict.2
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  exact { P with
    T := S
    T_pos := hS
    gardingForm := fun _ => P.gardingForm 0
    memLp_gardingForm := memLp_const (μ := volume.restrict (Ioo 0 S)) (P.gardingForm 0)
    gardingCoeff := fun _ => P.gardingCoeff t
    integrableOn_gardingCoeff := integrable_const (μ := volume.restrict (Ioo 0 S))
      (P.gardingCoeff t)
    gardingCoeff_nonneg := ae_of_all _ fun _ => ht.1
    garding := ae_of_all _ fun _ v => hAut t ▸ ht.2 v }

/-- Retiming preserves the autonomous derivative in the dual test space. -/
theorem autonomousRetime_weakSolutionDeriv {S : ℝ} (hS : 0 < S)
    (hAut : ∀ t, P.gardingForm t = P.gardingForm 0)
    (F : ℝ → StrongDual ℝ W) (u : ℝ → W) :
    (P.autonomousRetime hS hAut).weakSolutionDeriv F u = P.weakSolutionDeriv F u := by
  funext t
  unfold weakSolutionDeriv
  change _ + _ - P.gardingForm 0 (u t) = _ + _ - P.gardingForm t (u t)
  rw [hAut t]
  rfl


/-- The dual time derivative associated with one state of an autonomous evolution. -/
def autonomousDeriv (F : W → StrongDual ℝ W) (u : W) : StrongDual ℝ V :=
  P.weakSolutionDeriv (fun _ => F u) (fun _ => u) 0

/-- For an autonomous evolution with a state-dependent source `F ∘ u`, the dual time derivative of
the trace is `autonomousDeriv F` applied pointwise to the state. -/
theorem weakSolutionDeriv_eq_autonomousDeriv
    (hAut : ∀ t, P.gardingForm t = P.gardingForm 0) (F : W → StrongDual ℝ W) (u : ℝ → W) :
    P.weakSolutionDeriv (F ∘ u) u = P.autonomousDeriv F ∘ u := by
  funext t
  simp only [weakSolutionDeriv, autonomousDeriv, Function.comp_apply, hAut t]

end PDEResLib.LinearEvolutionData
