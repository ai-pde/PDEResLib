import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.TraceTime

/-!
# Recovering the evolution equation from the time primitive

The converse of `EvolutionTrace`: if the trace of a time `L²` field is a primitive of the
dual-valued derivative of the weak equation, with the prescribed initial value, then the field is a
weak solution on the finite interval. The global solution is built from glued primitives and is
shown to be a weak solution on every finite interval this way.

## Main results

* `isWeakSolution_of_tracePrimitive`: the weak equation from the primitive.
-/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped RealInnerProductSpace

noncomputable section

namespace PDEResLib.LinearEvolutionData

open KineticTheory.Boltzmann.AMUXY.JFA

variable {V W H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : LinearEvolutionData V W H)

/-- The dual-valued time primitive, with the prescribed initial
trace, suffices for the weak equation on a finite interval. -/
theorem isWeakSolution_of_tracePrimitive
    {u₀ : H} {u : ℝ → W} {F : ℝ → StrongDual ℝ W} (hu : MemLp u 2 P.μ)
    (hF : MemLp F 2 P.μ)
    (h : IsTracePrimitive 0 P.T (P.gelfand.j u₀)
      (fun t => P.gelfand.j (P.incWH (u t))) (P.weakSolutionDeriv F u)) :
    P.IsWeakSolution u₀ F u := by
  intro η hη
  have he := P.integral_tracePrimitive_endpoint h.1 h.2
    (right_mem_Icc.2 P.T_pos.le) hη.1
  rw [intervalIntegral_eq_setIntegral_Ioo P.T_pos.le, hη.2 _ le_rfl, map_zero, sub_zero] at he
  have hMain : Integrable (fun τ => P.adjointDual η τ (u τ)) P.μ :=
    integrable_clm_apply_of_memLp (P.memLp_adjointDual hη) hu
  have hSource := P.integrable_source hF hη.1.continuous
  rw [integral_sub hMain hSource] at he
  simp only [adjointDual_apply, GelfandTriple.j_apply, gelfand_ι] at he
  unfold dataFunctional
  linarith


end PDEResLib.LinearEvolutionData
