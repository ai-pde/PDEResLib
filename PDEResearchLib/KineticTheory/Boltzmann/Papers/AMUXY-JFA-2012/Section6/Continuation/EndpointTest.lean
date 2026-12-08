import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.EvolutionTrace

/-!
# The endpoint term at a continuation time

When a weak solution on `(0, T)` is restarted at an interior time `t₁`, the weak equation on
`(0, t₁)` acquires a terminal term `−⟨u(t₁), φ(t₁)⟩` that cancels against the initial term of the
next segment. This file computes that term from the trace of the solution.

## Main results

* `ae_integral_weakSolution_endpoint`: for almost every interior time, testing up to that time gives
  the initial pairing minus the pairing with the terminal trace.
-/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped RealInnerProductSpace

noncomputable section

namespace PDEResLib.LinearEvolutionData

variable {V W H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : LinearEvolutionData V W H)

/-- A test of a local solution up to an interior trace time gives the
initial pairing minus the pairing with the terminal trace. The terminal
term is the one that cancels when adjoining another local solution. -/
theorem ae_integral_weakSolution_endpoint
    {u₀ : H} {u : ℝ → W} {F : ℝ → StrongDual ℝ W} (hu : MemLp u 2 P.μ)
    (hF : MemLp F 2 P.μ) (h : P.IsWeakSolution u₀ F u) :
    ∀ᵐ t ∂P.μ, ∀ η : ℝ → V, ContDiff ℝ 1 η →
      (∫ τ in 0..t, -⟪P.incWH (u τ), P.ι (deriv η τ)⟫ -
        P.skewForm (η τ) (P.incWH (u τ)) + P.gardingForm τ (u τ) (η τ) -
        F τ (P.incVW (η τ))) =
        ⟪u₀, P.ι (η 0)⟫ - ⟪P.incWH (u t), P.ι (η t)⟫ := by
  have hPrim := P.ae_eq_weakSolutionTrace_primitive hF hu h
  filter_upwards [hPrim, ae_restrict_mem measurableSet_Ioo] with t ht htI η hη
  have he := P.integral_tracePrimitive_endpoint (P.integrable_weakSolutionDeriv hF hu)
    hPrim (Ioo_subset_Icc_self htI) hη
  rw [← ht] at he
  simpa only [adjointDual_apply, GelfandTriple.j_apply, gelfand_ι] using he


end PDEResLib.LinearEvolutionData
