import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.TraceWeakEquation
import PDEResearchLib.Toolkit.PDE.WeakSolutions.TestedWeakForm

/-! # From separated physical tests to an evolution trace

An abstract criterion for the weak equation of a `LinearEvolutionData` record. It is enough to check
the integrated weak equation on separated tests `η(t) L(v)`, with `η` a smooth scalar time cutoff
vanishing after `T` and `L(v)` ranging over a dense subset of the test space `V`.

## Main result

* `isWeakSolution_of_dense_separated_tests`: the separated identities on a dense range give
  `P.IsWeakSolution u₀ F u`.

The restriction of the modified weighted solution to the spatial graph
(`SpatialRestriction/WeakEquation.lean`) checks its spatial equation in this separated form.

## Proof outline

The framework weak equation is a statement about the dual-valued trace of `u`. For each fixed `v`
the separated identities say that `t ↦ ⟨u(t), L v⟩` has the expected weak time derivative. Smooth
cutoffs `η` vanishing after `T` determine a scalar weak equation, and by linearity and continuity in
the test the dense range of `L` determines the whole dual-valued trace.
-/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ContDiff ENNReal Topology

noncomputable section

namespace PDEResLib.LinearEvolutionData

variable {V W H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The integrated weak equation on separated tests `η(t) L(v)`, for smooth `η` vanishing after `T`
and `v` in a set with dense image `L`, gives the same dual-valued trace as the framework equation,
hence `P.IsWeakSolution u₀ F u`. -/
theorem isWeakSolution_of_dense_separated_tests (P : LinearEvolutionData V W H)
    {X : Type*} (L : X → V) (hL : DenseRange L)
    {u : ℝ → W} {F : ℝ → StrongDual ℝ W} {u₀ : H}
    (hu : MemLp u 2 P.μ) (hF : MemLp F 2 P.μ)
    (h : ∀ v : X, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∀ t, P.T ≤ t → η t = 0) →
      -∫ t in Ioo 0 P.T, P.gelfand.j (P.incWH (u t)) (L v) * deriv η t =
        η 0 * P.gelfand.j u₀ (L v) + ∫ t in Ioo 0 P.T, P.weakSolutionDeriv F u t (L v) * η t) :
    P.IsWeakSolution u₀ F u := by
  let R := InnerProductSpace.toDual ℝ V
  let q (t : ℝ) := P.gelfand.j (P.incWH (u t))
  let d := P.weakSolutionDeriv F u
  have hq : IntegrableOn q (Ioo 0 P.T) :=
    ((P.gelfand.j.comp P.incWH).comp_memLp' hu).integrable one_le_two
  have hd := P.integrable_weakSolutionDeriv hF hu
  have he := ae_eq_add_intervalIntegral_of_forall_weak_initial
    (S := range L) (hL.mono Submodule.subset_span)
    (R.symm.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hq)
    (R.symm.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hd)
    (q₀ := R.symm (P.gelfand.j u₀)) (by
      rintro v ⟨x, rfl⟩ η hη hEnd
      simpa only [Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        ContinuousLinearEquiv.coe_coe, R, InnerProductSpace.toDual_symm_apply] using
        h x η hη hEnd)
  apply P.isWeakSolution_of_tracePrimitive hu hF
  refine ⟨hd, ?_⟩
  filter_upwards [he, ae_restrict_mem measurableSet_Ioo] with t ht hI
  have hi : IntervalIntegrable d volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hI.1.le).2
      (hd.mono_set (Ioo_subset_Ioo_right hI.2.le))
  have hInt := R.symm.toContinuousLinearEquiv.toContinuousLinearMap.intervalIntegral_comp_comm hi
  change (∫ τ in 0..t, R.symm (d τ)) = R.symm (∫ τ in 0..t, d τ) at hInt
  apply R.symm.injective
  rw [map_add, ← hInt]
  exact ht

end PDEResLib.LinearEvolutionData
