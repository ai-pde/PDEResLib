import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.EulerLagrange1D
import PDEResearchLib.Toolkit.ODE.CaratheodoryLpExistence
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Regularity.Contrib.B1.ParabolicRegularity

open MeasureTheory ENNReal Filter Topology NNReal

/-! # Abstract weak-limit tools

No PDE content: weak-to-CLM convergence and weak-limit identification over a bare real
Hilbert space (kept abstract so `InnerProductSpace.toDual` stays cheap - instantiate at
concrete Bochner spaces only at the point of use), the fundamental lemma of the calculus
of variations on `[0,T]`, and dominated-integrability helpers.
Used by `PDE.Methods.Galerkin.Parabolic.LimitPassage`. -/

/-- On a real Hilbert space a continuous linear functional is sequentially weakly continuous:
if `xₙ ⇀ a` weakly (`⟪xₙ, ψ⟫ → ⟪a, ψ⟫` for all `ψ`), then `Ψ xₙ → Ψ a`.  Proof: Riesz-represent
`Ψ` and test the weak convergence against the representative.  Kept abstract over `E` so
`InnerProductSpace.toDual` stays cheap (instantiating at concrete Bochner spaces is done later). -/
lemma clm_tendsto_of_weak {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Ψ : E →L[ℝ] ℝ) {x : ℕ → E} {a : E}
    (h : ∀ ψ : E, Tendsto (fun n => inner ℝ (x n) ψ) atTop (𝓝 (inner ℝ a ψ))) :
    Tendsto (fun n => Ψ (x n)) atTop (𝓝 (Ψ a)) :=
  _root_.GraduateBatchB1.Library.clm_tendsto_of_tendsto_inner Ψ h

/-- Finiteness of the restricted time measure on `[0,T]`. -/
instance isFiniteMeasure_restrict_Icc {T : ℝ} :
    IsFiniteMeasure (volume.restrict (Set.Icc (0:ℝ) T)) :=
  @_root_.CaratheodoryLp.Setup.isFiniteMeasure_restrict_Icc T
