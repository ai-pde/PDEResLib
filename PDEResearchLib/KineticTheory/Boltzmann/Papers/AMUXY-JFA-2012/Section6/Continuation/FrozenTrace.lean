import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.TraceWeakEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.AutonomousEvolution
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Iteration.IterationData

/-!
# The autonomous trace for the frozen-solver test space

The frozen solver of Section 5 produces, for the zero frozen input, framework data whose bilinear
form does not depend on time. This file records that fact and shows that the trace equation of a
solution is the same for every such record, so that local solutions produced on different horizons
and from different restart data satisfy one common trace equation.

## Main results

* `FrozenIterationData.autonomousForm`: the bilinear form is time independent.
* `FrozenIterationData.trace_eq`: all autonomous records give the same trace equation.
* `FrozenIterationData.autonomousRetime`: retiming keeps the record properties.
-/

open MeasureTheory PDEResLib Set
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => RegularizedTestSpace
local notation "H" => fun N M p => PhaseSobolevSpace (derivativeOrders N M)
  (ContinuousWeight.bracketRpow (Vel 3) ∘ p)
local notation "W" => fun K N M p => PhaseDissipationSpace K (derivativeOrders N M)
  (ContinuousWeight.bracketRpow (Vel 3) ∘ p)
local notation "Data" => fun K N M p => LinearEvolutionData (V N M p) (W K N M p) (H N M p)

variable {K : CollisionKernel 3} {N M : ℕ} {p : PhaseMultiIndex 3 3 → ℝ}
  {ht : IsTransportWeight p} {T c R : ℝ}
  {L₁ : W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ}
  {Γ : W K N M p →L[ℝ] W K N M p →L[ℝ] W K N M p →L[ℝ] ℝ}
  {P Q : Data K N M p}

/-- The record for the zero frozen input has a time-independent bilinear form. -/
theorem FrozenIterationData.autonomousForm
    (hP : FrozenIterationData ht T c R L₁ Γ 0 P) (t : ℝ) :
    P.gardingForm t = P.gardingForm 0 := by
  ext u v
  simp only [hP.form_eq, Pi.zero_apply]

/-- All autonomous records supplied by the frozen solver give the same
trace equation, whether the velocity weight is trivial or nontrivial. -/
theorem FrozenIterationData.trace_eq (hp : Antitone p)
    (hP : FrozenIterationData ht T c R L₁ Γ 0 P)
    (hQ : FrozenIterationData ht T c R L₁ Γ 0 Q) (F : ℝ → StrongDual ℝ (W K N M p))
    (u : ℝ → W K N M p) :
    P.gelfand.j = Q.gelfand.j ∧ P.weakSolutionDeriv F u = Q.weakSolutionDeriv F u := by
  obtain ⟨hInc, hSkew⟩ := frozenEvolutionData_sameTests hp ht P Q hP.inc_eq hQ.inc_eq
    hP.test_eq hQ.test_eq hP.skew_eq hQ.skew_eq
  constructor
  · ext x v
    simp only [GelfandTriple.j_apply, LinearEvolutionData.gelfand_ι, hP.test_eq, hQ.test_eq]
  · funext t
    have hForm : P.gardingForm t (u t) = Q.gardingForm t (u t) := by
      ext v
      rw [hP.form_eq, hQ.form_eq, hInc]
    simp only [LinearEvolutionData.weakSolutionDeriv, hInc, hSkew, hP.inc_eq, hQ.inc_eq, hForm]

/-- Moving an autonomous frozen record to a new horizon `S` gives again a frozen record on `(0, S)`.
-/
theorem FrozenIterationData.autonomousRetime
    (hP : FrozenIterationData ht T c R L₁ Γ 0 P) {S : ℝ} (hS : 0 < S) :
    let Q := P.autonomousRetime hS hP.autonomousForm
    FrozenIterationData ht S c (Q.backwardRate 0 0) L₁ Γ 0 Q := by
  intro Q
  refine ⟨rfl, hP.inc_eq, hP.test_eq, hP.garding_eq, le_rfl, hP.skew_eq, ?_⟩
  exact fun _ u v => hP.form_eq 0 u v

end KineticTheory.Boltzmann.AMUXY.JFA
