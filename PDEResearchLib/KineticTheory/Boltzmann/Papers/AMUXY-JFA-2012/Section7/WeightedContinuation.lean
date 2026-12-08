import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.WeightedRepresentative
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.GlobalRepresentative
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.FrozenTrace

/-! # Autonomous trace and joint representatives for weighted continuation

Two inputs for the continuation argument that proves Theorem 1.5 from the local result of Remark
5.3.

## Main results

* `modifiedNonlinearSolution_trace`: a weak solution built from one set of frozen data is a trace
  primitive for the autonomous derivative of any other set of frozen data with the same forms. This
  lets segments built at different restarts be compared with one fixed reference.
* `exists_globalModifiedJointRepresentative`: a curve in the mixed graph that is locally square
  integrable in time has one jointly measurable representative `g(t, z)`. The proof restricts the
  curve to its unweighted spatial components, using `ℓ ≥ N`, and reuses the Section 6
  representative.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun n p => PhaseSobolevSpace (derivativeOrders n n) (w ∘ p)
local notation "W" => MixedDerivativeGraph
local notation "pw" => modifiedWeightExponent
local notation "Data" => fun K n s γ ℓ =>
  LinearEvolutionData (RegularizedTestSpace n n (pw s γ ℓ)) (W K n |2 * s + γ| ℓ) (H n (pw s γ ℓ))

/-- The autonomous trace of a weighted local solution agrees with the reference data used at
restarts. A solution for the frozen data `Q` is a trace primitive for the autonomous derivative of
`P`, because both records carry the same forms `L₁`, `L₂`, `Γ`. The frozen records `P` and `Q` have
the same Gelfand data and trace (`FrozenIterationData.trace_eq`), and the weak-solution derivative
of `Q` is the autonomous derivative of `P`. -/
theorem modifiedNonlinearSolution_trace {K : CollisionKernel 3} {n : ℕ} {s γ ℓ : ℝ}
    (P Q : Data K n s γ ℓ) {T c R : ℝ}
    (L₁ L₂ : W K n |2 * s + γ| ℓ →L[ℝ] W K n |2 * s + γ| ℓ →L[ℝ] ℝ)
    (Γ : W K n |2 * s + γ| ℓ →L[ℝ] W K n |2 * s + γ| ℓ →L[ℝ]
      W K n |2 * s + γ| ℓ →L[ℝ] ℝ)
    (hP : FrozenIterationData (isTransportWeight_modified s γ ℓ) T c R L₁ Γ 0 P)
    (hQ : FrozenIterationData (isTransportWeight_modified s γ ℓ) T c R L₁ Γ 0 Q)
    {v : H n (pw s γ ℓ)} {u : ℝ → W K n |2 * s + γ| ℓ}
    (hu : MemLp u 2 Q.μ) (hF : MemLp (fun t => Γ (u t) (u t) - L₂ (u t)) 2 Q.μ)
    (hSol : Q.IsWeakSolution v (fun t => Γ (u t) (u t) - L₂ (u t)) u) :
    let f (x : W K n |2 * s + γ| ℓ) := Γ x x - L₂ x
    IsTracePrimitive 0 T (P.gelfand.j v) (P.gelfand.j ∘ PhaseDissipationSpace.toEnergy ∘ u)
      (P.autonomousDeriv f ∘ u) := by
  intro f
  obtain ⟨hj, hr⟩ := hQ.trace_eq (antitone_modifiedWeightExponent s γ ℓ) hP (f ∘ u) u
  have hDeriv : Q.weakSolutionDeriv (f ∘ u) u = P.autonomousDeriv f ∘ u :=
    hr.trans (P.weakSolutionDeriv_eq_autonomousDeriv hP.autonomousForm f u)
  have hJ : P.gelfand.j ∘ PhaseDissipationSpace.toEnergy ∘ u =
      Q.gelfand.j ∘ Q.incWH ∘ u := by
    funext t
    exact (congrArg (fun J => J ((u t).toEnergy)) hj.symm).trans
      (congrArg (Q.gelfand.j ·) (congrArg (fun E => E (u t)) hQ.inc_eq.symm))
  have h₀ := congrArg (fun J => J v) hj
  have hTrace : IsTracePrimitive 0 T (Q.gelfand.j v) (Q.gelfand.j ∘ Q.incWH ∘ u)
      (Q.weakSolutionDeriv (f ∘ u) u) :=
    ⟨hQ.time_eq ▸ Q.integrable_weakSolutionDeriv hF hu,
      hQ.measure_eq ▸ Q.ae_eq_weakSolutionTrace_primitive hF hu hSol⟩
  have he := congrArg₂ (fun x y => IsTracePrimitive 0 T x y (Q.weakSolutionDeriv (f ∘ u) u))
    h₀ hJ.symm
  exact (congrArg (IsTracePrimitive 0 T (P.gelfand.j v)
    (P.gelfand.j ∘ PhaseDissipationSpace.toEnergy ∘ u)) hDeriv).mp (he.mp hTrace)

/-- The restriction to the unweighted spatial components, valid since `ℓ ≥ N`, supplies one
measurable representative `g(t, z)` for the weighted solution on all finite time intervals. The
representative is `exists_globalSpatialJointRepresentative` of Section 6, applied to the spatial
restriction, together with `dissipationRestriction_representative`. -/
theorem exists_globalModifiedJointRepresentative {K : CollisionKernel 3} {n : ℕ} {s γ ℓ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hℓ : (n : ℝ) ≤ ℓ)
    {u : ℝ → W K n |2 * s + γ| ℓ}
    (hu : ∀ T > 0, MemLp u 2 (volume.restrict (Ioo 0 T))) :
    ∃ g : ℝ × Phase → ℝ, Measurable g ∧ ∀ T > 0,
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), (u t).toEnergy.representative =ᵐ[volume]
        fun z => g (t, z) := by
  let h₀ := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
  let R := spatialDissipationRestriction hK h₀ (M := n)
  obtain ⟨g, hg, hRep⟩ := exists_globalSpatialJointRepresentative
    (fun T hT => R.comp_memLp' (hu T hT))
  refine ⟨g, hg, fun T hT => ?_⟩
  filter_upwards [hRep T hT] with t ht
  exact (dissipationRestriction_representative hK _ h₀ (u t)).symm.trans ht

end KineticTheory.Boltzmann.AMUXY.JFA
