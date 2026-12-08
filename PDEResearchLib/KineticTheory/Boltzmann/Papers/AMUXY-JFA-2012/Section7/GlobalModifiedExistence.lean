import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.ModifiedRestart
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.GlobalContinuation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.GlobalEnergySpace

/-! # AMUXY JFA 2012, Theorem 1.5

This file proves Theorem 1.5 of the paper (p. 922): for a kernel satisfying (1.2) with `γ + 2s ≤ 0`,
`0 < s < 1` and `γ > max {-3, -3/2 - 2s}`, and for `N ≥ 4`, `ℓ ≥ N`, every initial datum that is
small in the modified weighted space `H̃^N_ℓ(ℝ⁶)` has a global solution of (1.3). The conclusion is
stated as in `README.md`: one jointly measurable field `g` that satisfies the physical weak equation
`IsPhysicalWeakSolution` on every finite horizon, together with an energy curve `u` in the mixed
collision graph `B̃^N_ℓ` that represents `g`, is square integrable on each `(0, T)` and is
essentially bounded in `H̃^N_ℓ` on `(0, ∞)`.

## Main result

* `IsPowerLawNonCutoff.globalExistence_classical`: Theorem 1.5.

## Proof outline

The paper concludes "in a standard way" from the local existence of Remark 5.3 and the global
weighted energy estimate of Proposition 6.7 (p. 1006). Here:

1. `IsPowerLawNonCutoff.exists_modifiedRestart` (in `ModifiedRestart.lean`) supplies a uniform
   restart time `T` on a sublevel set `{E ≤ e}` of an energy `E` comparable to `‖·‖²_{H̃^N_ℓ}`, with
   `E` bounded by its initial value along each segment.
2. `exists_globalEvolution_of_local` glues the segments into one global curve `u`.
3. `exists_globalModifiedJointRepresentative` gives a jointly measurable representative `g`.
4. On each horizon the curve solves the framework equation, and
   `IsPowerLawNonCutoff.modifiedNonlinearWeakSolution_physical_test` converts it into the physical
   weak formulation of (1.3).
5. The bound `m ‖u(t)‖² ≤ E(u(t)) ≤ e` gives the essential bound on `(0, ∞)`.

The smallness radius is `ε = √(e / M)`, where `M` is the upper comparison constant of `E`.

## Organization of the Section 7 folder

The folder formalizes §6.2 of the paper (pp. 1000–1006) together with the local existence of Remark
5.3 in the modified spaces.

* `ModifiedTestSpace.lean`, `ModifiedLocalSolution.lean`: Remark 5.3, the local solution in `H̃^N_ℓ`
  with `N ≥ 4`.
* `Background/`: Proposition 4.7, the trilinear estimate in the modified weighted graph, including
  the differentiated version of Theorem 1.2 and the sharp weight commutator.
* `Adjoint/`: the weighted Riesz lift of compact physical tests, and the identification of the
  energy forms on it with the pairings of (1.3).
* `WeightedPhysicalForms.lean`, `WeightedPhysicalTest.lean`, `WeightedRepresentative.lean`: the
  physical weak equation for the local solution.
* `SpatialRestriction/`: the restriction to the unweighted spatial space of Section 6.1, which
  supplies the unweighted energy `ℰ_N` and the moment equations.
* `Components/`: the equation and energy identity for one weighted derivative.
* `Energy/`: the estimates (6.12)–(6.16) for the terms `D`, `K₁`–`K₅`, and their combination into
  Proposition 6.7 (`Energy/Balance/ModifiedEnergyControl.lean`).
* `WeightedContinuation.lean`, `ModifiedRestart.lean`: the continuation argument.
-/

open Filter MeasureTheory PDEResLib Set

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "pw" => modifiedWeightExponent
local notation "W" => fun K n s γ ℓ => MixedDerivativeGraph K n |2 * s + γ| ℓ
local notation "H" => fun n s γ ℓ => PhaseSobolevSpace (derivativeOrders n n)
  (ContinuousWeight.bracketRpow (Vel 3) ∘ pw s γ ℓ)

/-- AMUXY JFA 2012, Theorem 1.5 (p. 922). Small data in the modified weighted space `H̃^N_ℓ` give
one jointly measurable global solution `g` of the physical weak formulation of (1.3) on every finite
horizon. Its energy curve in the collision graph `B̃^N_ℓ` is square integrable on each `(0, T)` and
essentially bounded in `H̃^N_ℓ` on `(0, ∞)`. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.globalExistence_classical
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {n : ℕ} (hn : 4 ≤ n) {ℓ : ℝ} (hℓ : (n : ℝ) ≤ ℓ) :
    ∃ ε > 0, ∀ u₀ : H n s γ ℓ, ‖u₀‖ ≤ ε →
      ∃ (g : ℝ × Phase → ℝ) (u : ℝ → W K n s γ ℓ),
        (∀ T > 0, IsPhysicalWeakSolution K T u₀.representative (fun t z => g (t, z)) ∧
          (∀ᵐ t ∂volume.restrict (Ioo 0 T), (u t).toEnergy.representative =ᵐ[volume] fun z => g
            (t, z)) ∧
          MemLp u 2 (volume.restrict (Ioo 0 T))) ∧
        MemLp (fun t => (u t).toEnergy) ⊤ (volume.restrict (Ioi 0)) := by
  obtain ⟨L₁, L₂, Γ, h₁, h₂, hΓ, T, R, e, m, M, hT, he, hm, hM, P, hP, E, hComp, hLocal⟩ :=
    hK.exists_modifiedRestart hsoft hγ hn hℓ
  let ε := Real.sqrt (e / M)
  have hε : 0 < ε := Real.sqrt_pos.mpr (div_pos he hM)
  have hε₀ : M * ε ^ 2 = e := by
    dsimp only [ε]
    rw [Real.sq_sqrt (div_nonneg he.le hM.le), mul_div_cancel₀ _ hM.ne']
  refine ⟨ε, hε, fun u₀ h₀ => ?_⟩
  have hInit : E u₀ ≤ e := (hComp u₀).2.trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₀ 2) hM.le).trans_eq hε₀)
  let f (v : W K n s γ ℓ) := Γ v v - L₂ v
  obtain ⟨u, hu⟩ := exists_globalEvolution_of_local
    PhaseDissipationSpace.toEnergy P.gelfand.j (P.autonomousDeriv f) f E hT hLocal u₀ hInit
  obtain ⟨g, hg, hRep⟩ := exists_globalModifiedJointRepresentative hK hℓ
    (fun S hS => (hu S hS).1)
  refine ⟨g, u, fun S hS => ?_, ?_⟩
  · let Q := P.autonomousRetime hS hP.autonomousForm
    have hQ := hP.autonomousRetime hS
    obtain ⟨hu₂, hf₂, hTrace, _⟩ := hu S hS
    refine ⟨⟨measurable_modifiedEnergyRepresentative u₀, hg, fun φ => ?_⟩, hRep S hS, hu₂⟩
    have hSol : Q.IsWeakSolution u₀ (f ∘ u) u := by
      apply Q.isWeakSolution_of_tracePrimitive hu₂ hf₂
      have hd : Q.weakSolutionDeriv (f ∘ u) u = P.autonomousDeriv f ∘ u :=
        (P.autonomousRetime_weakSolutionDeriv hS hP.autonomousForm (f ∘ u) u).trans
          (P.weakSolutionDeriv_eq_autonomousDeriv hP.autonomousForm f u)
      change IsTracePrimitive 0 S (P.gelfand.j u₀) (P.gelfand.j ∘ P.incWH ∘ u)
        (Q.weakSolutionDeriv (f ∘ u) u)
      have hj : P.gelfand.j ∘ P.incWH ∘ u = P.gelfand.j ∘ PhaseDissipationSpace.toEnergy ∘ u := by
        funext t
        exact congrArg (P.gelfand.j ·) (congrArg (fun L => L (u t)) hP.inc_eq)
      exact (congrArg₂ (IsTracePrimitive 0 S (P.gelfand.j u₀)) hj hd).mpr hTrace
    exact hK.modifiedNonlinearWeakSolution_physical_test hsoft hγ (by omega) hℓ Q L₁ L₂ Γ hQ
      h₁ h₂ hΓ hu₂ hf₂ hSol (fun t z => g (t, z)) (fun t => hg.comp (by fun_prop)) (hRep S hS) φ
  · apply memLp_top_of_finiteHorizon_bound (M := Real.sqrt (e / m))
    · exact fun S hS => (PhaseDissipationSpace.toEnergy.comp_memLp' (hu S hS).1).1
    · intro S hS
      filter_upwards [(hu S hS).2.2.2] with t ht
      have hNorm : ‖(u t).toEnergy‖ ^ 2 ≤ e / m :=
        (le_div_iff₀ hm).2 (by nlinarith only [(hComp (u t).toEnergy).1, ht, hInit])
      exact le_trans (le_of_eq (Real.sqrt_sq (norm_nonneg (u t).toEnergy)).symm)
        (Real.sqrt_le_sqrt hNorm)

end KineticTheory.Boltzmann.AMUXY.JFA
