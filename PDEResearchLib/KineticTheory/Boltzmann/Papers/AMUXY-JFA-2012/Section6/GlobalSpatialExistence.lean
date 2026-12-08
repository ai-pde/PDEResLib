import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.SpatialRestart
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.GlobalEnergySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.GlobalRepresentative

/-!
# AMUXY JFA 2012, Theorem 1.4

Theorem 1.4 of the paper (p. 922): assume (1.2) with `γ + 2s ≤ 0`, `0 < s < 1`,
`γ > max{−3, −3/2 − 2s}` and `N ≥ 4`. There is `ε > 0` such that if `‖g₀‖_{H^N_x L²_v} ≤ ε`, then
(1.3) has a global solution `g ∈ L^∞([0, ∞); H^N_x L²_v)`.

## Proof outline

1. `exists_spatialRestart`: local existence (Theorem 5.5) with a common lifespan, and the modified
   energy of Proposition 6.5, nonincreasing in a small ball.
2. `exists_globalEvolution_of_local`: gluing the local segments on consecutive intervals.
3. `isWeakSolution_of_tracePrimitive` and `spatialNonlinearWeakSolution_physical_test`: on every
   finite interval the glued function is a framework weak solution, hence a physical weak solution.
4. `memLp_top_of_finiteHorizon_bound`: the energy bound on all finite intervals gives the
   `L^∞(0, ∞)` bound.

## Main results

* `IsPowerLawNonCutoff.globalExistence_L2`: Theorem 1.4.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))

/-- The representative of a spatial energy element is measurable. -/
private theorem measurable_spatialEnergyRepresentative {N : ℕ} (u : H N) :
    Measurable u.representative := by
  let a : PhaseDerivativeIndex (derivativeOrders N 0) := ⟨0, (derivativeOrders N 0).zero_mem⟩
  have hzero : u.representative = u.components a := by
    change phaseComponentRepresentative _ u.components a.val = _
    rw [phaseComponentRepresentative_apply]
    funext z
    change (bracket z.2 ^ (0 : ℝ))⁻¹ * u.components a z = _
    rw [Real.rpow_zero, inv_one, one_mul]
  rw [hzero]
  exact (Lp.stronglyMeasurable _).measurable

/-- AMUXY JFA 2012, Theorem 1.4. Small data in the spatial Sobolev energy
give a global physical weak solution with an essentially bounded energy. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.globalExistence_L2
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 4 ≤ N) :
    ∃ ε > 0, ∀ u₀ : H N, ‖u₀‖ ≤ ε →
      ∃ (g : ℝ × Phase → ℝ) (u : ℝ → W K N),
        (∀ T > 0, IsPhysicalWeakSolution K T u₀.representative (fun t z => g (t, z)) ∧
          (∀ᵐ t ∂volume.restrict (Ioo 0 T), (u t).toEnergy.representative =ᵐ[volume] fun z => g
            (t, z)) ∧
          MemLp u 2 (volume.restrict (Ioo 0 T))) ∧
        MemLp (fun t => (u t).toEnergy) ⊤ (volume.restrict (Ioi 0)) := by
  have hN' : 3 ≤ N := by omega
  obtain ⟨L₁, L₂, Γ, h₁, h₂, hΓ, T, R, ε, hT, hε, P, hP, E, hComp, hLocal⟩ :=
    hK.exists_spatialRestart hsoft hγ hN'
  refine ⟨ε / 2, by positivity, fun u₀ h₀ => ?_⟩
  have hInit : E u₀ ≤ ε ^ 2 / 2 := by
    have hSq := pow_le_pow_left₀ (norm_nonneg u₀) h₀ 2
    nlinarith only [(hComp u₀).2, hSq, sq_nonneg ε]
  let f (v : W K N) := Γ v v - L₂ v
  obtain ⟨u, hu⟩ := exists_globalEvolution_of_local
    PhaseDissipationSpace.toEnergy P.gelfand.j (P.autonomousDeriv f) f E hT hLocal u₀ hInit
  obtain ⟨g, hg, hRep⟩ := exists_globalSpatialJointRepresentative (fun S hS => (hu S hS).1)
  refine ⟨g, u, fun S hS => ?_, ?_⟩
  · let Q := P.autonomousRetime hS hP.autonomousForm
    have hQ := hP.autonomousRetime hS
    obtain ⟨hu₂, hf₂, hTrace, _⟩ := hu S hS
    refine ⟨⟨measurable_spatialEnergyRepresentative u₀, hg, fun φ => ?_⟩, hRep S hS, hu₂⟩
    have he : Q.IsWeakSolution u₀ (f ∘ u) u := by
      apply Q.isWeakSolution_of_tracePrimitive hu₂ hf₂
      change IsTracePrimitive 0 S (P.gelfand.j u₀) (fun t => P.gelfand.j (P.incWH (u t)))
        (Q.weakSolutionDeriv (f ∘ u) u)
      rw [hP.inc_eq, show Q.weakSolutionDeriv (f ∘ u) u = P.weakSolutionDeriv (f ∘ u) u from
        P.autonomousRetime_weakSolutionDeriv hS hP.autonomousForm (f ∘ u) u,
        P.weakSolutionDeriv_eq_autonomousDeriv hP.autonomousForm]
      exact hTrace
    exact spatialNonlinearWeakSolution_physical_test hK hsoft hγ hN' Q L₁ L₂ Γ hQ
      h₁ h₂ hΓ hu₂ hf₂ he (fun t z => g (t, z)) (fun t => hg.comp (by fun_prop)) (hRep S hS) φ
  · apply memLp_top_of_finiteHorizon_bound (M := 2 * ‖u₀‖)
    · exact fun S hS => (PhaseDissipationSpace.toEnergy.comp_memLp' (hu S hS).1).1
    · intro S hS
      filter_upwards [(hu S hS).2.2.2] with t ht
      nlinarith only [(hComp (u t).toEnergy).1, (hComp u₀).2, ht,
        norm_nonneg (u t).toEnergy, norm_nonneg u₀]

end KineticTheory.Boltzmann.AMUXY.JFA
