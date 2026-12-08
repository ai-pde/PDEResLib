import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Spatial.SpatialFrozen
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.SpatialPhysicalTest
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.JointLp

/-!
# Local physical solutions in the spatial Sobolev energy, Theorem 5.5

Theorem 5.5 of the paper (p. 989): under the assumptions of Theorem 1.4 and for `N ≥ 3`, there are
`ε₁, T > 0` such that if `‖g₀‖_{H^N_x L²_v} ≤ ε₁` then (1.3) has a solution
`g ∈ L^∞([0, T]; H^N_x L²_v) ∩ L²([0, T]; X^N)`.

The energy solution comes from the frozen iteration in `SpatialFrozen`. This file chooses a jointly
measurable representative in `(t, x, v)` and shows, through `SpatialPhysicalTest`, that it satisfies
the paper's physical weak equation.

## Main results

* `exists_spatialJointRepresentative`: a jointly measurable representative of the time-dependent
  order-zero field.
* `IsPowerLawNonCutoff.exists_localSpatialSolution`: Theorem 5.5.
-/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))

/-- The pure spatial graph's order-zero field has a jointly measurable
representative on the time interval. -/
theorem exists_spatialJointRepresentative {K : CollisionKernel 3} {N : ℕ}
    {μ : Measure ℝ} {u : ℝ → W K N} (hu : MemLp u 2 μ) :
    ∃ g : ℝ × Phase → ℝ, Measurable g ∧
      ∀ᵐ t ∂μ, (u t).toEnergy.representative =ᵐ[volume] fun z => g (t, z) := by
  letI : IsSeparable (volume : Measure Phase) := isSeparable_of_sigmaFinite _
  let a : PhaseDerivativeIndex (derivativeOrders N 0) := ⟨0, (derivativeOrders N 0).zero_mem⟩
  let J : W K N →L[ℝ] PhaseL2 3 3 :=
    (PiLp.proj _ _ a).comp ((PhaseSobolevSpace.componentsIsometry.toContinuousLinearMap).comp
      PhaseDissipationSpace.toEnergy)
  let G := (J.comp_memLp' hu).toLp (fun t => J (u t))
  let g := lpUncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) G
  refine ⟨g, (Lp.stronglyMeasurable g).measurable, ?_⟩
  filter_upwards [lpUncurry_apply_ae ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) G,
    (J.comp_memLp' hu).coeFn_toLp] with t ht hG
  change G t = J (u t) at hG
  rw [hG] at ht
  rw [← rawSpatialField_eq_representative]
  exact ht.symm

/-- AMUXY JFA 2012, Theorem 5.5 (p. 989): under the assumptions of Theorem 1.4 and for `N ≥ 3`,
there are `T, ε > 0` such that every `g₀` with `‖g₀‖_{H^N_x L²_v} ≤ ε` has a physical weak solution
`g` of (1.3) on `(0, T)`, represented by a graph field
`u ∈ L^∞([0, T]; H^N_x L²_v) ∩ L²([0, T]; X^N)`. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_localSpatialSolution
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) :
    ∃ T ε r : ℝ, 0 < T ∧ 0 < ε ∧ 0 < r ∧ ∀ u₀ : H N, ‖u₀‖ ≤ ε →
      ∃ (g : ℝ → Phase → ℝ) (u : ℝ → W K N),
        IsPhysicalWeakSolution K T u₀.representative g ∧
        (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), (u t).toEnergy.representative =ᵐ[volume] g t) ∧
        MemLp u 2 (volume.restrict (Ioo 0 T)) ∧
        phaseTimeEnergySize (volume.restrict (Ioo 0 T)) u ≤ ENNReal.ofReal r := by
  obtain ⟨L₁, L₂, Γ, h₁, h₂, hΓ, T, ε, r, R, hT, hε, hr, hP⟩ :=
    hK.exists_spatialNonlinearEnergySolution hsoft hγ hN
  refine ⟨T, ε, r, hT, hε, hr, fun u₀ hu₀ => ?_⟩
  obtain ⟨P, hp, u, hu, hF, he, hb⟩ := hP u₀ hu₀
  obtain ⟨g, hg, hrep⟩ := exists_spatialJointRepresentative hu
  refine ⟨fun t z => g (t, z), u, ?_, hp.measure_eq ▸ hrep, hp.measure_eq ▸ hu,
    hp.measure_eq ▸ hb⟩
  have h₀ : Measurable u₀.representative := by
    let a : PhaseDerivativeIndex (derivativeOrders N 0) := ⟨0, (derivativeOrders N 0).zero_mem⟩
    have hzero : u₀.representative = u₀.components a := by
      change phaseComponentRepresentative _ u₀.components a.val = _
      rw [phaseComponentRepresentative_apply]
      funext z
      change (bracket z.2 ^ (0 : ℝ))⁻¹ * u₀.components a z = _
      rw [Real.rpow_zero, inv_one, one_mul]
    rw [hzero]
    exact (Lp.stronglyMeasurable _).measurable
  refine ⟨h₀, hg, fun φ => ?_⟩
  have hφ := spatialNonlinearWeakSolution_physical_test hK hsoft hγ hN P L₁ L₂ Γ hp
    h₁ h₂ hΓ hu hF he (fun t z => g (t, z)) (fun t => hg.comp (by fun_prop)) hrep
    (hp.time_eq ▸ φ)
  rw [hp.measure_eq] at hφ
  cases hp.time_eq
  exact hφ

end KineticTheory.Boltzmann.AMUXY.JFA
