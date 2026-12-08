import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Iteration.IterationAssembly
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Forms.FrozenEnergyBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Spatial.CollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Spatial.LinearizedForms

/-!
# Frozen evolution in the spatial-only energy space, §5.2

This file specializes the Section 5 iteration to `H^N_x L²_v` (Section 5.2 of the paper, Proposition
5.4 and Theorem 5.5). The bilinear form of the frozen problem (5.1) is built from the spatial first
linearized form (coercivity (4.2)), the collision form of Proposition 4.3 and the source form of
Proposition 4.4. The energy bound is (5.8) of Proposition 5.4, and it does not depend on the
regularizing viscosity.

## Main results

* `IsPowerLawNonCutoff.exists_spatialFrozenEnergySolution`: the frozen equation with its energy
  bound.
* `IsPowerLawNonCutoff.exists_spatialNonlinearEnergySolution`: the local nonlinear spatial energy
  solution for small data.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "D" => phaseCollisionNorm
local notation "Ix" => PhaseDerivativeIndex
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (w ∘ (fun _ => 0))

/-- The spatial-only version of (5.1) in the abstract energy formulation
of §5.2, with its viscosity-independent energy bound. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_spatialFrozenEnergySolution
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L₁ L₂ : W K N →L[ℝ] W K N →L[ℝ] ℝ,
      ∃ Γ : W K N →L[ℝ] W K N →L[ℝ] W K N →L[ℝ] ℝ,
      (∀ f h : smoothCollisionCore,
        let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
        L₁ (L f) (L h) =
          ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.first.pairing K [] []
            (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val)) ∧
      (∀ f h : smoothCollisionCore,
        let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
        L₂ (L f) (L h) =
          ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.second.pairing K [] []
            (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val)) ∧
      (∀ f g h : smoothCollisionCore,
        let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
        Γ (L f) (L g) (L h) = ∑ a : Ix (derivativeOrders N 0), spatialEnergyCoreTerm hK a f g h) ∧
      ∀ {T : ℝ}, 0 < T → ∀ {f : ℝ → W K N},
      MemLp f 2 (volume.restrict (Ioo 0 T)) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(f t).toEnergy‖ ≤ ε) →
      ∀ u₀ : H N, ∃ P : LinearEvolutionData
          (RegularizedTestSpace N 0 (fun _ => 0)) (W K N) (H N),
        P.T = T ∧ P.incWH = PhaseDissipationSpace.toEnergy ∧
        P.ι = regularizedToEnergy N 0 (fun _ => 0) ∧ P.gardingConst = 1 / 60 ∧
        (∀ v u, -P.skewForm v (P.ι u) =
          ⟪regularizedTransport isTransportWeight_spatial u, P.ι v⟫) ∧
        (∀ t u v, P.gardingForm t u v = L₁ u (P.incVW v) - Γ (f t) u (P.incVW v)) ∧
        ∃ u : Lp (W K N) 2 P.μ,
          P.IsWeakSolution u₀ (fun t => -L₂ (f t)) u ∧
          (∀ᵐ t ∂P.μ, ‖(u t).toEnergy‖ ^ 2 ≤ P.energyBound u₀ (fun t => -L₂ (f t))) ∧
          (1 / 60 : ℝ) * (∫ t in Ioo 0 P.T, ‖u t‖ ^ 2) ≤
            P.energyBound u₀ (fun t => -L₂ (f t)) := by
  obtain ⟨C₁, hC₁, L₁, hL₁, hL₁core⟩ := hK.exists_spatialParticleEnergyForm hsoft N
  obtain ⟨_, _, L₂, _, hL₂core⟩ := hK.exists_spatialMixedEnergyForm hsoft N
  obtain ⟨C₂, hC₂, Γ, hΓ, hΓcore⟩ := hK.exists_spatialEnergyCollisionForm hsoft hγ hN
  let c : ℝ := 1 / 60
  have hc : 0 < c := by norm_num [c]
  refine ⟨c / (C₂ + 1), by positivity, L₁, L₂, Γ, hL₁core, hL₂core, hΓcore, ?_⟩
  intro T hT f hf hfsmall u₀
  have hd (u : W K N) : 3 * c * D u ^ 2 - C₁ * ‖u.toEnergy‖ ^ 2 ≤ L₁ u u := by
    rw [show 3 * c = 1 / 20 by norm_num [c]]
    exact hL₁ u
  obtain ⟨P, hPT, hPWH, hPi, hcP, _, _, hσ, hPF⟩ :=
    exists_frozenEvolutionData hK hsoft (fun _ _ _ => le_rfl) isTransportWeight_spatial
      (fun _ _ => by norm_num) hC₁ hC₂ hc L₁ Γ hd hΓ hT hf hfsmall
  have hF : MemLp (fun t => -L₂ (f t)) 2 P.μ := by
    change MemLp (fun t => -L₂ (f t)) 2 (volume.restrict (Ioo 0 P.T))
    rw [hPT]
    exact (L₂.comp_memLp' hf).neg
  obtain ⟨u, hu, he, hd⟩ := P.exists_weak_solution u₀ hF
  refine ⟨P, hPT, hPWH, hPi, hcP, hσ, hPF, u, hu, ?_, ?_⟩
  · simpa only [hPWH] using he
  · simpa only [hcP, c] using hd

/-- Small initial data give a local nonlinear spatial energy solution.
The collision maps retain their identities on the smooth core. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_spatialNonlinearEnergySolution
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) :
    ∃ L₁ L₂ : W K N →L[ℝ] W K N →L[ℝ] ℝ,
      ∃ Γ : W K N →L[ℝ] W K N →L[ℝ] W K N →L[ℝ] ℝ,
      (∀ f h : smoothCollisionCore,
        let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
        L₁ (L f) (L h) =
          ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.first.pairing K [] []
            (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val)) ∧
      (∀ f h : smoothCollisionCore,
        let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
        L₂ (L f) (L h) =
          ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.second.pairing K [] []
            (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val)) ∧
      (∀ f g h : smoothCollisionCore,
        let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
        Γ (L f) (L g) (L h) = ∑ a : Ix (derivativeOrders N 0), spatialEnergyCoreTerm hK a f g h) ∧
      ∃ T δ r R : ℝ, 0 < T ∧ 0 < δ ∧ 0 < r ∧ ∀ u₀ : H N, ‖u₀‖ ≤ δ →
        ∃ P : LinearEvolutionData (RegularizedTestSpace N 0 (fun _ => 0)) (W K N) (H N),
          FrozenIterationData isTransportWeight_spatial T (1 / 60) R L₁ Γ 0 P ∧
          ∃ u : ℝ → W K N, MemLp u 2 P.μ ∧
            MemLp (fun t => Γ (u t) (u t) - L₂ (u t)) 2 P.μ ∧
            P.IsWeakSolution u₀ (fun t => Γ (u t) (u t) - L₂ (u t)) u ∧
            phaseTimeEnergySize P.μ u ≤ ENNReal.ofReal r := by
  obtain ⟨C₁, hC₁, L₁, hL₁, hL₁core⟩ := hK.exists_spatialParticleEnergyForm hsoft N
  obtain ⟨C₃, hC₃, L₂, hL₂, hL₂core⟩ := hK.exists_spatialMixedEnergyForm hsoft N
  obtain ⟨C₂, hC₂, Γ, hΓ, hΓcore⟩ := hK.exists_spatialEnergyCollisionForm hsoft hγ hN
  refine ⟨L₁, L₂, Γ, hL₁core, hL₂core, hΓcore, ?_⟩
  apply exists_nonlinearEnergySolution hK hsoft (fun _ _ _ => le_rfl) isTransportWeight_spatial
    (fun _ _ => by norm_num) hC₁ hC₂ hC₃ (by norm_num) L₁ L₂ Γ ?_ hL₂ hΓ
  intro u
  simpa only [show (3 : ℝ) * (1 / 60) = 1 / 20 by norm_num] using hL₁ u

end KineticTheory.Boltzmann
