import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Interface.MacroProfileDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Projection.MacroCoefficientNorm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Interaction.SpatialInteractionFunctional

/-!
# Macroscopic splitting and interaction in the weighted phase spaces

The macro–micro decomposition `g = P g + (I − P) g` and the interaction functional of Section 6.1
are defined on the spatial graph. This file transfers them to the weighted mixed-derivative graphs
used for Theorem 1.5: the restriction to the spatial graph is injective and commutes with the
projection, and the interaction functional is tested through the restriction.

## Main results

* `spatialEnergyRestriction`, `spatialDissipationRestriction`: the restrictions to the spatial
  graph.
* `weightedMacroPart`, `weightedMicroPart`: the projections on the weighted graph.
* `weightedMacroInteractionBilin`: the interaction functional.
-/

open Filter MeasureTheory PDEResLib Set

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N M p => PhaseSobolevSpace (derivativeOrders N M) (w ∘ p)
local notation "W" => fun K N M p => PhaseDissipationSpace K (derivativeOrders N M) (w ∘ p)

/-- The spatial derivative set is contained in every mixed derivative set with the same total order.
-/
theorem spatialDerivativeOrders_subset (N M : ℕ) :
    (derivativeOrders N 0).indices ⊆ (derivativeOrders N M).indices :=
  fun _ ha => ⟨ha.1, ha.2.trans (Nat.zero_le M)⟩

/-- Restrict the mixed weighted energy to the unweighted spatial energy. -/
def spatialEnergyRestriction {N M : ℕ} {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a) :
    H N M p →L[ℝ] H N 0 (fun _ => 0) :=
  energyRestriction (spatialDerivativeOrders_subset N M) hp

/-- Restrict the mixed weighted graph to the unweighted spatial graph. -/
def spatialDissipationRestriction {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {N M : ℕ} {p : A → ℝ} (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a) :
    W K N M p →L[ℝ] W K N 0 (fun _ => 0) :=
  dissipationRestriction hK (spatialDerivativeOrders_subset N M) hp

/-- The energy part of the graph restriction is the energy restriction. -/
theorem spatialDissipationRestriction_toEnergy {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N M : ℕ} {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a) (u : W K N M p) :
    (spatialDissipationRestriction hK hp u).toEnergy = spatialEnergyRestriction hp u.toEnergy :=
  dissipationRestriction_toEnergy hK _ hp u

/-- The restriction to the spatial graph is injective. -/
theorem spatialDissipationRestriction_injective {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N M : ℕ} {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a) :
    Function.Injective (spatialDissipationRestriction hK hp (N := N) (M := M)) := by
  intro u v h
  apply PhaseDissipationSpace.toEnergy_injective
  apply energyRestriction_injective (spatialDerivativeOrders_subset N M) hp
  exact (spatialDissipationRestriction_toEnergy hK hp u).symm.trans
    ((congrArg PhaseDissipationSpace.toEnergy h).trans (spatialDissipationRestriction_toEnergy hK
      hp v))

section

variable {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {N M : ℕ} {p : A → ℝ}
  (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a)

/-- The macroscopic part of the restricted element lifts to the weighted graph. -/
private theorem exists_weightedMacroPart (u : W K N M p) :
    ∃ v : W K N M p, spatialDissipationRestriction hK hp v =
      spatialMacroPart hK (spatialDissipationRestriction hK hp u) := by
  let R := spatialDissipationRestriction hK hp (M := M)
  obtain ⟨v, hv, _⟩ := hK.exists_weightedMacroProfile p (R u).toEnergy
  refine ⟨v, PhaseDissipationSpace.toEnergy_injective (PhaseSobolevSpace.ext_ae ?_)⟩
  have hR : (R v).toEnergy.representative =ᵐ[volume] v.toEnergy.representative :=
    dissipationRestriction_representative hK _ hp v
  exact hR.trans (hv.trans (hK.exists_spatialMacroProjection_graph (R u)).choose_spec.1.symm)

/-- Gaussian macroscopic projection on the mixed-derivative weighted
collision graph. The restriction commutes with the spatial projection. -/
def weightedMacroPart : W K N M p →L[ℝ] W K N M p := by
  let R := spatialDissipationRestriction hK hp (M := M)
  let P := (spatialMacroPartCLM hK N).comp R
  let g (u : W K N M p) := (exists_weightedMacroPart hK hp u).choose
  have hg (u : W K N M p) : R (g u) = P u :=
    (exists_weightedMacroPart hK hp u).choose_spec
  have hi := spatialDissipationRestriction_injective hK hp (N := N) (M := M)
  let B : W K N M p →ₗ[ℝ] W K N M p :=
    { toFun := g
      map_add' := fun u v => hi (by rw [map_add, hg, hg, hg, map_add])
      map_smul' := fun c u => hi (by rw [RingHom.id_apply, map_smul, hg, hg, map_smul]) }
  refine ⟨B, B.continuous_of_isClosed_graph ?_⟩
  have hGraph : (B.graph : Set (W K N M p × W K N M p)) =
      {z | R z.2 = P z.1} := by
    ext z
    change z ∈ B.graph ↔ _
    rw [LinearMap.mem_graph_iff]
    change z.2 = g z.1 ↔ R z.2 = P z.1
    rw [← hg]
    exact hi.eq_iff.symm
  rw [hGraph]
  exact isClosed_eq (R.continuous.comp continuous_snd) (P.continuous.comp continuous_fst)

/-- The restriction of the weighted macroscopic part is the spatial macroscopic part. -/
theorem spatialDissipationRestriction_weightedMacroPart (u : W K N M p) :
    spatialDissipationRestriction hK hp (weightedMacroPart hK hp u) =
      spatialMacroPart hK (spatialDissipationRestriction hK hp u) :=
  (exists_weightedMacroPart hK hp u).choose_spec

/-- Microscopic projection in the same weighted collision space. -/
def weightedMicroPart : W K N M p →L[ℝ] W K N M p :=
  ContinuousLinearMap.id ℝ _ - weightedMacroPart hK hp

/-- The restriction of the weighted microscopic part is the spatial microscopic part. -/
theorem spatialDissipationRestriction_weightedMicroPart (u : W K N M p) :
    spatialDissipationRestriction hK hp (weightedMicroPart hK hp u) =
      spatialMicroPart hK (spatialDissipationRestriction hK hp u) := by
  change _ = spatialDissipationRestriction hK hp u - spatialMacroPart hK
    (spatialDissipationRestriction hK hp u)
  simp only [weightedMicroPart, sub_apply, ContinuousLinearMap.id_apply, map_sub,
    spatialDissipationRestriction_weightedMacroPart]

end

/-- The spatial interaction functional tested on a mixed weighted energy
space uses exactly the same coefficient and moment maps. -/
def weightedMacroInteractionBilin {N M : ℕ} {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a) (hN : 0 < N) (δ : ℝ) :
    H N M p →L[ℝ] H N M p →L[ℝ] ℝ :=
  momentInteractionPullback (spatialEnergyRestriction hp) (spatialMacroInteractionBilin hN δ)

end KineticTheory.Boltzmann.AMUXY.JFA
