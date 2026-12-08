import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Projection.MacroTensor
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Forward.LowerMultipliers

/-! # Full top spatial components and microscopic lower spatial components

This file fixes the choice of energy components in the formalized (6.16). The paper's functional
`[g₂]²_N` uses `W̃^{ℓ-|β|} ∂^α_β g₂` for all `|α| + |β| ≤ N`. Here the top pure spatial components
`|α| = N` keep the full solution `g`. For them transport commutes with the derivative, and no
estimate of the macroscopic material derivative with `N + 1` spatial derivatives is needed (see
`README.md`).

## Main definitions and results

* `weightedEnergyComponent`: the selected energy coordinate, `(I - P)` composed with the coordinate
  projection below the top spatial order, and the plain coordinate at it.
* `weightedCollisionComponent`: the same selection in the collision graph.
* `norm_component_le_weightedEnergyComponent`: every full coordinate is controlled by the selected
  one plus the spatial energy.

## Implementation notes

Both selected components are continuous linear maps: into `L²(ℝ⁶)` on the energy, and into the
order-zero collision graph on the dissipation graph. The two choices are compatible
(`weightedCollisionComponent_toEnergy`).
-/

open PDEResLib

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "wt" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun N M p => PhaseSobolevSpace (derivativeOrders N M) (wt ∘ p)
local notation "W" => fun K N M p => PhaseDissipationSpace K (derivativeOrders N M) (wt ∘ p)
local notation "D" => phaseCollisionNorm

/-- At the top pure spatial order the weighted energy uses the full component. At lower spatial
orders it uses the microscopic component `(I - P)`. -/
def weightedEnergyComponent {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {N M : ℕ} {p : A → ℝ} (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a)
    (a : Ix (derivativeOrders N M)) : H N M p →L[ℝ] PhaseL2 3 3 :=
  if (∑ i, spatialPartIndex a.val i) < N then
    (phaseComponentCLM a).comp (ContinuousLinearMap.id ℝ _ - weightedMacroEnergy hK hp)
  else phaseComponentCLM a

/-- The associated selected component in the order-zero collision graph. -/
def weightedCollisionComponent {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {N M : ℕ} {p : A → ℝ} (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a)
    (a : Ix (derivativeOrders N M)) : W K N M p →L[ℝ] PlainCollisionGraph K :=
  if (∑ i, spatialPartIndex a.val i) < N then
    (PhaseDissipationSpace.plainComponentCLM a).comp (weightedMicroPart hK hp)
  else PhaseDissipationSpace.plainComponentCLM a

/-- The `L²` coordinate of the selected collision component is the selected energy component. -/
theorem weightedCollisionComponent_toEnergy
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {N M : ℕ} {p : A → ℝ} (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a)
    (a : Ix (derivativeOrders N M)) (u : W K N M p) :
    plainFieldL2 K (weightedCollisionComponent hK hp a u) =
      weightedEnergyComponent hK hp a u.toEnergy := by
  unfold weightedCollisionComponent weightedEnergyComponent
  split_ifs
  · change phaseComponentCLM a (weightedMicroPart hK hp u).toEnergy =
      phaseComponentCLM a (u.toEnergy - weightedMacroEnergy hK hp u.toEnergy)
    rw [weightedMacroEnergy_toEnergy]
    exact congrArg (phaseComponentCLM a) (map_sub PhaseDissipationSpace.toEnergy u _)
  · rfl

/-- Every full weighted energy coordinate is controlled by the selected coordinate and the
unweighted spatial energy. Below the top spatial order the full component is the selected one plus
the macroscopic component, which equals `spatialMacroComponentLift` of the spatial restriction
(`weightedMacroEnergy_component_eq_lift`). At the top order the two coincide. -/
theorem norm_component_le_weightedEnergyComponent
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {N M : ℕ} {p : A → ℝ} (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a)
    (a : Ix (derivativeOrders N M)) (u : H N M p) :
    ‖u.components a‖ ≤ ‖weightedEnergyComponent hK hp a u‖ +
      ‖spatialMacroComponentLift (p a.val) a‖ * ‖spatialEnergyRestriction hp u‖ := by
  unfold weightedEnergyComponent
  split_ifs
  · change ‖u.components a‖ ≤ ‖phaseComponentCLM a
      (u - weightedMacroEnergy hK hp u)‖ + _
    rw [map_sub]
    have he : u.components a = (u.components a - (weightedMacroEnergy hK hp u).components a) +
        (weightedMacroEnergy hK hp u).components a := (sub_add_cancel _ _).symm
    calc
      _ ≤ ‖u.components a - (weightedMacroEnergy hK hp u).components a‖ +
          ‖(weightedMacroEnergy hK hp u).components a‖ :=
        (congrArg norm he).le.trans (norm_add_le _ _)
      _ ≤ _ := by
        change ‖u.components a - (weightedMacroEnergy hK hp u).components a‖ +
          ‖(weightedMacroEnergy hK hp u).components a‖ ≤
          ‖u.components a - (weightedMacroEnergy hK hp u).components a‖ + _
        exact add_le_add le_rfl ((congrArg norm
          (weightedMacroEnergy_component_eq_lift hK hp u a)).le.trans
            ((spatialMacroComponentLift (p a.val) a).le_opNorm _))
  · exact le_add_of_nonneg_right (by positivity)

end KineticTheory.Boltzmann.AMUXY.JFA
