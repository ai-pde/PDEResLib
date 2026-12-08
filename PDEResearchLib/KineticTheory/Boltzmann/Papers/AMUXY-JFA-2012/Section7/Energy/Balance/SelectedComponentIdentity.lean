import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Balance.WeightedComponentWork
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.SpatialRestriction.SpatialEnergy

import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDerivatives.LaplacianHessian

/-! # The weighted energy identity for the chosen components

For each index `a = (α, β)`, the selected component is the full component `W̃^{ℓ-|β|} ∂^α g` if
`|α| = N` and `β = 0`, and the microscopic component `W̃^{ℓ-|β|} ∂^α_β g₂` otherwise. This file
proves the integrated energy identity `‖Eₐ(t)‖² = ‖Eₐ(0)‖² + 2 ∫₀ᵗ work` for it.

The two cases come from `Components/SolutionEnergy.lean` (full component) and
`MicroscopicComponentEnergy.lean` (microscopic component). The paper only treats `g₂`. Its estimate
of `K₃` assumes `|α| ≤ N - 1`, while (6.12) also contains `|α| = N, β = 0`. Using the full solution
at that order makes transport commute with the projection, as recorded in `README.md`.

## Main result

* `IsPowerLawNonCutoff.modifiedSolution_selectedComponentEnergy`.

## Implementation notes

The work is integrable on `(0, T)`. Each part is continuous on the graph and bounded by a multiple
of the square of the graph norm, using the cap on the energy for the nonlinear part, and
`u ∈ L²_t`.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "Ix" => PhaseDerivativeIndex
local notation "X" => smoothCollisionCore
local notation "P" => PlainCollisionGraph
local notation "J" => plainFieldL2
local notation "pw" => modifiedWeightExponent
local notation "W" => fun K n s γ ℓ => MixedDerivativeGraph K n |2 * s + γ| ℓ
local notation "H" => fun n s γ ℓ => PhaseSobolevSpace (derivativeOrders n n)
  (ContinuousWeight.bracketRpow (Vel 3) ∘ pw s γ ℓ)
local notation "Data" => fun K n s γ ℓ => LinearEvolutionData (RegularizedTestSpace n n (pw s γ ℓ))
  (W K n s γ ℓ) (H n s γ ℓ)

/-- The component energy is the square of the full coordinate at the top spatial order and of the
microscopic coordinate at the other orders. It satisfies `‖Eₐ(t)‖² = ‖Eₐ(0)‖² + 2 ∫₀ᵗ work`, with
integrable work, given the moment primitives of Section 6.1. At the top order the identity is
`modifiedSolution_componentEnergy`. Below it, it is `microscopicComponentEnergy_eq` applied to the
tested component equation. In both cases the linearized parts act on the selected input, by
`modifiedLinearizedDerivative_macro_eq_zero`. -/
theorem NonCutoff.IsPowerLawNonCutoff.modifiedSolution_selectedComponentEnergy
    {K : CollisionKernel 3} {s γ ℓ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {n : ℕ} (hn : 3 ≤ n) (hℓ : (n : ℝ) ≤ ℓ)
    (Q : Data K n s γ ℓ) {T c R : ℝ}
    (A B : W K n s γ ℓ →L[ℝ] W K n s γ ℓ →L[ℝ] ℝ)
    (Γ : W K n s γ ℓ →L[ℝ] W K n s γ ℓ →L[ℝ] W K n s γ ℓ →L[ℝ] ℝ)
    (hQ : FrozenIterationData (isTransportWeight_modified s γ ℓ) T c R A Γ 0 Q)
    (hA : ∀ f h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
      A (L f) (L h) = ∑ a : Ix (derivativeOrders n n),
        FixedCollisionInput.first.energyComponentCore hK a.val (pw s γ ℓ a.val) f h)
    (hB : ∀ f h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
      B (L f) (L h) = ∑ a : Ix (derivativeOrders n n),
        FixedCollisionInput.second.energyComponentCore hK a.val (pw s γ ℓ a.val) f h)
    (hΓ : ∀ f g h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
      Γ (L f) (L g) (L h) = phaseBackgroundPairing K (maxwellianDerivative []) f g
        (phaseEnergyTestAdjointCore (derivativeOrders n n) (pw s γ ℓ) h))
    {u₀ : H n s γ ℓ} {u : ℝ → W K n s γ ℓ}
    (hu : MemLp u 2 Q.μ) (hF : MemLp (fun t => Γ (u t) (u t) - B (u t)) 2 Q.μ)
    (hSol : Q.IsWeakSolution u₀ (fun t => Γ (u t) (u t) - B (u t)) u)
    {cap : ℝ} (hcap : 0 ≤ cap) (hSmall : ∀ᵐ t ∂Q.μ, ‖(u t).toEnergy‖ ≤ cap)
    (a : Ix (derivativeOrders n n)) (F : ModifiedComponentForms hK ℓ a) :
    let hp := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
    let R := spatialDissipationRestriction hK (M := n) hp
    let E := weightedEnergyComponent hK hp a
    SpatialMomentPrimitives hK hsoft hγ hn T (spatialEnergyRestriction hp u₀) (R ∘ u) →
    (IntegrableOn (fun t => F.work hℓ (u t)) (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖E (u t).toEnergy‖ ^ 2 = ‖E u₀‖ ^ 2 +
        2 * ∫ r in 0..t, F.work hℓ (u r) := by
  intro hp R E hMom
  let μ := volume.restrict (Ioo 0 T)
  have hμ : Q.μ = μ := hQ.measure_eq
  have hu' : MemLp u 2 μ := hμ ▸ hu
  obtain ⟨C, hC, hΓ'⟩ := F.nonlinear_bound
  have hΓt := memLp_componentCollisionSource hu hcap hC hSmall F.nonlinear hΓ'
  let source (t : ℝ) := F.nonlinear (u t) (u t) - F.first (u t) - F.second (u t) -
    componentTransportCommutator hK a (u t)
  have hSource : MemLp source 2 μ := hμ ▸
    (((hΓt.sub (F.first.comp_memLp' hu)).sub (F.second.comp_memLp' hu)).sub
      ((componentTransportCommutator hK a).comp_memLp' hu))
  let V := weightedCollisionComponent hK hp a
  have hV : MemLp (V ∘ u) 2 μ := V.comp_memLp' hu'
  have hW : IntegrableOn (fun t => F.work hℓ (u t)) (Ioo 0 T) := by
    have hA := (integrable_bilin_of_memLp
      (ContinuousLinearMap.apply ℝ ℝ (E := P K)).flip hSource hV).1
    have hB := (integrable_bilin_of_memLp (innerSL ℝ)
      ((weightedComponentMaterial hK hℓ a).comp_memLp' hu')
      (((J K).comp V).comp_memLp' hu')).1
    exact hA.sub hB
  refine ⟨hW, ?_⟩
  by_cases ha : (∑ i, spatialPartIndex a.val i) < n
  · have hTest := hK.modifiedSolution_componentTest hsoft hγ hn hℓ Q A B Γ hQ
      hA hB hΓ a F.first F.second F.nonlinear F.first_core F.second_core F.nonlinear_core
      hu hF hSol
    have h := microscopicComponentEnergy_eq hp (hQ.time_eq ▸ Q.T_pos) hu' hMom a ha hSource
      (fun φ η hη hEnd => hQ.time_eq ▸ hTest φ (hη.of_le (by simp)) (hQ.time_eq.symm ▸ hEnd))
    filter_upwards [h] with t ht
    have hE₀ : E u₀ = u₀.components a - (weightedMacroEnergy hK hp u₀).components a := by
      change weightedEnergyComponent hK hp a u₀ = _
      rw [weightedEnergyComponent, if_pos ha]
      exact (phaseComponentCLM a).map_sub _ _
    have hE₁ : E (u t).toEnergy =
        J K ((weightedMicroPart hK hp (u t)).plainComponent a) :=
      (weightedCollisionComponent_toEnergy hK hp a (u t)).symm.trans
        (congrArg (J K) (by rw [weightedCollisionComponent, if_pos ha]; rfl))
    rw [hE₀, hE₁]
    refine ht.trans (congrArg (fun I : ℝ =>
      ‖u₀.components a - (weightedMacroEnergy hK hp u₀).components a‖ ^ 2 + 2 * I)
      (intervalIntegral.integral_congr fun τ _ => ?_))
    unfold ModifiedComponentForms.work weightedCollisionComponent weightedComponentMaterial
    rw [if_pos ha, dif_pos ha]
    rfl
  · have h := hK.modifiedSolution_componentEnergy hsoft hγ hn hℓ Q A B Γ hQ
      hA hB hΓ a F.first F.second F.nonlinear F.first_core F.second_core F.nonlinear_core
      hu hF hSol hΓt
    filter_upwards [hμ ▸ h] with t ht
    have hE (x : H n s γ ℓ) : E x = x.components a := by
      change weightedEnergyComponent hK hp a x = _
      rw [weightedEnergyComponent, if_neg ha]
      rfl
    have hE₁ := congrArg (fun y : PhaseL2 3 3 => ‖y‖ ^ 2) (hE (u t).toEnergy)
    have hE₀ := congrArg (fun y : PhaseL2 3 3 => ‖y‖ ^ 2) (hE u₀)
    refine hE₁.trans (ht.trans ?_)
    refine (congrArg (fun I : ℝ => ‖u₀.components a‖ ^ 2 + 2 * I)
      (intervalIntegral.integral_congr fun τ _ => ?_)).trans
        (congrArg (· + 2 * ∫ r in 0..t, F.work hℓ (u r)) hE₀.symm)
    unfold ModifiedComponentForms.work weightedCollisionComponent weightedComponentMaterial
    rw [if_neg ha, dif_neg ha]
    simp only [_root_.zero_apply, inner_zero_left, sub_zero]
    rfl

end KineticTheory.Boltzmann
