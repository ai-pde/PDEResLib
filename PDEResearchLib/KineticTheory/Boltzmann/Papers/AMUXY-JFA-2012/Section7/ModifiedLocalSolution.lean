import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.ModifiedTestSpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Background.SharpWeightedGraph
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Forms.WeightedFrozen

/-! # Local iteration in the modified weighted graph

This file proves the local existence result of Remark 5.3 (p. 987): Theorem 5.2 holds in the
modified weighted spaces `H̃^N_ℓ`, `B̃^N_ℓ` with `N ≥ 4`, under the extra condition `γ + 2s > -3/2`
needed by Proposition 4.7. It instantiates the Section 5 frozen iteration with the modified
component exponents `modifiedWeightExponent s γ ℓ`, whose slope is `ρ = |2s + γ|`.

## Main result

* `IsPowerLawNonCutoff.exists_modifiedNonlinearEnergySolution_below`: the collision forms `L₁`,
  `L₂`, `Γ` on the mixed graph, together with frozen iteration data and a local energy solution for
  every initial datum of size at most `δ`. The size of the solution is bounded by a radius `r` that
  may be chosen below a prescribed cap.

The trilinear bound comes from the sharp weighted background estimate in
`Background/SharpWeightedGraph.lean` (Proposition 4.7). The test inclusion comes from
`IsPowerLawNonCutoff.exists_modifiedRegularizedToDissipation`. Both use the paper's soft range.

## Proof outline

With `ρ = |2s + γ|`, the forms are `exists_particleEnergyForm` (with its Gårding inequality),
`exists_mixedEnergyForm` and `exists_weightedEnergyCollisionForm_global` (Proposition 4.7, needing
`N ≥ 4` and `γ + 2s > -3/2`). The local solution is then the abstract frozen iteration
`exists_nonlinearEnergySolution_below_of_shift` of Section 5, with the test inclusion
`exists_modifiedRegularizedToDissipation`.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "D" => phaseCollisionNorm
local notation "W" => MixedDerivativeGraph
local notation "S" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex

/-- Remark 5.3 (p. 987): the local energy solution at the derivative count `N ≥ 4` of Theorem 1.5.
On the smooth core the forms `L₁`, `L₂`, `Γ` are the component sums of the two linearized pairings
and of the trilinear background pairing. The initial radius can be chosen below a prescribed cap.
The trilinear bound (Proposition 4.7) and the test inclusion use the paper's soft range. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_modifiedNonlinearEnergySolution_below
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) {n : ℕ} {ℓ : ℝ} (hn : 4 ≤ n) (hℓ : (n : ℝ) ≤ ℓ)
    {cap : ℝ} (hcap : 0 < cap) :
    let ρ := |2 * s + γ|
    let p := modifiedWeightExponent s γ ℓ
    let H := PhaseSobolevSpace (derivativeOrders n n) (ContinuousWeight.bracketRpow (Vel 3) ∘ p)
    ∃ L₁ L₂ : W K n ρ ℓ →L[ℝ] W K n ρ ℓ →L[ℝ] ℝ,
      ∃ Γ : W K n ρ ℓ →L[ℝ] W K n ρ ℓ →L[ℝ] W K n ρ ℓ →L[ℝ] ℝ,
      (∀ f h : S, L₁ (hK.smoothGraphLinear n ρ ℓ f) (hK.smoothGraphLinear n ρ ℓ h) =
        ∑ a : Ix (derivativeOrders n n), FixedCollisionInput.first.energyComponentCore hK a.val
          (p a.val) f h) ∧
      (∀ f h : S, L₂ (hK.smoothGraphLinear n ρ ℓ f) (hK.smoothGraphLinear n ρ ℓ h) =
        ∑ a : Ix (derivativeOrders n n), FixedCollisionInput.second.energyComponentCore hK a.val
          (p a.val) f h) ∧
      (∀ f g h : S, Γ (hK.smoothGraphLinear n ρ ℓ f) (hK.smoothGraphLinear n ρ ℓ g)
        (hK.smoothGraphLinear n ρ ℓ h) =
        ∑ a : Ix (derivativeOrders n n),
          (-1 : ℝ) ^ (∑ i, a.val i) * phaseBackgroundPairing K (maxwellianDerivative []) f g
            (smoothPhaseDerivatives (phaseBracketMul (2 * p a.val)
              (smoothPhaseDerivatives h a.val)) a.val)) ∧
      ∃ T δ r R : ℝ, 0 < T ∧ 0 < δ ∧ 0 < r ∧ r ≤ cap ∧ ∀ u₀ : H, ‖u₀‖ ≤ δ →
        ∃ P : LinearEvolutionData (RegularizedTestSpace n n p) (W K n ρ ℓ) H,
          FrozenIterationData (isTransportWeight_modified s γ ℓ) T (1 / 60) R L₁ Γ 0 P ∧
          ∃ u : ℝ → W K n ρ ℓ, MemLp u 2 P.μ ∧
            MemLp (fun t => Γ (u t) (u t) - L₂ (u t)) 2 P.μ ∧
            P.IsWeakSolution u₀ (fun t => Γ (u t) (u t) - L₂ (u t)) u ∧
            phaseTimeEnergySize P.μ u ≤ ENNReal.ofReal r := by
  intro ρ p H
  have hρ : 0 ≤ ρ := abs_nonneg _
  obtain ⟨C₁, hC₁, L₁, hL₁, hL₁core⟩ := hK.exists_particleEnergyForm hsoft hρ hℓ
  obtain ⟨C₃, hC₃, L₂, hL₂, hL₂core⟩ := hK.exists_mixedEnergyForm hsoft hρ hℓ
  obtain ⟨C₂, hC₂, Γ, hΓ, hΓcore⟩ := hK.exists_weightedEnergyCollisionForm_global hsoft hβ hn hρ hℓ
  refine ⟨L₁, L₂, Γ, hL₁core, hL₂core, hΓcore, ?_⟩
  have hd (u : W K n ρ ℓ) : (3 : ℝ) * (1 / 60) * D u ^ 2 - C₁ * ‖u.toEnergy‖ ^ 2 ≤ L₁ u u := by
    simpa only [show (3 : ℝ) * (1 / 60) = 1 / 20 by norm_num] using hL₁ u
  exact exists_nonlinearEnergySolution_below_of_shift hK hsoft
    (antitone_modifiedWeightExponent s γ ℓ) (isTransportWeight_modified s γ ℓ)
    (modifiedWeight_test_step hsoft (by linarith) ℓ) hC₁ hC₂ hC₃
      (by norm_num : 0 < (1 / 60 : ℝ)) L₁ L₂ Γ hd hL₂ hΓ hcap

end KineticTheory.Boltzmann
