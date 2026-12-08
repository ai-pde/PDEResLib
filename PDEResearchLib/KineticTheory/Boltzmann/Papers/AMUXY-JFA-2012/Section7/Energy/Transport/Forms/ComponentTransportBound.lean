import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Components.ComponentPairings

/-! # The collision-energy bound for the transport commutator K2

This file proves the estimate of `K₂` on p. 1003:
`|K₂| ≲ ‖W̃^{ℓ-|β'|} ∂^{α'}_{β'} g₂‖_{L²_{s+γ/2}} ‖W̃^{ℓ-|β|} ∂^α_β g₂‖_{L²_{s+γ/2}}`, both factors
bounded by `B⁰` norms by (4.5). The paper notes that this is "exactly" why the weight index
`ℓ - |β|` varies with `|β|`. The commutator replaces a velocity derivative by a spatial one, and the
exponent difference `|2s + γ|` is split evenly between the two factors as `⟨v⟩^{-|2s+γ|/2}` each.
For soft potentials `-|2s + γ|/2 = s + γ/2`, so each half is an `L²_{s+γ/2}` norm, bounded by `B⁰`.

## Main result

* `IsPowerLawNonCutoff.exists_componentTransportCommutator_le`:
  `|K₂(u, v)| ≤ C (∑ᵢ βᵢ |||u_{(α+eᵢ, β-eᵢ)}|||) |||v|||`.

## Implementation notes

The commutator coefficient `βᵢ` is a natural number at most `N`, so the constant is uniform in the
index `a`. The bound uses only `|2s + γ| = -(2s + γ)`, i.e. the soft-potential condition.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "P" => PlainCollisionGraph
local notation "W" => MixedDerivativeGraph
local notation "D" => phaseCollisionNorm
local notation "Ix" => PhaseDerivativeIndex

/-- Each input component of the transport commutator contributes its own collision norm with the
original velocity weight. The constant is uniform in the index `a`. Each term of
`componentTransportCommutator_apply` is bounded by `exists_transportWeightPairing_le`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_componentTransportCommutator_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {n : ℕ} {ℓ : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Ix (derivativeOrders n n)) (u : W K n |2 * s + γ| ℓ) (v : P K),
      ‖componentTransportCommutator hK a u v‖ ≤
        C * (∑ i : Fin 3, (a.val (.inr i) : ℝ) * D (u.plainComponent
          (transportComponentIndex a i))) * D v := by
  obtain ⟨C, hC, h⟩ := hK.exists_transportWeightPairing_le hsoft
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun a u v => ?_⟩
  have hOne (i : Fin 3) :
      ‖∫ z, bracket z.2 ^ (-|2 * s + γ|) *
          u.toEnergy.components (transportComponentIndex a i) z * v.toEnergy.representative z‖ ≤
        C.toReal * D (u.plainComponent (transportComponentIndex a i)) * D v := by
    let y := u.plainComponent (transportComponentIndex a i)
    have hs (z : P K) : sliceDissipation K z.toEnergy.representative ≠ ⊤ := by
      rw [sliceDissipation_plainRepresentative]
      finiteness
    have he := h (measurable_plainRepresentative y) (measurable_plainRepresentative v)
      (hs y) (hs v)
    dsimp only at he
    rw [← plainCollisionGraph_norm_eq y (measurable_plainRepresentative y) EventuallyEq.rfl,
      ← plainCollisionGraph_norm_eq v (measurable_plainRepresentative v) EventuallyEq.rfl] at he
    have hJu := (plainFieldL2_representative y).symm.trans
      (congrArg (fun v : PhaseL2 3 3 => (v : Phase → ℝ))
        (plainFieldL2_plainComponent u (transportComponentIndex a i)))
    have hEq : y.toEnergy.representative = ⇑(u.toEnergy.components
        (transportComponentIndex a i)) := hJu
    rw [hEq] at he
    have hb : C * ‖y.coordinates.snd‖ₑ * ‖v.coordinates.snd‖ₑ ≠ ⊤ := by finiteness
    simpa only [phaseCollisionNorm, ENNReal.toReal_mul, toReal_enorm] using
      ENNReal.toReal_mono hb he
  rw [componentTransportCommutator_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin 3, (a.val (.inr i) : ℝ) *
        (C.toReal * D (u.plainComponent (transportComponentIndex a i)) * D v) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hOne i) (Nat.cast_nonneg _)
    _ = _ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring

end KineticTheory.Boltzmann
