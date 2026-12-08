import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Background.SharpWeightedPhase
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Forms.WeightedCollisionForm

/-! # The continuous form of Proposition 4.7

Proposition 4.7 (p. 981) bounds `(W̃^{ℓ-|β|} ∂^α_β Γ(f, g), W̃^{ℓ-|β|} ∂^α_β h)` by
`(‖W̃^{-1/2} f‖_{H̃} ‖g‖_{B̃} + ‖f‖_{B̃} ‖W̃^{-1/2} g‖_{H̃} + min{…}) ‖h‖_{B̃}`. This file packages
the phase-space estimates of `SharpWeightedPhase.lean` as continuous trilinear forms on the mixed
graph, in the weaker form `C (‖u‖_{H̃} ‖v‖_{B̃} + ‖u‖_{B̃} ‖v‖_{H̃}) ‖w‖`. That form is what the
local existence and the energy estimate use (cf. the last steps of `K₁₁₂` and `K₁₂₁`, p. 1002).

## Main results

* `IsPowerLawNonCutoff.weightedTermFormFamily_global`: every Leibniz term of Proposition 4.7.
* `IsPowerLawNonCutoff.exists_weightedCollisionDerivativeForm_global`: one weighted derivative,
  paired with an independent order-zero test.
* `IsPowerLawNonCutoff.exists_weightedEnergyCollisionForm_global`: the summed energy pairing
  `∑_a (W̃^{2(ℓ-|β|)} ∂^a Γ(f, g), ∂^a h)` used as the trilinear form of Remark 5.3.

## Implementation notes

The construction of the forms from the Leibniz terms is the `WeightedTermFormFamily` interface of
Section 4 (`Section4/WeightedForm/WeightedCollisionDerivative.lean`), shared with the
ordinary-weight local theorem. Only the bound of each term changes, from Proposition 4.6 to
Proposition 4.7.
-/

open PDEResLib
open scoped ContDiff

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "S" => smoothCollisionCore
local notation "D" => phaseCollisionNorm

/-- The global form of Proposition 4.7 provides every Leibniz term needed for the differentiated
equation and for the summed energy pairing, on the range `γ + 2s > -3/2`, `N ≥ 4`, `ℓ ≥ N`. -/
theorem NonCutoff.IsPowerLawNonCutoff.weightedTermFormFamily_global
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    {n : ℕ} {ρ ℓ : ℝ} (hn : 4 ≤ n) (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ) :
    WeightedTermFormFamily hK n ρ ℓ :=
  fun hab hp₀ hp E => hK.exists_weightedTermForm_of_core_bound hsoft hρ E
    (core_weightedTerm_bound_of_profile hK E
      (hK.exists_weightedPhaseComponent_le_global hsoft hβ hn hρ hℓ hab hp₀ hp E))

/-- One weighted derivative in Proposition 4.7 paired with an independent test of finite collision
energy: `|F(u, v, w)| ≤ C (‖u‖_{H̃} ‖v‖_{B̃} + ‖u‖_{B̃} ‖v‖_{H̃}) ‖w‖_{B⁰}`. It is the component of
`weightedTermFormFamily_global` for the index `a`. Its Leibniz terms are bounded by
`exists_weightedPhaseComponent_le_global`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedCollisionDerivativeForm_global
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    {n : ℕ} {ρ ℓ : ℝ} (hn : 4 ≤ n) (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ)
    (a : PhaseDerivativeIndex (derivativeOrders n n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ F : MixedDerivativeGraph K n ρ ℓ →L[ℝ]
        MixedDerivativeGraph K n ρ ℓ →L[ℝ] PlainCollisionGraph K →L[ℝ] ℝ,
      (∀ u v w, ‖F u v w‖ ≤ C * (‖u.toEnergy‖ * D v + D u * ‖v.toEnergy‖) * D w) ∧
      ∀ f g h : S, F (hK.smoothGraphLinear n ρ ℓ f) (hK.smoothGraphLinear n ρ ℓ g)
        (hK.smoothGraphLinear 0 0 0 h) =
        (-1 : ℝ) ^ (∑ i, a.val i) * phaseBackgroundPairing K (maxwellianDerivative []) f g
          (smoothPhaseDerivatives (phaseBracketMul (ρ * polynomialWeightExponent ℓ a.val) h)
            a.val) :=
  hK.exists_weightedCollisionDerivativeForm_of_terms hρ hℓ
    (hK.weightedTermFormFamily_global hsoft hβ hn hρ hℓ) a

/-- The weighted trilinear form for the global theorem on the full energy-dissipation graph of
Proposition 4.7. It is the sum over all `|α| + |β| ≤ N` of the component pairings, with the same
bound as for one component. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedEnergyCollisionForm_global
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    {n : ℕ} {ρ ℓ : ℝ} (hn : 4 ≤ n) (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ F : MixedDerivativeGraph K n ρ ℓ →L[ℝ]
        MixedDerivativeGraph K n ρ ℓ →L[ℝ] MixedDerivativeGraph K n ρ ℓ →L[ℝ] ℝ,
      (∀ u v w, ‖F u v w‖ ≤ C * (‖u.toEnergy‖ * D v + D u * ‖v.toEnergy‖) * D w) ∧
      ∀ f g h : S, F (hK.smoothGraphLinear n ρ ℓ f) (hK.smoothGraphLinear n ρ ℓ g)
        (hK.smoothGraphLinear n ρ ℓ h) =
        ∑ a : PhaseDerivativeIndex (derivativeOrders n n),
          (-1 : ℝ) ^ (∑ i, a.val i) * phaseBackgroundPairing K (maxwellianDerivative []) f g
            (smoothPhaseDerivatives (phaseBracketMul (2 * (ρ * polynomialWeightExponent ℓ a.val))
              (smoothPhaseDerivatives h a.val)) a.val) :=
  hK.exists_weightedEnergyCollisionForm_of_terms hρ hℓ
    (hK.weightedTermFormFamily_global hsoft hβ hn hρ hℓ)

end KineticTheory.Boltzmann
