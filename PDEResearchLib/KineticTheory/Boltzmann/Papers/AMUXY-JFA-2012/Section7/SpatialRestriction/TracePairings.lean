import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.WeightedPhysicalForms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.TransportTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.EvolutionTrace

/-! # Trace pairings on the physical test lifts

The weighted Riesz lift of a compact test `φ` is designed so that the energy pairing with any `u` is
the plain `L²` pairing `∫ u φ`. This file records that identity in the Gelfand-triple notation of
the frozen solver, and the corresponding identity for the transport form.

## Main results

* `modifiedTracePairing`: `j u (lift φ) = ∫ u φ`.
* `modifiedTransportTracePairing`: the skew transport form on the lift is `∫ u (v·∇ₓφ)`.

Both are used to read off the physical weak equation from the framework equation, in
`SpatialRestriction/WeakEquation.lean` and `Components/TestEquation.lean`.

## Implementation notes

Both identities only use the defining identity of the weighted Riesz lift
(`weightedRieszLiftLinear_spec`) and the transport identity `weightedRieszLift_transport_eq`. They
hold for any record `P` with the standard test inclusion.
-/

open Filter MeasureTheory PDEResLib
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "X" => smoothCollisionCore
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun n m p => PhaseSobolevSpace (derivativeOrders n m) (w ∘ p)
local notation "W" => fun K n m p => PhaseDissipationSpace K (derivativeOrders n m) (w ∘ p)
local notation "V" => RegularizedTestSpace

/-- The trace of the modified weighted solver on a lifted test is the ordinary physical pairing
`∫ u φ`. -/
theorem modifiedTracePairing {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (P : LinearEvolutionData (V n n (modifiedWeightExponent s γ ℓ))
      (W K n n (modifiedWeightExponent s γ ℓ)) (H n n (modifiedWeightExponent s γ ℓ)))
    (hι : P.ι = regularizedToEnergy n n (modifiedWeightExponent s γ ℓ))
    (u : H n n (modifiedWeightExponent s γ ℓ)) (φ : X) :
    P.gelfand.j u (weightedRieszLiftLinear (antitone_modifiedWeightExponent s γ ℓ) φ) =
      ∫ z, u.representative z * (φ : Phase → ℝ) z := by
  rw [GelfandTriple.j_apply, LinearEvolutionData.gelfand_ι, hι, real_inner_comm,
    weightedRieszLiftLinear_spec, phasePhysicalTestDual_apply]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

/-- Free transport on the same modified lift gives the physical transport differential of the
compact test: the skew form equals `∫ u (v·∇ₓφ)`. -/
theorem modifiedTransportTracePairing {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (P : LinearEvolutionData (V n n (modifiedWeightExponent s γ ℓ))
      (W K n n (modifiedWeightExponent s γ ℓ)) (H n n (modifiedWeightExponent s γ ℓ)))
    (hι : P.ι = regularizedToEnergy n n (modifiedWeightExponent s γ ℓ))
    (hσ : ∀ v v', -P.skewForm v (P.ι v') =
      ⟪regularizedTransport (isTransportWeight_modified s γ ℓ) v', P.ι v⟫)
    (u : H n n (modifiedWeightExponent s γ ℓ)) (φ : X) :
    P.skewForm (weightedRieszLiftLinear (antitone_modifiedWeightExponent s γ ℓ) φ) u =
      ∫ z, u.representative z * schwartzPhaseTransport (compactCoreSchwartz φ) z := by
  let hp := antitone_modifiedWeightExponent s γ ℓ
  let v := weightedRieszLiftLinear (N := n) (M := n) hp φ
  have hσ' v v' := hσ v v'
  simp only [hι] at hσ'
  change P.skewForm v u = _
  rw [weightedRieszLift_transport_eq hp (isTransportWeight_modified s γ ℓ)
    P.skewForm hσ' φ v (weightedRieszLiftLinear_spec hp φ), phasePhysicalTestDual_apply]
  have he := congrArg DFunLike.coe (compactCoreSchwartz_phaseTransportCore φ)
  exact integral_congr_ae (ae_of_all _ fun z => by
    change (phaseTransportCore φ : Phase → ℝ) z * u.representative z = _
    rw [show (phaseTransportCore φ : Phase → ℝ) z =
      schwartzPhaseTransport (compactCoreSchwartz φ) z from congrFun he z, mul_comm])

end KineticTheory.Boltzmann.AMUXY.JFA
