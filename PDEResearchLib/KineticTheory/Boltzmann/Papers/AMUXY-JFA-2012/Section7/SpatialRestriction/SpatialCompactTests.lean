import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.SpatialTestIdentity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Adjoint.CoreAdjoint
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.Translation

/-! # Compact physical tests for the spatial Sobolev equation

Two facts about the energy-test adjoint of the unweighted spatial space `H^N_x L²_v`, the space of
Theorem 1.4 and Section 6.1. They let compact physical tests be pulled back from the spatial
framework to the modified weighted one.

## Main results

* `spatialEnergyTestAdjoint_injective`: the adjoint `φ ↦ ∑_{|α| ≤ N} (-1)^{|α|} ∂^{2α}_x φ` is
  injective.
* `spatialBackwardTestLift_coreAdjoint`: lifting the adjoint of a compact test recovers its original
  representative in the regularized test space.

## Implementation notes

The unweighted spatial space uses the zero exponent and only spatial derivatives,
`derivativeOrders N 0`. Its regularized test space has orders `(N + 1, 1)` and exponent `1`. The
lift `spatialBackwardTestLift` is the corresponding construction from Section 5, so no weighted
Riesz lift is needed in the spatial case.
-/

open Filter MeasureTheory PDEResLib
open scoped RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "S" => 𝓢(Phase, ℝ)
local notation "X" => smoothCollisionCore

/-- The energy-test adjoint of the unweighted spatial space is injective. Its pairing with `φ` is
the positive spatial Sobolev inner product `∑_{|α| ≤ N} ‖∂^α_x φ‖²_{L²}` of the stored field. -/
theorem spatialEnergyTestAdjoint_injective (N : ℕ) :
    Function.Injective (phaseEnergyTestAdjoint (derivativeOrders N 0) (fun _ => 0)) := by
  intro f g hfg
  let I := derivativeOrders N 0
  let E := schwartzPhaseEnergy I (fun _ => 0)
  have he : E f = E g := by
    apply ext_inner_left ℝ
    intro u
    change ⟪u, schwartzPhaseEnergy I (fun _ => 0) f⟫ =
      ⟪u, schwartzPhaseEnergy I (fun _ => 0) g⟫
    rw [inner_schwartzPhaseEnergy_eq_integral (fun _ _ => le_rfl),
      inner_schwartzPhaseEnergy_eq_integral (fun _ _ => le_rfl)]
    exact congrArg (fun φ : S => ∫ z, u.representative z * φ z) hfg
  have h := (schwartzPhaseEnergy_representative I (fun _ => 0) f).symm.trans
    ((EventuallyEq.of_eq (congrArg PhaseSobolevSpace.representative he)).trans
      (schwartzPhaseEnergy_representative I (fun _ => 0) g))
  exact SchwartzMap.ext (congrFun (Measure.eq_of_ae_eq h f.continuous g.continuous))

/-- Lifting the energy-test adjoint of a compact test `φ` back to the regularized spatial test space
gives the original regularized energy representative of `φ`. -/
theorem spatialBackwardTestLift_coreAdjoint (N : ℕ) (φ : X) :
    spatialBackwardTestLift N
        (compactCoreSchwartz (phaseEnergyTestAdjointCore (derivativeOrders N 0) (fun _ => 0) φ)) =
      smoothEnergyLinear (derivativeOrders (N + 1) 1) (fun _ => (0 : ℝ) + 1) φ := by
  have he : spatialPhysicalTestLift N
      (compactCoreSchwartz (phaseEnergyTestAdjointCore (derivativeOrders N 0) (fun _ => 0) φ)) =
      compactCoreSchwartz φ := by
    apply spatialEnergyTestAdjoint_injective N
    rw [spatialPhysicalTestLift_adjoint, compactCoreSchwartz_phaseEnergyTestAdjointCore]
  change schwartzPhaseEnergy (derivativeOrders (N + 1) 1) (fun _ => (0 : ℝ) + 1)
    (spatialPhysicalTestLift N _) = _
  rw [he]
  apply PhaseSobolevSpace.ext_ae
  exact ((schwartzPhaseEnergy_representative (derivativeOrders (N + 1) 1)
    (fun _ => (0 : ℝ) + 1) (compactCoreSchwartz φ)).trans
      ((smoothEnergyLinear_spec (derivativeOrders (N + 1) 1) (fun _ => (0 : ℝ) + 1) φ).1).symm)

end KineticTheory.Boltzmann.AMUXY.JFA
