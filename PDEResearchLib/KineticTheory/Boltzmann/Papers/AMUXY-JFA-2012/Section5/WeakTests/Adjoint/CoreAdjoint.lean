import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Adjoint.EnergyTestAdjoint
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.PhysicalEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.ParticleForm.ParticleFormExtension

/-!
# Physical collision pairing on the compact test core

The energy solutions of Section 5 satisfy a weak equation in which the test enters through the
weighted energy inner product `(u, ψ)_{H}`. Integrating by parts turns this into the ordinary
pairing `∫ u · A* ψ` with the differential adjoint `A*` of the energy operator. This file checks, on
smooth compactly supported fields, that the collision terms transform the same way: the physical
collision pairing tested against `A* ψ` equals the integrated background pairings used in the energy
estimates.

## Main results

* `compactCoreSchwartz`, `phaseEnergyTestAdjointCore`: the compact core as Schwartz tests and the
  adjoint on it.
* `IsPowerLawNonCutoff.physicalPhaseCollision_eq_core`: the physical pairing on the core.
* `FixedCollisionInput.sum_energyComponentCore_eq`: the weighted linearized core terms test the
  physical pairing against the adjoint.
* `IsPowerLawNonCutoff.physicalPhaseCollision_phaseEnergyTestAdjointCore`: the same for the
  trilinear collision form.
-/

open MeasureTheory PDEResLib
open scoped ContDiff SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "S" => smoothCollisionCore

/-- The compact smooth core considered as Schwartz phase tests. -/
def AMUXY.JFA.compactCoreSchwartz (f : S) : 𝓢(Phase, ℝ) :=
  f.property.2.toSchwartzMap f.property.1

/-- The differential adjoint of the phase energy preserves the compact test core. -/
def AMUXY.JFA.phaseEnergyTestAdjointCore (I : PhaseDerivativeSet 3 3) (p : A → ℝ) : S →ₗ[ℝ] S :=
  ∑ a : Ix I, (-1 : ℝ) ^ (∑ i, a.val i) • (smoothCollisionCoreDerivative a.val).comp
    ((smoothCollisionCoreWeight (2 * p a.val)).comp (smoothCollisionCoreDerivative a.val))

/-- The compact and Schwartz expressions for the test adjoint coincide. -/
theorem AMUXY.JFA.compactCoreSchwartz_phaseEnergyTestAdjointCore
    (I : PhaseDerivativeSet 3 3) (p : A → ℝ) (h : S) :
    compactCoreSchwartz (phaseEnergyTestAdjointCore I p h) =
      phaseEnergyTestAdjoint I p (compactCoreSchwartz h) := by
  ext z
  simp only [phaseEnergyTestAdjoint, sum_apply, smul_apply,
    smul_eq_mul, schwartzPhaseDerivativeWord_apply, phaseWordIndex_reverse,
    (exists_phaseWordIndex_eq _).choose_spec, bracketPhaseSchwartz_apply,
    schwartzPhaseDerivative_apply, phaseBracketMul_twice]
  change (phaseEnergyTestAdjointCore I p h : Phase → ℝ) z = _
  simp only [phaseEnergyTestAdjointCore, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  rfl

/-- On smooth compact fields, the physical collision pairing is the
integrated background pairing used in the energy estimates. -/
theorem NonCutoff.IsPowerLawNonCutoff.physicalPhaseCollision_eq_core
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (f g h : S) :
    physicalPhaseCollision K f g h =
      phaseBackgroundPairing K (maxwellianDerivative []) f g h := by
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    let a := smoothVelocitySlice f f.property.1 f.property.2 x
    let b := smoothVelocitySlice g g.property.1 g.property.2 x
    let c := smoothVelocitySlice h h.property.1 h.property.2 x
    change collisionForm K a b c =
      backgroundCollisionPairing K (maxwellianDerivative []) a b c
    exact (hK.backgroundCollisionPairing_nil_eq_collisionForm a b c).symm

/-- The sum of the weighted first- or second-linearized core terms
tests the corresponding physical pairing against the differential adjoint. -/
theorem AMUXY.JFA.FixedCollisionInput.sum_energyComponentCore_eq {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (side : FixedCollisionInput) (I : PhaseDerivativeSet 3 3)
    (p : A → ℝ) (f h : S) :
    (∑ a : Ix I, side.energyComponentCore hK a.val (p a.val) f h) =
      -side.pairing K [] [] f (phaseEnergyTestAdjointCore I p h) := by
  change _ = -(side.pairingCore hK [] [] f) (phaseEnergyTestAdjointCore I p h)
  simp only [phaseEnergyTestAdjointCore, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, map_sum, map_smul, smul_eq_mul, FixedCollisionInput.pairingCore_apply,
    FixedCollisionInput.energyComponentCore_apply, Finset.sum_neg_distrib]
  rfl

/-- The weighted trilinear equivalence on the core uses the same test adjoint. -/
theorem NonCutoff.IsPowerLawNonCutoff.physicalPhaseCollision_phaseEnergyTestAdjointCore
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (I : PhaseDerivativeSet 3 3) (p : A → ℝ)
    (f g h : S) :
    physicalPhaseCollision K f g (phaseEnergyTestAdjointCore I p h) =
      ∑ a : Ix I, (-1 : ℝ) ^ (∑ i, a.val i) * phaseBackgroundPairing K (maxwellianDerivative []) f g
        (smoothPhaseDerivatives (phaseBracketMul (2 * p a.val)
          (smoothPhaseDerivatives h a.val)) a.val) := by
  rw [hK.physicalPhaseCollision_eq_core]
  change hK.smoothPhaseCollisionLinear [] f g (phaseEnergyTestAdjointCore I p h) = _
  rw [phaseEnergyTestAdjointCore, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.smul_apply, map_smul, smul_eq_mul, LinearMap.comp_apply, LinearMap.comp_apply,
    hK.smoothPhaseCollisionLinear_apply]
  rfl

end KineticTheory.Boltzmann
