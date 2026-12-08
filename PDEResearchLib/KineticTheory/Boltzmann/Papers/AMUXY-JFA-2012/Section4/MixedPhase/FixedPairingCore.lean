import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedPhase.FixedBackgroundPhase
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.CoreCollisionLinearity

/-! # The linearized phase pairings on the common linear core

The fixed-Maxwellian phase pairings of `FixedBackgroundPhase` are bilinear in the field `f` and
the test `h`. This file packages them as bilinear maps on `smoothCollisionCore`, the space of
smooth compactly supported phase functions used as the dense core of the energy spaces, so that
they can later be extended by continuity to the weighted Sobolev graph spaces of [AMUXY12].

## Main definitions

* `FixedCollisionInput.pairingCore hK side E₁ E₂`: the bilinear map
  `(f, h) ↦ side.pairing K E₁ E₂ f h` on the core.

## Implementation notes

Additivity and homogeneity are proved on the unsymmetrized phase integrand, which is integrable on
the core by `integrable_fixedPairing`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => smoothCollisionCore

namespace FixedCollisionInput

/-- The symmetric phase integrand of the fixed-Maxwellian pairing on core elements. -/
private abbrev rawIntegrand (side : FixedCollisionInput) (E₁ E₂ : List V) (f h : S) :=
  phaseBackgroundIntegrand (maxwellianDerivative E₂) (side.left (maxwellianDerivative E₁) f)
    (side.right (maxwellianDerivative E₁) f) h

/-- The pairing is one half of the phase integral of its symmetric integrand. -/
private theorem pairing_eq_integral
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (side : FixedCollisionInput) (E₁ E₂ : List V) (f h : S) :
    side.pairing K E₁ E₂ f h =
      (1 / 2 : ℝ) * ∫ y, rawIntegrand side E₁ E₂ f h y
        ∂((volume : Measure V).prod K.collisionMeasure) := by
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure; infer_instance
  rw [integral_prod _ (side.integrable_fixedPairing hK E₁ E₂ f.property.1 h.property.1
    f.property.2 h.property.2), ← integral_const_mul]
  rfl

/-- The integrand is additive in the field. -/
private theorem rawIntegrand_add (side : FixedCollisionInput) (E₁ E₂ : List V)
    (f f' h : S) :
    rawIntegrand side E₁ E₂ (f + f') h =
      fun z => rawIntegrand side E₁ E₂ f h z + rawIntegrand side E₁ E₂ f' h z := by
  funext z
  cases side <;> simp only [rawIntegrand, left, right, phaseBackgroundIntegrand,
    backgroundCollisionIntegrand, perturbationInputDifference, Submodule.coe_add, Pi.add_apply] <;>
    ring

/-- The integrand is additive in the test. -/
private theorem rawIntegrand_add_test (side : FixedCollisionInput) (E₁ E₂ : List V)
    (f h h' : S) :
    rawIntegrand side E₁ E₂ f (h + h') =
      fun z => rawIntegrand side E₁ E₂ f h z + rawIntegrand side E₁ E₂ f h' z := by
  funext z
  simp only [rawIntegrand, phaseBackgroundIntegrand, backgroundCollisionIntegrand,
    backgroundTestDifference, Submodule.coe_add, Pi.add_apply]
  ring

/-- The integrand is homogeneous in the field. -/
private theorem rawIntegrand_smul (side : FixedCollisionInput) (E₁ E₂ : List V)
    (c : ℝ) (f h : S) :
    rawIntegrand side E₁ E₂ (c • f) h = fun z => c * rawIntegrand side E₁ E₂ f h z := by
  funext z
  cases side <;> simp only [rawIntegrand, left, right, phaseBackgroundIntegrand,
    backgroundCollisionIntegrand, perturbationInputDifference,
    Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] <;> ring

/-- The integrand is homogeneous in the test. -/
private theorem rawIntegrand_smul_test (side : FixedCollisionInput) (E₁ E₂ : List V)
    (c : ℝ) (f h : S) :
    rawIntegrand side E₁ E₂ f (c • h) = fun z => c * rawIntegrand side E₁ E₂ f h z := by
  funext z
  simp only [rawIntegrand, phaseBackgroundIntegrand, backgroundCollisionIntegrand,
    backgroundTestDifference, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Both linearized pairings are bilinear on the compact smooth core. -/
def pairingCore {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (side : FixedCollisionInput) (E₁ E₂ : List V) : S →ₗ[ℝ] S →ₗ[ℝ] ℝ := by
  have hi (f h : S) := side.integrable_fixedPairing hK E₁ E₂ f.property.1 h.property.1
    f.property.2 h.property.2
  refine LinearMap.mk₂ ℝ (fun f h => side.pairing K E₁ E₂ f h) ?_ ?_ ?_ ?_
  · intro f f' h
    simp only [pairing_eq_integral hK, rawIntegrand_add, ← mul_add]
    rw [integral_add (hi f h) (hi f' h)]
  · intro c f h
    simp only [pairing_eq_integral hK, rawIntegrand_smul, integral_const_mul]
    ring
  · intro f h h'
    simp only [pairing_eq_integral hK, rawIntegrand_add_test, ← mul_add]
    rw [integral_add (hi f h) (hi f h')]
  · intro c f h
    simp only [pairing_eq_integral hK, rawIntegrand_smul_test, integral_const_mul]
    ring

/-- Evaluation of the bundled bilinear map. -/
@[simp] theorem pairingCore_apply {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (side : FixedCollisionInput) (E₁ E₂ : List V) (f h : S) :
    side.pairingCore hK E₁ E₂ f h = side.pairing K E₁ E₂ f h := rfl

end FixedCollisionInput

end KineticTheory.Boltzmann.AMUXY.JFA
