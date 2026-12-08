import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.SmoothCollisionCore
import PDEResearchLib.Toolkit.FunctionalAnalysis.Operators.TrilinearExtension

/-! # Trilinearity of the smooth collision pairing

The phase pairing `∫_x (T(f(x, ·), g(x, ·), ∂^E μ^{1/2}), h(x, ·)) dx` of Section 4 of [AMUXY12]
is trilinear on the core of smooth compactly supported phase functions. This file records this as
a bundled trilinear map, together with the linear map "multiply the test by `⟨v⟩^p`", so that each
weighted Leibniz term of Proposition 4.6 becomes a trilinear form on the core, ready for the
density extension of `WeightedCollisionExtension`.

## Main definitions

* `smoothCollisionCoreWeight p`: `h ↦ ⟨v⟩^p h` as a linear endomorphism of the core.
* `IsPowerLawNonCutoff.smoothPhaseCollisionLinear hK E`: the phase pairing as a trilinear map.

## Implementation notes

Additivity and homogeneity are proved on the phase integrand, which is absolutely integrable on the
core (`integrable_phaseBackgroundIntegrand`).

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory Metric PDEResLib
open scoped ContDiff

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => smoothCollisionCore
local notation "Z" => (V × V) × sphere (0 : V) 1

/-- Multiplying a compact smooth test by a polynomial weight is linear
on the smooth core: `h ↦ ⟨v⟩^p h`. -/
def smoothCollisionCoreWeight (p : ℝ) : S →ₗ[ℝ] S where
  toFun h := ⟨phaseBracketMul p h, contDiff_phaseBracketMul p h.property.1,
    hasCompactSupport_phaseBracketMul p h.property.2⟩
  map_add' _ _ := Subtype.ext (funext fun _ => mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => mul_left_comm _ _ _)

/-- The phase integrand is integrable for core inputs. -/
private theorem integrable_backgroundCore {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (E : List V) (f g h : S) :
    Integrable (phaseBackgroundIntegrand (maxwellianDerivative E) f g h)
      ((volume : Measure V).prod K.collisionMeasure) :=
  hK.integrable_phaseBackgroundIntegrand E (f.property.1.of_le (by simp))
    (g.property.1.of_le (by simp)) (h.property.1.of_le (by simp)) f.property.2 g.property.2
      h.property.2

/-- The phase pairing is one half of the integral of its integrand over `ℝ³_x` times the collision
variables (Fubini). -/
private theorem phaseBackgroundPairing_eq_prod {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (E : List V) (f g h : S) :
    phaseBackgroundPairing K (maxwellianDerivative E) f g h =
      (1 / 2 : ℝ) * ∫ y, phaseBackgroundIntegrand (maxwellianDerivative E) f g h y
        ∂((volume : Measure V).prod K.collisionMeasure) := by
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure; infer_instance
  rw [integral_prod _ (integrable_backgroundCore hK E f g h), ← integral_const_mul]
  rfl

/-- Shorthand for the phase integrand with background `∂^E μ^{1/2}`. -/
private abbrev T (_K : CollisionKernel 3) (E : List V) (f g h : S) : (V × Z) → ℝ :=
  phaseBackgroundIntegrand (maxwellianDerivative E) f g h

/-- The integrand is additive in each argument. -/
private theorem backgroundCore_add (K : CollisionKernel 3) (E : List V) (f f' g g' h h' : S) :
    T K E (f + f') g h = T K E f g h + T K E f' g h ∧
    T K E f (g + g') h = T K E f g h + T K E f g' h ∧
    T K E f g (h + h') = T K E f g h + T K E f g h' := by
  refine ⟨funext fun y => ?_, funext fun y => ?_, funext fun y => ?_⟩ <;>
    simp only [T, phaseBackgroundIntegrand, backgroundCollisionIntegrand,
      perturbationInputDifference, backgroundTestDifference, Pi.add_apply, Submodule.coe_add] <;>
        ring

/-- The integrand is homogeneous in each argument. -/
private theorem backgroundCore_smul (K : CollisionKernel 3) (E : List V) (c : ℝ) (f g h : S) :
    T K E (c • f) g h = c • T K E f g h ∧
    T K E f (c • g) h = c • T K E f g h ∧
    T K E f g (c • h) = c • T K E f g h := by
  refine ⟨funext fun y => ?_, funext fun y => ?_, funext fun y => ?_⟩ <;>
    simp only [T, phaseBackgroundIntegrand, backgroundCollisionIntegrand,
      perturbationInputDifference, backgroundTestDifference, Submodule.coe_smul,
      Pi.smul_apply, smul_eq_mul] <;> ring

/-- The smooth symmetric phase pairing as a trilinear map, with its
physical integral as the evaluation formula. -/
def _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.smoothPhaseCollisionLinear
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (E : List V) : S →ₗ[ℝ] S →ₗ[ℝ] S →ₗ[ℝ] ℝ := by
  let P (f g h : S) := phaseBackgroundPairing K (maxwellianDerivative E) f g h
  have hAdd (f f' g g' h h' : S) :
      P (f + f') g h = P f g h + P f' g h ∧
      P f (g + g') h = P f g h + P f g' h ∧
      P f g (h + h') = P f g h + P f g h' := by
    obtain ⟨h₁, h₂, h₃⟩ := backgroundCore_add K E f f' g g' h h'
    simp only [T] at h₁ h₂ h₃
    dsimp only [P]
    simp only [phaseBackgroundPairing_eq_prod hK E, ← mul_add]
    exact ⟨by rw [h₁]; simp only [Pi.add_apply]; rw [integral_add (integrable_backgroundCore hK E
      f g h)
      (integrable_backgroundCore hK E f' g h)],
      by rw [h₂]; simp only [Pi.add_apply]; rw [integral_add (integrable_backgroundCore hK E f g h)
        (integrable_backgroundCore hK E f g' h)],
      by rw [h₃]; simp only [Pi.add_apply]; rw [integral_add (integrable_backgroundCore hK E f g h)
        (integrable_backgroundCore hK E f g h')]⟩
  have hSmul (c : ℝ) (f g h : S) :
      P (c • f) g h = c * P f g h ∧ P f (c • g) h = c * P f g h ∧
      P f g (c • h) = c * P f g h := by
    obtain ⟨h₁, h₂, h₃⟩ := backgroundCore_smul K E c f g h
    simp only [T] at h₁ h₂ h₃
    dsimp only [P]
    simp only [phaseBackgroundPairing_eq_prod hK E, h₁, h₂, h₃, Pi.smul_apply, smul_eq_mul,
      integral_const_mul]
    exact ⟨mul_left_comm _ _ _, mul_left_comm _ _ _, mul_left_comm _ _ _⟩
  let L (f g : S) : S →ₗ[ℝ] ℝ :=
    { toFun := P f g
      map_add' h h' := (hAdd f f g g h h').2.2
      map_smul' c h := (hSmul c f g h).2.2 }
  exact
    { toFun := fun f =>
        { toFun := L f
          map_add' g g' := LinearMap.ext fun h => (hAdd f f g g' h h).2.1
          map_smul' c g := LinearMap.ext fun h => (hSmul c f g h).2.1 }
      map_add' f f' := LinearMap.ext fun g => LinearMap.ext fun h => (hAdd f f' g g h h).1
      map_smul' c f := LinearMap.ext fun g => LinearMap.ext fun h => (hSmul c f g h).1 }

/-- The bundled core pairing evaluates to the common collision integral. -/
@[simp] theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.smoothPhaseCollisionLinear_apply
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (E : List V) (f g h : S) :
    hK.smoothPhaseCollisionLinear E f g h =
      phaseBackgroundPairing K (maxwellianDerivative E) f g h := rfl

end KineticTheory.Boltzmann.AMUXY.JFA
