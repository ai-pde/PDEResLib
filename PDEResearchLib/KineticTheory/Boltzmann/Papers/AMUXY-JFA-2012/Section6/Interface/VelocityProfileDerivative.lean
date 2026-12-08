import PDEResearchLib.KineticTheory.Boltzmann.MacroMicro.WeakMomentDerivative
import PDEResearchLib.Toolkit.Calculus.MultiIndex.MultiIndexLeibniz
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Adjoint.SchwartzPhaseLift

/-!
# Smooth velocity profiles of the mixed macroscopic derivatives

The velocity profiles of the macroscopic field are Schwartz functions, and so are all their velocity
derivatives. This file defines the multi-index velocity derivative on the Schwartz space, proves its
continuity and that it is the weak derivative of the profile.

## Main results

* `schwartzVelocityDerivative`, `continuous_schwartzVelocityDerivative`,
  `schwartzVelocityDerivative_apply`: the derivative and its continuity.
* `hasWeakLineDeriv_schwartzVelocityDerivative`: the weak derivative property.
-/

open Filter LineDeriv MeasureTheory MultiIndex PDEResLib TopologicalSpace
open scoped ContDiff SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "e" => fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)

/-- Apply, for each coordinate `j` in the list, `b j` velocity derivatives along `eⱼ` to a Schwartz
profile. -/
private def schwartzVelocityDerivativeList
    (L : List (Fin 3)) (b : Fin 3 → ℕ) (f : S) : S :=
  L.foldr (fun j ψ => (lineDerivOpCLM ℝ S (e j))^[b j] ψ) f

/-- Iterated line derivatives on the Schwartz space agree with iterated partial derivatives. -/
private theorem iterate_lineDeriv_velocityProfile (j : Fin 3) (k : ℕ) (f : S) :
    (((lineDerivOpCLM ℝ S (e j))^[k] f : S) : V → ℝ) = (Elliptic.pd j)^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    funext v
    rw [← ih]
    exact SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _

/-- `schwartzVelocityDerivativeList` agrees with the iterated partial derivative `foldrDeriv`. -/
private theorem schwartzVelocityDerivativeList_apply (L : List (Fin 3)) (b : Fin 3 → ℕ) (f : S) :
    (schwartzVelocityDerivativeList L b f : V → ℝ) = foldrDeriv L b f := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    change (((lineDerivOpCLM ℝ S (e j))^[b j] (schwartzVelocityDerivativeList L b f) : S) : V → ℝ) =
      (Elliptic.pd j)^[b j] (foldrDeriv L b f)
    rw [iterate_lineDeriv_velocityProfile, ih]

/-- The velocity derivative of a Schwartz profile is again a Schwartz profile. -/
def schwartzVelocityDerivative (b : Fin 3 → ℕ) (f : S) : S :=
  schwartzVelocityDerivativeList (List.finRange 3) b f

/-- Velocity differentiation is continuous in Schwartz topology. -/
theorem continuous_schwartzVelocityDerivative (b : Fin 3 → ℕ) :
    Continuous (schwartzVelocityDerivative b) := by
  unfold schwartzVelocityDerivative
  generalize List.finRange 3 = l
  induction l with
  | nil => exact continuous_id
  | cons j l ih =>
    exact ((lineDerivOpCLM ℝ S (e j)).continuous.iterate (b j)).comp ih

/-- The Schwartz velocity derivative is the classical multi-index derivative. -/
theorem schwartzVelocityDerivative_apply (b : Fin 3 → ℕ) (f : S) :
    (schwartzVelocityDerivative b f : V → ℝ) = multiDeriv b f :=
  schwartzVelocityDerivativeList_apply _ _ _

/-- The zeroth velocity derivative is the identity. -/
@[simp]
theorem schwartzVelocityDerivative_zero (f : S) : schwartzVelocityDerivative 0 f = f := by
  ext v
  exact congrFun ((schwartzVelocityDerivative_apply 0 f).trans (multiDeriv_zero f)) v

/-- The derivative `∂^b f` has weak derivative `∂^{b+eⱼ} f` in the direction `eⱼ`. -/
theorem hasWeakLineDeriv_schwartzVelocityDerivative
    (b : Fin 3 → ℕ) (f : S) (j : Fin 3) :
    HasWeakLineDeriv volume ⊤ (schwartzVelocityDerivative b f : V → ℝ) (e j)
      (schwartzVelocityDerivative (b + Pi.single j 1) f : V → ℝ) := by
  have h := hasWeakLineDeriv_of_contDiffOn
    (μ := (volume : Measure V)) (Ω := (⊤ : Opens V)) ((schwartzVelocityDerivative b f).smooth
      1).contDiffOn (e j)
  simp only [schwartzVelocityDerivative_apply] at h ⊢
  rw [multiDeriv_add_single (f.smooth ⊤) b j]
  exact h

end KineticTheory.Boltzmann.AMUXY.JFA
