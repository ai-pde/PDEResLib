import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Foundations of kinetic theory

Velocity space is `ℝᵈ = EuclideanSpace ℝ (Fin d)` (`KineticTheory.Vel d`). A velocity
distribution is a function `f : Vel d → ℝ`; space–time dependence is added by the equations that
use these objects.

## Main definitions

* `mass f`, `momentum f`, `energy f`: the hydrodynamic moments `∫ f`, `∫ f v`, `∫ f |v|²`;
* `IsCollisionInvariant ψ`: `ψ(v) = a + ⟪b, v⟫ + c |v|²`;
* `maxwellian ρ u θ`: the Maxwellian `ρ (2πθ)^{−d/2} exp(−|v − u|²/(2θ))`;
* `divergence F`: the divergence of a vector field, as the trace of its derivative.

## Main statements

* `maxwellian_pos`;
* `integral_maxwellian`: the Maxwellian has mass `ρ`;
* `isCollisionInvariant_log_maxwellian`: `log M` is a collision invariant.
-/

open MeasureTheory Real

open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory

/-- Velocity space `ℝᵈ`. -/
abbrev Vel (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The mass `∫ f`. -/
def mass (f : Vel d → ℝ) : ℝ := ∫ v, f v

/-- The momentum `∫ f v`. -/
def momentum (f : Vel d → ℝ) : Vel d := ∫ v, f v • v

/-- The (twice kinetic) energy `∫ f |v|²`. -/
def energy (f : Vel d → ℝ) : ℝ := ∫ v, f v * ‖v‖ ^ 2

/-- `ψ` is a collision invariant: `ψ(v) = a + ⟪b, v⟫ + c |v|²`. -/
def IsCollisionInvariant (ψ : Vel d → ℝ) : Prop :=
  ∃ (a : ℝ) (b : Vel d) (c : ℝ), ∀ v, ψ v = a + ⟪b, v⟫ + c * ‖v‖ ^ 2

/-- The Maxwellian with density `ρ`, mean velocity `u` and temperature `θ`. -/
def maxwellian (ρ : ℝ) (u : Vel d) (θ : ℝ) (v : Vel d) : ℝ :=
  ρ * (2 * π * θ) ^ (-(d : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * θ))

/-- The divergence `∇ · F` of a vector field, the trace of its derivative. -/
def divergence (F : Vel d → Vel d) (v : Vel d) : ℝ :=
  LinearMap.trace ℝ (Vel d) (fderiv ℝ F v : Vel d →ₗ[ℝ] Vel d)

variable {ρ θ : ℝ} {u : Vel d}

/-- If `0 < ρ` and `0 < θ`, then `maxwellian ρ u θ v` is positive. -/
theorem maxwellian_pos (hρ : 0 < ρ) (hθ : 0 < θ) (v : Vel d) : 0 < maxwellian ρ u θ v :=
  mul_pos (mul_pos hρ (Real.rpow_pos_of_pos (by positivity) _)) (Real.exp_pos _)

/-- The Maxwellian has mass `ρ`. -/
theorem integral_maxwellian (hθ : 0 < θ) : ∫ v, maxwellian ρ u θ v = ρ := by
  have hb : 0 < (2 * θ)⁻¹ := by positivity
  have hc : 0 < 2 * π * θ := by positivity
  have hG : ∫ v : Vel d, Real.exp (-‖v - u‖ ^ 2 / (2 * θ)) = (2 * π * θ) ^ ((d : ℝ) / 2) := by
    rw [integral_sub_right_eq_self (fun v : Vel d => Real.exp (-‖v‖ ^ 2 / (2 * θ))) u]
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vel d) hb
    rw [finrank_euclideanSpace_fin, div_inv_eq_mul] at h
    have hfun : (fun v : Vel d => Real.exp (-‖v‖ ^ 2 / (2 * θ))) =
        fun v => Real.exp (-(2 * θ)⁻¹ * ‖v‖ ^ 2) := by
      funext v; congr 1; ring
    rw [hfun, h]; congr 1; ring
  unfold maxwellian
  rw [integral_const_mul, hG, mul_assoc, ← Real.rpow_add hc,
    show -(d : ℝ) / 2 + d / 2 = 0 by ring, Real.rpow_zero, mul_one]

/-- `log M` is a collision invariant (Maxwellians are exponentials of collision invariants). -/
theorem isCollisionInvariant_log_maxwellian (hρ : 0 < ρ) (hθ : 0 < θ) :
    IsCollisionInvariant (fun v => Real.log (maxwellian ρ u θ v)) := by
  have hc : 0 < (2 * π * θ) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨Real.log ρ + Real.log ((2 * π * θ) ^ (-(d : ℝ) / 2)) - ‖u‖ ^ 2 / (2 * θ),
    θ⁻¹ • u, -(2 * θ)⁻¹, fun v => ?_⟩
  simp only [maxwellian]
  rw [Real.log_mul (mul_pos hρ hc).ne' (Real.exp_pos _).ne', Real.log_mul hρ.ne' hc.ne',
    Real.log_exp, norm_sub_sq_real, real_inner_smul_left, real_inner_comm u v]
  field_simp
  ring

end KineticTheory
