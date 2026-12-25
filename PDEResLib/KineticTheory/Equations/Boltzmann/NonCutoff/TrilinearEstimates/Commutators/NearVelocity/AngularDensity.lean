import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.DensityComparison
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.CommutatorAngularCancellation
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.RadialDensity

/-! # The signed local gain in AMUXY JFA 2012, Corollary 3.15 -/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => sphere (0 : V) 1
local notation "μ" => Measure.prod (volume : Measure V) (sphereMeasure 3)

/-- The real local kinetic-angular density at a fixed partner velocity. -/
def localAngularDensity (J : CollisionKernel 3) (γ : ℝ) (u : V) (x : V × S) : ℝ :=
  (if ‖x.1 - u‖ ∈ Ioc 0 1 then ‖x.1 - u‖ ^ γ else 0) *
    J.ang (⟪x.1 - u, (x.2 : V)⟫ / ‖x.1 - u‖)

theorem ofReal_localAngularDensity (J : CollisionKernel 3) (γ : ℝ)
    (u v : V) (σ : S) :
    ENNReal.ofReal (localAngularDensity J γ u (v, σ)) = localDensity J γ (u, v, σ) := by
  by_cases hr : ‖v - u‖ ∈ Ioc (0 : ℝ) 1
  · simp only [localAngularDensity, localDensity, if_pos hr, mul_comm]
  · simp only [localAngularDensity, localDensity, if_neg hr, zero_mul, ENNReal.ofReal_zero]

/-- The local angular density is nonnegative. -/
theorem localAngularDensity_nonneg (J : CollisionKernel 3) (γ : ℝ)
    (u : V) (x : V × S) : 0 ≤ localAngularDensity J γ u x := by
  unfold localAngularDensity
  exact mul_nonneg (by split_ifs <;> positivity) (J.ang_nonneg _)

end KineticTheory.Boltzmann.AMUXY.JFA
