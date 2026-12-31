import PDEResLib.KineticTheory.Foundations.Basic.Basic

/-!
# Velocity moments and collision invariants

## Main definitions

* `mass f`, `momentum f`, `energy f`: the hydrodynamic moments `∫ f`, `∫ f v`, `∫ f |v|²`;
* `IsCollisionInvariant ψ`: `ψ(v) = a + ⟪b, v⟫ + c |v|²`.

Moments of Maxwellians are in `Foundations/Basic/MaxwellianMoments.lean`; hydrodynamic fields, the
space of collision invariants and the macroscopic projection in
`Foundations/Basic/Hydrodynamics.lean`.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory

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

end KineticTheory
