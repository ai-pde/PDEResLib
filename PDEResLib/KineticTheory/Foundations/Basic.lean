import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Foundations of kinetic theory: velocity space and phase space

Velocity space is `ℝᵈ = EuclideanSpace ℝ (Fin d)` (`KineticTheory.Vel d`); phase space is
`ℝᵈₓ × ℝᵈᵥ = Vel d × Vel d`. This file fixes the objects shared by all kinetic equations
(free transport, Vlasov, Boltzmann, Landau, and the averaging lemmas).

## Main definitions

* `Vel d`: velocity space;
* `divergence F`: the divergence of a vector field, as the trace of its derivative;
* `IsTestFunction ψ`: `ψ` is smooth and compactly supported on phase space;
* `IsTimeTestFunction I ψ`: `ψ` is smooth and compactly supported on time × phase space, with time
  support in `I`; `timeTestFunctions d I`: the submodule of these functions;
* `transportDeriv ψ (x, v)`: the free-transport derivative `v · ∇ₓ ψ(x, v)`;
* `forceDeriv E ψ (x, v)`: the force term `E(x) · ∇ᵥ ψ(x, v)`;
* `density f x`, `current f x`: `∫ f(x, v) dv` and `∫ f(x, v) v dv`.

Velocity moments and collision invariants are in `Foundations/Moments.lean`, the Maxwellian in
`Foundations/Maxwellian.lean`, the Euclidean time-space `ℝ^{1+d}` in `Foundations/TimeSpace.lean`.
-/

open MeasureTheory

open scoped ContDiff

noncomputable section

namespace KineticTheory

/-- Velocity space `ℝᵈ`. -/
abbrev Vel (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The divergence `∇ · F` of a vector field, the trace of its derivative. -/
def divergence (F : Vel d → Vel d) (v : Vel d) : ℝ :=
  LinearMap.trace ℝ (Vel d) (fderiv ℝ F v : Vel d →ₗ[ℝ] Vel d)

/-! ### Phase space -/

/-- A smooth, compactly supported test function on phase space. -/
def IsTestFunction (ψ : Vel d × Vel d → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ

/-- A smooth test function on time × phase space, compactly supported, with time support in the
set `I`: `I = (0, T)` for the Vlasov equation on `(0, T)`, `I = (−∞, T)` for a Cauchy problem whose
initial datum is tested through `ψ(0, ·)`. -/
def IsTimeTestFunction (I : Set ℝ) (ψ : ℝ × (Vel d × Vel d) → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ q, ψ q ≠ 0 → q.1 ∈ I

variable (d) in
/-- The test functions `IsTimeTestFunction I`, as a submodule (the test space of the duality
existence method). -/
def timeTestFunctions (I : Set ℝ) : Submodule ℝ (ℝ × (Vel d × Vel d) → ℝ) where
  carrier := {ψ | IsTimeTestFunction I ψ}
  add_mem' {ψ₁ ψ₂} h₁ h₂ := ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun q hq => by
    by_cases h : ψ₁ q = 0
    · exact h₂.2.2 q (by simpa [h] using hq)
    · exact h₁.2.2 q h⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, fun _ hq => absurd rfl hq⟩
  smul_mem' c ψ h := ⟨h.1.const_smul c, h.2.1.smul_left (f := fun _ => c),
    fun q hq => h.2.2 q (right_ne_zero_of_mul hq)⟩

/-- `ψ` belongs to `timeTestFunctions d I` if and only if `IsTimeTestFunction I ψ`. -/
theorem mem_timeTestFunctions {I : Set ℝ} {ψ : ℝ × (Vel d × Vel d) → ℝ} :
    ψ ∈ timeTestFunctions d I ↔ IsTimeTestFunction I ψ :=
  Iff.rfl

/-- The free-transport derivative `v · ∇ₓ ψ(x, v)`. -/
def transportDeriv (ψ : Vel d × Vel d → ℝ) (p : Vel d × Vel d) : ℝ :=
  fderiv ℝ (fun y => ψ (y, p.2)) p.1 p.2

/-- The force term `E(x) · ∇ᵥ ψ(x, v)`. -/
def forceDeriv (E : Vel d → Vel d) (ψ : Vel d × Vel d → ℝ) (p : Vel d × Vel d) : ℝ :=
  fderiv ℝ (fun w => ψ (p.1, w)) p.2 (E p.1)

/-- The spatial density `ρ_f(x) = ∫ f(x, v) dv`. -/
def density (f : Vel d × Vel d → ℝ) (x : Vel d) : ℝ := ∫ v, f (x, v)

/-- The current `j_f(x) = ∫ f(x, v) v dv`. -/
def current (f : Vel d × Vel d → ℝ) (x : Vel d) : Vel d := ∫ v, f (x, v) • v

end KineticTheory
