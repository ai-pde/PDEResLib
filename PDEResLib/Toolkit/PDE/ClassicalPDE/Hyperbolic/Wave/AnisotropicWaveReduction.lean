import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Reduction of the Anisotropic Wave Equation `u_tt = Σ aᵢⱼ u_{xᵢxⱼ}` to the Wave Equation

For a positive definite `A`, the linear change of variables `x ↦ M x` with `M A Mᵀ = 1`
transforms `Σ aᵢⱼ ∂ᵢ∂ⱼ` into the Laplacian: with `u(x,t) = v(Mx, t)`,
`Σ aᵢⱼ ∂ᵢ∂ⱼ u (x) = (M A Mᵀ)-Laplacian of v at Mx = Δv(Mx)`.

* `anisoLaplacian A f x = Σᵢⱼ aᵢⱼ D²f(x)[eᵢ, eⱼ]`; `anisoLaplacian_one : anisoLaplacian 1 f = Δ f`.
* `anisoLaplacian_comp` — the change-of-variables formula.
* `exists_congr_eq_one_of_posDef` — `A` positive definite gives `M` invertible with `M A Mᵀ = 1`.
* `IsAnisotropicWaveSolution`, `IsWaveSolutionND` — classical solutions of the two Cauchy problems;
  `IsAnisotropicWaveSolution.comp` — `u(M⁻¹·, ·)` solves the standard wave equation.
* `FiniteSpeedND` — statement of finite propagation speed for the standard wave equation in `ℝⁿ`
  (compactly supported data give compactly supported time slices); with it,
  `IsAnisotropicWaveSolution.hasCompactSupport`: the anisotropic equation with compactly supported
  data has compactly supported solutions.
-/

open Matrix InnerProductSpace Laplacian Filter Topology Finset
open scoped MatrixOrder

namespace Wave

variable {n : ℕ}

/-- The real Euclidean space of dimension `n`. -/
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The standard basis vector `eᵢ` of `ℝⁿ`. -/
noncomputable def stdVec (i : Fin n) : E := EuclideanSpace.single i 1

/-- The anisotropic operator `Σᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ f (x) = Σᵢⱼ aᵢⱼ D²f(x)[eᵢ, eⱼ]`. -/
noncomputable def anisoLaplacian (A : Matrix (Fin n) (Fin n) ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∑ i, ∑ j, A i j * iteratedFDeriv ℝ 2 f x ![stdVec i, stdVec j]

/-! ### Bilinearity helpers for `ContinuousMultilinearMap` on `Fin 2` -/

/-! ### Sum reordering helpers -/

/-- Classical solution of the anisotropic wave equation `u_tt = Σ aᵢⱼ u_{xᵢxⱼ}` with data
`u(·,0) = φ`, `u_t(·,0) = ψ`. -/
structure IsAnisotropicWaveSolution (A : Matrix (Fin n) (Fin n) ℝ) (φ ψ : E → ℝ)
    (u : E → ℝ → ℝ) : Prop where
  /-- The uncurried form of `u` is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 (Function.uncurry u)
  /-- For every `x t`, if `t` is positive, then the derivative of `deriv (u x)` at `t` equals
  `anisoLaplacian A (fun y => u y t) x`. -/
  waveEq : ∀ x t, 0 < t → deriv (deriv (u x)) t = anisoLaplacian A (fun y => u y t) x
  /-- For every `x`, `u x 0` equals `φ x`. -/
  initPos : ∀ x, u x 0 = φ x
  /-- For every `x`, the derivative of `u x` at `0` equals `ψ x`. -/
  initVel : ∀ x, deriv (u x) 0 = ψ x

/-- Classical solution of the standard wave equation `v_tt = Δv` in `ℝⁿ` with data `φ, ψ`. -/
structure IsWaveSolutionND (φ ψ : E → ℝ) (v : E → ℝ → ℝ) : Prop where
  /-- The uncurried form of `v` is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 (Function.uncurry v)
  /-- For every `x t`, if `t` is positive, then the derivative of `deriv (v x)` at `t` equals `Δ
  (fun y => v y t) x`. -/
  waveEq : ∀ x t, 0 < t → deriv (deriv (v x)) t = Δ (fun y => v y t) x
  /-- For every `x`, `v x 0` equals `φ x`. -/
  initPos : ∀ x, v x 0 = φ x
  /-- For every `x`, the derivative of `v x` at `0` equals `ψ x`. -/
  initVel : ∀ x, deriv (v x) 0 = ψ x

/-- **Finite propagation speed for the standard wave equation in `ℝⁿ`** (statement; given
material): compactly supported data give compactly supported time slices. -/
def FiniteSpeedND (n : ℕ) : Prop :=
  ∀ (φ ψ : EuclideanSpace ℝ (Fin n) → ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
    IsWaveSolutionND φ ψ v → HasCompactSupport φ → HasCompactSupport ψ →
      ∀ t, 0 ≤ t → HasCompactSupport (fun y => v y t)

end Wave
