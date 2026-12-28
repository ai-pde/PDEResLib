import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# First-Order Constant-Coefficient Systems and Hyperbolicity

For the system `U_t + Σᵢ Aᵢ U_{xᵢ} = 0` with constant `m × m` matrices `Aᵢ`, the **symbol** is
`A(ξ) = Σᵢ ξᵢ Aᵢ`, and the system is **hyperbolic** when `A(ξ)` is diagonalisable over `ℝ` for
every `ξ ∈ ℝⁿ`.

* `Matrix.IsDiagonalizable M` — `M = P D P⁻¹` with `P` invertible and `D` diagonal (real).
* `symbol A ξ`, `IsHyperbolicSystem A`.
* `isDiagonalizable_of_mul_eq` — `M P = P D` with `P` invertible gives diagonalisability.
* `not_isDiagonalizable_of_nilpotent` — a nonzero matrix with `M² = 0` is not diagonalisable.
-/

open Matrix

namespace Hyperbolic

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- `M` is diagonalisable over `ℝ`: `M = P D P⁻¹` for an invertible `P` and a diagonal `D`. -/
def _root_.Matrix.IsDiagonalizable (M : Matrix m m ℝ) : Prop :=
  ∃ (P : Matrix m m ℝ) (d : m → ℝ), IsUnit P.det ∧ M = P * diagonal d * P⁻¹

/-- The symbol `A(ξ) = Σᵢ ξᵢ Aᵢ` of the system `U_t + Σᵢ Aᵢ U_{xᵢ} = 0`. -/
def symbol {n : ℕ} (A : Fin n → Matrix m m ℝ) (ξ : Fin n → ℝ) : Matrix m m ℝ :=
  ∑ i, ξ i • A i

/-- **Hyperbolic system**: the symbol is real-diagonalisable for every direction `ξ`. -/
def IsHyperbolicSystem {n : ℕ} (A : Fin n → Matrix m m ℝ) : Prop :=
  ∀ ξ : Fin n → ℝ, (symbol A ξ).IsDiagonalizable

/-- `M P = P D` with `P` invertible gives `M = P D P⁻¹`. -/
theorem isDiagonalizable_of_mul_eq {M P : Matrix m m ℝ} {d : m → ℝ} (hP : IsUnit P.det)
    (h : M * P = P * diagonal d) : M.IsDiagonalizable := by
  refine ⟨P, d, hP, ?_⟩
  calc M = M * P * P⁻¹ := by rw [Matrix.mul_assoc, mul_nonsing_inv P hP, Matrix.mul_one]
    _ = P * diagonal d * P⁻¹ := by rw [h]

/-- A nonzero nilpotent matrix (`M² = 0`) is not diagonalisable. -/
theorem not_isDiagonalizable_of_nilpotent {M : Matrix m m ℝ} (hM : M ≠ 0) (h2 : M * M = 0) :
    ¬ M.IsDiagonalizable := by
  rintro ⟨P, d, hP, rfl⟩
  have hsq : P * (diagonal d * diagonal d) * P⁻¹ = 0 := by
    calc P * (diagonal d * diagonal d) * P⁻¹
        = (P * diagonal d * P⁻¹) * (P * diagonal d * P⁻¹) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P⁻¹ P, nonsing_inv_mul P hP, Matrix.one_mul]
      _ = 0 := h2
  have hD : diagonal d * diagonal d = 0 := by
    have h3 : P⁻¹ * (P * (diagonal d * diagonal d) * P⁻¹) * P = P⁻¹ * 0 * P := by rw [hsq]
    have h4 : P⁻¹ * (P * (diagonal d * diagonal d) * P⁻¹) * P = diagonal d * diagonal d := by
      calc P⁻¹ * (P * (diagonal d * diagonal d) * P⁻¹) * P
          = (P⁻¹ * P) * (diagonal d * diagonal d) * (P⁻¹ * P) := by
            simp only [Matrix.mul_assoc]
        _ = diagonal d * diagonal d := by
            rw [nonsing_inv_mul P hP, Matrix.one_mul, Matrix.mul_one]
    rw [h4] at h3
    simpa using h3
  rw [diagonal_mul_diagonal, diagonal_eq_zero] at hD
  have hd : d = 0 := by
    funext i
    have := congrFun hD i
    simpa [mul_self_eq_zero] using this
  apply hM
  rw [hd]
  simp

end Hyperbolic
