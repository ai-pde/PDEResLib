import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Eigenvalues of real Jacobians and linear stability

Tools for the *linear* stability analysis of an equilibrium of an ODE `u' = F(u)` in terms
of the (complex) eigenvalues of the real Jacobian matrix `A = DF(u_*)`:

* `LinearizationEigenvalues.IsComplexEigenvalue A μ`: `μ : ℂ` is a root of the characteristic
  polynomial of the real matrix `A` (mapped to `ℂ`), with the equivalent determinant
  (`det (μ I - A) = 0`) and eigenvector (`∃ v ≠ 0, A v = μ v`) formulations;
* sign information on the real parts of the complex roots of a real monic quadratic
  `z² + a z + c` (`re_neg_of_quadratic_root`, `re_pos_of_quadratic_root`), existence of
  complex roots (`exists_complex_root_quadratic`) and of a positive real root when `c < 0`
  (`pos_root_quadratic_of_neg`);
* the characteristic polynomial of a block-triangular `3 × 3` matrix
  `!![a, b, 0; c, d, 0; 0, 0, e]` (`charpoly_blockTriangular_fin_three`).
-/

open Polynomial Matrix

namespace LinearizationEigenvalues

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `μ : ℂ` is an eigenvalue of the real matrix `A` (viewed as a complex matrix), defined as
a root of the characteristic polynomial of `A` mapped to `ℂ`. -/
def IsComplexEigenvalue (A : Matrix n n ℝ) (μ : ℂ) : Prop :=
  (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ

theorem isComplexEigenvalue_iff_det (A : Matrix n n ℝ) (μ : ℂ) :
    IsComplexEigenvalue A μ ↔ (Matrix.scalar n μ - A.map (algebraMap ℝ ℂ)).det = 0 := by
  unfold IsComplexEigenvalue
  rw [Polynomial.IsRoot, ← Matrix.charpoly_map, Matrix.eval_charpoly]

theorem isComplexEigenvalue_iff_exists_mulVec (A : Matrix n n ℝ) (μ : ℂ) :
    IsComplexEigenvalue A μ ↔
      ∃ v : n → ℂ, v ≠ 0 ∧ (A.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v := by
  rw [isComplexEigenvalue_iff_det, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, sub_eq_zero] at h
    rw [← h, Matrix.scalar_apply]
    ext i
    simp [Matrix.mulVec_diagonal]
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, h, sub_eq_zero, Matrix.scalar_apply]
    ext i
    simp [Matrix.mulVec_diagonal]

/-! ### Roots of real monic quadratics -/

/-- Every complex root of `z² + a z + c` with `a > 0`, `c > 0` has negative real part. -/
theorem re_neg_of_quadratic_root {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {z : ℂ}
    (hz : z ^ 2 + a * z + c = 0) : z.re < 0 := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp [pow_two] at hre him
  have him' : z.im * (2 * z.re + a) = 0 := by linarith
  rcases mul_eq_zero.1 him' with him0 | him0
  · -- `z` is real
    rw [him0] at hre
    by_contra h
    push Not at h
    nlinarith [mul_nonneg ha.le h]
  · linarith

/-- Every complex root of `z² + a z + c` with `a < 0`, `c > 0` has positive real part. -/
theorem re_pos_of_quadratic_root {a c : ℝ} (ha : a < 0) (hc : 0 < c) {z : ℂ}
    (hz : z ^ 2 + a * z + c = 0) : 0 < z.re := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp [pow_two] at hre him
  have him' : z.im * (2 * z.re + a) = 0 := by linarith
  rcases mul_eq_zero.1 him' with him0 | him0
  · rw [him0] at hre
    by_contra h
    push Not at h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos ha.le h]
  · linarith

/-- A real monic quadratic always has a complex root. -/
theorem exists_complex_root_quadratic (a c : ℝ) : ∃ z : ℂ, z ^ 2 + a * z + c = 0 := by
  by_cases hD : 0 ≤ a ^ 2 - 4 * c
  · refine ⟨(((-a + Real.sqrt (a ^ 2 - 4 * c)) / 2 : ℝ) : ℂ), ?_⟩
    have hs := Real.sq_sqrt hD
    push_cast
    linear_combination (1 / 4 : ℂ) * (by exact_mod_cast hs : ((Real.sqrt (a ^ 2 - 4 * c) : ℂ)) ^ 2 = (a : ℂ) ^ 2 - 4 * c)
  · push Not at hD
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s ^ 2 = 4 * c - a ^ 2 :=
      ⟨Real.sqrt (4 * c - a ^ 2), Real.sq_sqrt (by linarith)⟩
    refine ⟨⟨-a / 2, s / 2⟩, ?_⟩
    apply Complex.ext <;> simp [pow_two] <;> nlinarith [hs]

/-- If `c < 0`, the real monic quadratic `x² + a x + c` has the positive real root
`(-a + √(a² - 4c)) / 2`. -/
theorem pos_root_quadratic_of_neg (a : ℝ) {c : ℝ} (hc : c < 0) :
    0 < (-a + Real.sqrt (a ^ 2 - 4 * c)) / 2 ∧
      ((-a + Real.sqrt (a ^ 2 - 4 * c)) / 2) ^ 2 + a * ((-a + Real.sqrt (a ^ 2 - 4 * c)) / 2) + c = 0 := by
  have hD : a ^ 2 < a ^ 2 - 4 * c := by linarith
  have hs := Real.sq_sqrt (by nlinarith : (0 : ℝ) ≤ a ^ 2 - 4 * c)
  have hlt : |a| < Real.sqrt (a ^ 2 - 4 * c) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) hD
  refine ⟨?_, ?_⟩
  · have := le_abs_self a
    linarith
  · nlinarith [hs]

/-! ### Block-triangular `3 × 3` matrices -/

/-- Characteristic polynomial of a block-triangular `3 × 3` real matrix with a decoupled third
coordinate. -/
theorem charpoly_blockTriangular_fin_three {R : Type*} [CommRing R] (a b c d e : R) :
    (!![a, b, 0; c, d, 0; 0, 0, e] : Matrix (Fin 3) (Fin 3) R).charpoly =
      (X - C e) * (X ^ 2 - C (a + d) * X + C (a * d - b * c)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]
  ring

end LinearizationEigenvalues
