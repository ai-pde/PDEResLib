import Mathlib

/-! ## L202: Rotations of Euclidean space: orthogonal matrices as linear isometries, transitivity of `SO(n)` on spheres, rotation-invariant functions are radial -/

/-!
# Rotations of Euclidean space

Encoding. A matrix `O : Matrix ι ι ℝ` acts on `ℝ^ι = EuclideanSpace ℝ ι` by Mathlib's
`Matrix.toEuclideanCLM (𝕜 := ℝ) O` (the action already used by the Library's
`Library.Elliptic.sum_mul_partialDeriv_partialDeriv_comp_toEuclideanCLM`); orthogonal matrices are
Mathlib's `Matrix.orthogonalGroup ι ℝ` (`O Oᵀ = 1`), rotations `Matrix.specialOrthogonalGroup`.

* `orthogonalLinearIsometryEquiv O hO` — `x ↦ O x` as a linear isometry equivalence, the entrance
  to the isometry-transport lemmas of L47 (`Library.laplacian_comp_linearIsometryEquiv`, …);
* `exists_linearIsometryEquiv_det_eq_one_apply_eq` — coordinate-free transitivity of rotations on
  spheres in any finite-dimensional real inner product space of dimension `≥ 2` (a Mathlib gap);
* `exists_specialOrthogonalGroup_toEuclideanCLM_eq` — its matrix form;
* `eq_norm_smul_of_specialOrthogonal_invariant` — rotation-invariant functions are radial.

Adapted from `PDE/Background/FunctionalAnalysis/OrthogonalMatrixIsometry.lean`,
`PDE/Background/FunctionalAnalysis/OrthogonalMatrixOfIsometry.lean`,
`PDE/Background/FunctionalAnalysis/RotationTransitivity.lean` and
`PDE/Basics/Laplace/RadialHarmonicShell.lean`.
-/

namespace Library

section
open Matrix
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- [tbnode: ref:3b6e63c263e8bbd44bb14c62] **An orthogonal matrix as a linear isometry**: for
`O ∈ Matrix.orthogonalGroup ι ℝ`, the linear isometric automorphism `x ↦ O x` of `ℝ^ι =
EuclideanSpace ℝ ι` (its inverse is `x ↦ Oᵀ x`).
Encoding: built from Mathlib's `Unitary.linearIsometryEquiv` applied to the unitary
`Matrix.toEuclideanCLM O` (the star-algebra isomorphism `Matrix.toEuclideanCLM` maps the unitary
`O` to a unitary operator), so the action is definitionally `Matrix.toEuclideanCLM (𝕜 := ℝ) O`
(`orthogonalLinearIsometryEquiv_apply`).
Reference: `OrthogonalMatrix.toLinearIsometryEquiv`
(`PDE/Background/FunctionalAnalysis/OrthogonalMatrixIsometry.lean`, lines 54–66), built there with
`LinearEquiv.isometryOfInner` and `Matrix.toEuclideanLin`. -/
noncomputable def orthogonalLinearIsometryEquiv (O : Matrix ι ι ℝ)
    (hO : O ∈ Matrix.orthogonalGroup ι ℝ) : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  Unitary.linearIsometryEquiv ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) O, Unitary.map_mem _ hO⟩

/-- The isometry `orthogonalLinearIsometryEquiv O hO` acts as `x ↦ O x`
(`Matrix.toEuclideanCLM (𝕜 := ℝ) O x`).
Reference: `OrthogonalMatrix.toLinearIsometryEquiv_apply`.
[uses: orthogonalLinearIsometryEquiv] -/
@[simp]
theorem orthogonalLinearIsometryEquiv_apply (O : Matrix ι ι ℝ)
    (hO : O ∈ Matrix.orthogonalGroup ι ℝ) (x : EuclideanSpace ℝ ι) :
    orthogonalLinearIsometryEquiv O hO x = Matrix.toEuclideanCLM (𝕜 := ℝ) O x := by
  rfl

end

end Library

namespace Library

section

end

end Library
