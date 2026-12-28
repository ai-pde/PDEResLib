import Mathlib.Analysis.InnerProductSpace.Adjoint
import PDEResLib.Toolkit.FunctionSpaces.BV.Basic.TestField

/-!
# The symmetric part of a linear map

For a linear map `A : E → E` of a finite-dimensional inner product space, the transpose `Aᵀ` and the
symmetric part `sym A = (A + Aᵀ) / 2`, as continuous linear maps of `HSHom E E` with the Frobenius
inner product. The symmetric part is the orthogonal projection onto the symmetric maps.

## Main definitions

* `PDEResLib.HSHom.transpose`, `PDEResLib.HSHom.sym`, `PDEResLib.HSHom.trace`.

## Main results

* `PDEResLib.HSHom.inner_sym_left`, `PDEResLib.HSHom.sym_sym`, `PDEResLib.HSHom.norm_sym_le`:
  `sym` is an orthogonal projection.
* `PDEResLib.HSHom.norm_sq_sym`: `|sym A|² = |A|² / 2 + ⟪A, Aᵀ⟫ / 2`.
-/

open Module
open scoped RealInnerProductSpace

noncomputable section

namespace PDEResLib

namespace HSHom

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The adjoint of linear maps `E → E` as a continuous real-linear map. -/
private def adjointCLM : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ ContinuousLinearMap.adjoint A
      map_add' := fun A B ↦ map_add _ A B
      map_smul' := fun c A ↦ by rw [map_smulₛₗ, conj_trivial, RingHom.id_apply] }

/-- The transpose of a linear map, for the Frobenius norm. -/
def transpose : HSHom E E →L[ℝ] HSHom E E :=
  (ofCLM E E : (E →L[ℝ] E) →L[ℝ] HSHom E E) ∘L adjointCLM ∘L
    ((ofCLM E E).symm : HSHom E E →L[ℝ] E →L[ℝ] E)

/-- The defining property of the transpose: `⟪Aᵀ v, w⟫ = ⟪v, A w⟫`. -/
theorem inner_eval_transpose (A : HSHom E E) (v w : E) :
    ⟪eval v (transpose A), w⟫ = ⟪v, eval w A⟫ := by
  have h : eval v (transpose A) = ContinuousLinearMap.adjoint ((ofCLM E E).symm A) v :=
    eval_ofCLM v (ContinuousLinearMap.adjoint ((ofCLM E E).symm A))
  rw [h, ContinuousLinearMap.adjoint_inner_left, ofCLM_symm_apply]

/-- The transpose is an involution. -/
@[simp]
theorem transpose_transpose (A : HSHom E E) : transpose (transpose A) = A :=
  ext_eval fun v ↦ ext_inner_right ℝ fun w ↦ by
    rw [inner_eval_transpose, real_inner_comm, inner_eval_transpose, real_inner_comm]

/-- The Frobenius inner product in coordinates. -/
theorem inner_eq_sum_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (A B : HSHom E E) :
    ⟪A, B⟫ = ∑ i, ∑ j, ⟪eval (b i) A, b j⟫ * ⟪eval (b i) B, b j⟫ := by
  rw [inner_eq_sum b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← b.sum_inner_mul_inner]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (eval (b i) B)]

/-- The transpose is its own adjoint for the Frobenius inner product. -/
theorem inner_transpose_left (A B : HSHom E E) : ⟪transpose A, B⟫ = ⟪A, transpose B⟫ := by
  rw [inner_eq_sum_sum (stdOrthonormalBasis ℝ E), inner_eq_sum_sum (stdOrthonormalBasis ℝ E),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_eval_transpose, inner_eval_transpose, real_inner_comm, real_inner_comm (eval _ B)]

/-- The transpose preserves the Frobenius norm. -/
@[simp]
theorem norm_transpose (A : HSHom E E) : ‖transpose A‖ = ‖A‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← real_inner_self_eq_norm_sq, inner_transpose_left, transpose_transpose,
    real_inner_self_eq_norm_sq]

/-- **The symmetric part** `(A + Aᵀ) / 2` of a linear map. -/
def sym : HSHom E E →L[ℝ] HSHom E E := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + transpose)

/-- The formula for the symmetric part. -/
theorem sym_apply (A : HSHom E E) : sym A = (1 / 2 : ℝ) • (A + transpose A) := rfl

/-- The symmetric part is symmetric. -/
@[simp]
theorem transpose_sym (A : HSHom E E) : transpose (sym A) = sym A := by
  rw [sym_apply, map_smul, map_add, transpose_transpose, add_comm]

/-- A map is equal to its symmetric part if and only if it is symmetric. -/
theorem sym_eq_self_iff {A : HSHom E E} : sym A = A ↔ transpose A = A := by
  constructor
  · intro h
    rw [← h, transpose_sym]
  · intro h
    rw [sym_apply, h, ← two_smul ℝ A, smul_smul]
    norm_num

/-- Taking the symmetric part twice changes nothing. -/
@[simp]
theorem sym_sym (A : HSHom E E) : sym (sym A) = sym A := sym_eq_self_iff.2 (transpose_sym A)

/-- The symmetric part is self-adjoint for the Frobenius inner product. -/
theorem inner_sym_left (A B : HSHom E E) : ⟪sym A, B⟫ = ⟪A, sym B⟫ := by
  rw [sym_apply, sym_apply, real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_add_right, inner_transpose_left]

/-- `|sym A|² = |A|² / 2 + ⟪A, Aᵀ⟫ / 2`. -/
theorem norm_sq_sym (A : HSHom E E) :
    ‖sym A‖ ^ 2 = 1 / 2 * ‖A‖ ^ 2 + 1 / 2 * ⟪A, transpose A⟫ := by
  rw [← real_inner_self_eq_norm_sq, inner_sym_left, sym_sym, sym_apply, real_inner_smul_right,
    inner_add_right, real_inner_self_eq_norm_sq]
  ring

/-- The symmetric part does not increase the Frobenius norm. -/
theorem norm_sym_le (A : HSHom E E) : ‖sym A‖ ≤ ‖A‖ := by
  rw [sym_apply, norm_smul]
  have h := norm_add_le A (transpose A)
  rw [norm_transpose] at h
  rw [Real.norm_of_nonneg (by norm_num)]
  linarith

/-- The quadratic form of the symmetric part. -/
theorem inner_eval_sym_self (A : HSHom E E) (v : E) : ⟪eval v (sym A), v⟫ = ⟪eval v A, v⟫ := by
  rw [sym_apply, map_smul, map_add, real_inner_smul_left, inner_add_left, inner_eval_transpose,
    real_inner_comm v]
  ring

/-- The trace of a linear map. -/
def trace : HSHom E E →L[ℝ] ℝ :=
  ∑ i, (innerSL ℝ (stdOrthonormalBasis ℝ E i)) ∘L eval (stdOrthonormalBasis ℝ E i)

/-- The trace in the standard orthonormal basis. -/
theorem trace_apply (A : HSHom E E) : trace A =
    ∑ i, ⟪stdOrthonormalBasis ℝ E i, eval (stdOrthonormalBasis ℝ E i) A⟫ := by
  simp [trace]

/-- The trace of the symmetric part is the trace. -/
@[simp]
theorem trace_sym (A : HSHom E E) : trace (sym A) = trace A := by
  rw [trace_apply, trace_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [real_inner_comm, inner_eval_sym_self, real_inner_comm]

end HSHom

end PDEResLib
