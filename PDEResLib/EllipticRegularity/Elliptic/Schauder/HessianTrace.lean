import Mathlib.Analysis.InnerProductSpace.Trace
import PDEResLib.EllipticRegularity.Elliptic.Schauder.FrozenComparison

/-!
# The second-order operator `tr(A D²u)`

The operator in non-divergence form is `tr(A D²u) = ∑ a_ij ∂_i ∂_j u`. For a constant matrix `A` it
is also the operator `∇·(A ∇u)` in divergence form, so that the theory of weak solutions applies.

Both facts about the trace, its independence of the basis and the relation to the divergence form,
are instances of `tr T = ∑_i ⟪b_i, T b_i⟫` and `tr(S T) = tr(T S)`.

## Main definitions

* `hessianTrace A B`: the number `tr(A B) = ∑_i B(e_i, A e_i)` for a bilinear form `B`.

## Main results

* `hessianTrace_eq_sum`: the trace in any orthonormal basis.
* `abs_hessianTrace_le`: `|tr(A B)| ≤ n ‖A‖ ‖B‖`.
* `sum_inner_dualVector_eq_hessianTrace`: for constant `A`, `tr(A D²u)` is the divergence of `A ∇u`.
* `IsWeakSolution.sub_of_const`: the difference of two weak solutions.
-/

open MeasureTheory TopologicalSpace Set Module
open scoped ENNReal Distributions

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The trace `tr(A B) = ∑_i B(e_i, A e_i)` of a matrix `A` and a bilinear form `B`. For the second
differential `B = D²u` this is the operator `∑ a_ij ∂_i ∂_j u`. -/
def hessianTrace (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] ℝ) : ℝ :=
  ∑ i, B (stdOrthonormalBasis ℝ E i) (A (stdOrthonormalBasis ℝ E i))

/-- The vector which represents a linear form, as a continuous linear map. -/
def dualVector (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    (E →L[ℝ] ℝ) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := (InnerProductSpace.toDual ℝ E).symm
      map_add' := map_add _
      map_smul' := fun a l ↦ by simp }

/-- The value of `dualVector`. -/
theorem dualVector_apply (l : E →L[ℝ] ℝ) :
    dualVector E l = (InnerProductSpace.toDual ℝ E).symm l := rfl

/-- A linear map evaluated at the vector which represents a linear form, in the standard orthonormal
basis. -/
theorem apply_dualVector_eq_sum {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] G) (l : E →L[ℝ] ℝ) : L (dualVector E l) =
      ∑ i, l (stdOrthonormalBasis ℝ E i) • L (stdOrthonormalBasis ℝ E i) := by
  rw [← (stdOrthonormalBasis ℝ E).sum_repr' (dualVector E l), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, real_inner_comm, dualVector_apply, InnerProductSpace.toDual_symm_apply]

/-- The trace `tr(D ∘ Bᵗ ∘ A)`, where `D` represents linear forms by vectors, is
`∑_i B(b_i, A b_i)` in every orthonormal basis. -/
theorem trace_dualVector_comp_flip_comp {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    LinearMap.trace ℝ E ((dualVector E).toLinearMap ∘ₗ B.flip.toLinearMap ∘ₗ A.toLinearMap) =
      ∑ i, B (b i) (A (b i)) := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

/-- The trace in any orthonormal basis. -/
theorem hessianTrace_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) : hessianTrace A B = ∑ i, B (b i) (A (b i)) :=
  (trace_dualVector_comp_flip_comp _ A B).symm.trans (trace_dualVector_comp_flip_comp b A B)

/-- The trace is additive in the bilinear form. -/
theorem hessianTrace_add (A : E →L[ℝ] E) (B B' : E →L[ℝ] E →L[ℝ] ℝ) :
    hessianTrace A (B + B') = hessianTrace A B + hessianTrace A B' := by
  simp only [hessianTrace, add_apply, Finset.sum_add_distrib]

/-- The trace of a difference of bilinear forms. -/
theorem hessianTrace_sub (A : E →L[ℝ] E) (B B' : E →L[ℝ] E →L[ℝ] ℝ) :
    hessianTrace A (B - B') = hessianTrace A B - hessianTrace A B' := by
  simp only [hessianTrace, sub_apply, Finset.sum_sub_distrib]

/-- The trace is homogeneous in the bilinear form. -/
theorem hessianTrace_smul (A : E →L[ℝ] E) (a : ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    hessianTrace A (a • B) = a * hessianTrace A B := by
  simp only [hessianTrace, smul_apply, smul_eq_mul, Finset.mul_sum]

/-- The trace is additive in the matrix. -/
theorem hessianTrace_sub_left (A A' : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    hessianTrace (A - A') B = hessianTrace A B - hessianTrace A' B := by
  simp only [hessianTrace, sub_apply, map_sub, Finset.sum_sub_distrib]

/-- The bound `|tr(A B)| ≤ n ‖A‖ ‖B‖`, where `n` is the dimension. -/
theorem abs_hessianTrace_le (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    |hessianTrace A B| ≤ finrank ℝ E * (‖A‖ * ‖B‖) := by
  set e := stdOrthonormalBasis ℝ E
  refine (norm_sum_le_of_le (f := fun i ↦ B (e i) (A (e i))) (n := fun _ ↦ ‖A‖ * ‖B‖) Finset.univ
    fun i _ ↦ ?_).trans_eq (by simp)
  have h1 := (B (e i)).le_of_opNorm_le_of_le (B.le_opNorm (e i)) (A.le_opNorm (e i))
  rwa [e.norm_eq_one, mul_one, mul_one, mul_comm] at h1

/-- The trace of an elliptic matrix with the scalar product. -/
theorem le_hessianTrace_innerSL {lam : ℝ} {A : E →L[ℝ] E}
    (hA : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) :
    finrank ℝ E * lam ≤ hessianTrace A (innerSL ℝ) := by
  set e := stdOrthonormalBasis ℝ E
  calc finrank ℝ E * lam = ∑ _i : Fin (finrank ℝ E), lam := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
        have h1 := hA (e i)
        rw [e.norm_eq_one, one_pow, mul_one, real_inner_comm] at h1
        exact h1

/-- If `I` is symmetric and the symmetric part of the matrix `a` is the diagonal matrix with the
entries `m_i`, then `∑_{ij} a_ij I_ij = ∑_i m_i I_ii`. -/
theorem sum_sum_mul_eq_of_add_eq_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a I : ι → ι → ℝ} {m : ι → ℝ} (ha : ∀ i j, a j i + a i j = if i = j then 2 * m i else 0)
    (hI : ∀ i j, I i j = I j i) : ∑ i, ∑ j, a i j * I i j = ∑ i, m i * I i i := by
  have h1 : ∑ i, ∑ j, a i j * I i j = ∑ i, ∑ j, a j i * I i j := Finset.sum_comm.trans
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hI])
  have h2 : ∑ i, ∑ j, (a j i + a i j) * I i j = 2 * ∑ i, ∑ j, a i j * I i j := by
    simp only [add_mul, Finset.sum_add_distrib]
    rw [← h1, two_mul]
  simp only [ha, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc,
    ← Finset.mul_sum] at h2
  linarith

/-- The trace in the basis which diagonalizes the symmetric part of `A`. -/
theorem hessianTrace_eq_sum_of_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) {A : E →L[ℝ] E} {m : ι → ℝ}
    (hb : ∀ i j, inner ℝ (A (b j)) (b i) + inner ℝ (A (b i)) (b j) = if i = j then 2 * m i else 0)
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : ∀ v w, B v w = B w v) :
    hessianTrace A B = ∑ i, m i * B (b i) (b i) := by
  rw [hessianTrace_eq_sum b, ← sum_sum_mul_eq_of_add_eq_diagonal hb fun i j ↦ hB (b i) (b j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [← b.sum_repr' (A (b i))]
  simp only [map_sum, map_smul, smul_eq_mul, real_inner_comm]

/-- The divergence of `A ∇u` for a constant matrix, in terms of the symmetric form `B = D²u`. -/
theorem sum_inner_dualVector_eq_hessianTrace (A : E →L[ℝ] E) {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ v w, B v w = B w v) :
    ∑ i, inner ℝ (stdOrthonormalBasis ℝ E i) (A (dualVector E (B (stdOrthonormalBasis ℝ E i)))) =
      hessianTrace A B := by
  have h1 : B.flip = B := ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ hB w v
  rw [hessianTrace, ← trace_dualVector_comp_flip_comp, h1, ← LinearMap.comp_assoc,
    LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  rfl

variable [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

/-- **The difference of two weak solutions** of equations with the same constant matrix. -/
theorem IsWeakSolution.sub_of_const {A₀ : E →L[ℝ] E} {f g u v : E → ℝ}
    (hu : IsWeakSolution Ω (fun _ ↦ A₀) 0 f 0 u) (hv : IsWeakSolution Ω (fun _ ↦ A₀) 0 g 0 v)
    (hf : LocallyIntegrableOn f Ω) (hg : LocallyIntegrableOn g Ω) :
    IsWeakSolution Ω (fun _ ↦ A₀) 0 (f - g) 0 (u - v) := by
  have hflux {w : E → ℝ} (hw : MemWkp volume Ω 2 1 w) :
      MemLp (fun x ↦ A₀ (weakGrad Ω w x)) 2 (volume.restrict (Ω : Set E)) :=
    (A₀.comp (dualVector E)).comp_memLp' (hw.memLp_weakFDeriv le_rfl)
  have h0 (w : E → ℝ) : MemLp (fun x ↦ weakFDeriv volume Ω w x ((0 : E → E) x)) 2
      (volume.restrict (Ω : Set E)) := by simp
  simpa using! hu.sub_of_memLp hv (hflux hu.1) (hflux hv.1) (h0 u) (h0 v) hf hg .zero .zero

end EllipticRegularity
