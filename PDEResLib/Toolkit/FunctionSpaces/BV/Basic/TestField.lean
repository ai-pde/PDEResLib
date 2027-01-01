import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Frobenius

/-!
# Test fields and their divergence

Let `E` be a finite-dimensional real inner-product space (the domain) and `F` a real inner-product
space (the values). The total variation of `u : E → F` is defined by testing `u` against the
divergence of smooth compactly supported fields `Φ` with values in the space of linear maps
`E → F`, normed by the Frobenius (Hilbert–Schmidt) norm. This file sets up that space of values
and the divergence.

## Main definitions

* `PDEResLib.HSHom E F`: linear maps `E → F` with the Frobenius inner product
  `⟪A, B⟫ = ∑ i, ⟪A bᵢ, B bᵢ⟫`. It is an abbreviation of `FrobeniusMultilinear E F 1`, the space in
  which first derivatives are measured in the bundled Sobolev spaces.
* `PDEResLib.HSHom.eval v : HSHom E F →L[ℝ] F`: evaluation at `v`.
* `PDEResLib.HSHom.ofCLM : (E →L[ℝ] F) ≃L[ℝ] HSHom E F`: the identity, as a continuous linear
  equivalence between the operator norm and the Frobenius norm.
* `PDEResLib.fieldDiv Φ x = ∑ i, (∂ᵢ Φ)(x) bᵢ`: the divergence of `Φ : E → HSHom E F`, a function
  with values in `F` (the row-wise divergence of a matrix field).

## Main results

* `PDEResLib.HSHom.inner_eq_sum`, `PDEResLib.HSHom.norm_sq_eq_sum`: the inner product and the norm
  in any orthonormal basis.
* `PDEResLib.fieldDiv_eq_sum`: the divergence may be computed in any orthonormal basis.
* `PDEResLib.integrable_inner_testFunction`, `PDEResLib.integrable_inner_fieldDiv`: for a test
  field `Φ` on `Ω` and `u` locally integrable on `Ω`, `⟪u, div Φ⟫` is integrable.
-/

open MeasureTheory TopologicalSpace Distributions Module
open scoped ENNReal RealInnerProductSpace ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-! ### Linear maps with the Frobenius norm -/

/-- Linear maps `E → F` with the Frobenius (Hilbert–Schmidt) inner product. -/
abbrev HSHom (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] := FrobeniusMultilinear E F 1

namespace HSHom

variable (E F) in
/-- The identity from linear maps with the operator norm to linear maps with the Frobenius norm. -/
def ofCLM : (E →L[ℝ] F) ≃L[ℝ] HSHom E F :=
  (continuousMultilinearCurryFin1 ℝ E F).symm.toContinuousLinearEquiv.trans
    (FrobeniusMultilinear.continuousLinearEquiv E F 1).symm

/-- Evaluation of a linear map at `v`, continuous for the Frobenius norm. -/
def eval (v : E) : HSHom E F →L[ℝ] F :=
  (ContinuousLinearMap.apply ℝ F v) ∘L ((ofCLM E F).symm : HSHom E F →L[ℝ] E →L[ℝ] F)

/-- `eval v A` is the value of the underlying multilinear map at the constant tuple `v`. -/
theorem eval_eq (v : E) (A : HSHom E F) : eval v A = A.ofFrobenius fun _ ↦ v := rfl

/-- Evaluation of `ofCLM L` is evaluation of `L`. -/
@[simp]
theorem eval_ofCLM (v : E) (L : E →L[ℝ] F) : eval v (ofCLM E F L) = L v := by
  simp [eval]

/-- The value of the linear map underlying `A` at `v` is `eval v A`. -/
@[simp]
theorem ofCLM_symm_apply (A : HSHom E F) (v : E) : (ofCLM E F).symm A v = eval v A := rfl

/-- Evaluation is additive in the vector. -/
theorem eval_add (v w : E) (A : HSHom E F) : eval (v + w) A = eval v A + eval w A :=
  map_add ((ofCLM E F).symm A) v w

/-- Evaluation is homogeneous in the vector. -/
theorem eval_smul (c : ℝ) (v : E) (A : HSHom E F) : eval (c • v) A = c • eval v A :=
  map_smul ((ofCLM E F).symm A) c v

/-- Evaluation commutes with finite sums in the vector. -/
theorem eval_sum {ι : Type*} (s : Finset ι) (v : ι → E) (A : HSHom E F) :
    eval (∑ i ∈ s, v i) A = ∑ i ∈ s, eval (v i) A :=
  map_sum ((ofCLM E F).symm A) v s

/-- Two elements of `HSHom E F` with the same values are equal. -/
theorem ext_eval {A B : HSHom E F} (h : ∀ v, eval v A = eval v B) : A = B :=
  (ofCLM E F).symm.injective (ContinuousLinearMap.ext h)

variable {ι : Type*} [Fintype ι]

/-- The Frobenius inner product in an orthonormal basis: `⟪A, B⟫ = ∑ i, ⟪A bᵢ, B bᵢ⟫`. -/
theorem inner_eq_sum (b : OrthonormalBasis ι ℝ E) (A B : HSHom E F) :
    ⟪A, B⟫ = ∑ i, ⟪eval (b i) A, eval (b i) B⟫ := by
  rw [FrobeniusMultilinear.inner_eq_frobeniusInnerWith b, frobeniusInnerWith,
    ← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
  rfl

/-- The Frobenius norm in an orthonormal basis: `‖A‖² = ∑ i, ‖A bᵢ‖²`. -/
theorem norm_sq_eq_sum (b : OrthonormalBasis ι ℝ E) (A : HSHom E F) :
    ‖A‖ ^ 2 = ∑ i, ‖eval (b i) A‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum b]
  simp only [real_inner_self_eq_norm_sq]

/-- The operator norm is bounded by the Frobenius norm: `‖A v‖ ≤ ‖A‖ ‖v‖`. -/
theorem norm_eval_le (v : E) (A : HSHom E F) : ‖eval v A‖ ≤ ‖A‖ * ‖v‖ := by
  simpa [eval_eq] using FrobeniusMultilinear.norm_ofFrobenius_apply_le A fun _ ↦ v

/-- The operator norm is at most the Frobenius norm. -/
theorem norm_le_norm_ofCLM (L : E →L[ℝ] F) : ‖L‖ ≤ ‖ofCLM E F L‖ :=
  L.opNorm_le_bound (norm_nonneg _) fun v ↦ by simpa using norm_eval_le v (ofCLM E F L)

/-- Composition with a continuous linear map on the values: `A ↦ L ∘ A`. -/
def postcomp (L : F →L[ℝ] G) : HSHom E F →L[ℝ] HSHom E G :=
  (ofCLM E G : (E →L[ℝ] G) →L[ℝ] HSHom E G) ∘L
    (ContinuousLinearMap.compL ℝ E F G L) ∘L ((ofCLM E F).symm : HSHom E F →L[ℝ] E →L[ℝ] F)

/-- `(L ∘ A) v = L (A v)`. -/
@[simp]
theorem eval_postcomp (L : F →L[ℝ] G) (v : E) (A : HSHom E F) :
    eval v (postcomp L A) = L (eval v A) := by
  simp [postcomp]

/-- `‖L ∘ A‖ ≤ ‖L‖ ‖A‖` for the operator norm of `L` and the Frobenius norms of `A` and
`L ∘ A`. -/
theorem norm_postcomp_le (L : F →L[ℝ] G) (A : HSHom E F) : ‖postcomp L A‖ ≤ ‖L‖ * ‖A‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq_eq_sum (stdOrthonormalBasis ℝ E),
    norm_sq_eq_sum (stdOrthonormalBasis ℝ E), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [eval_postcomp, ← mul_pow]
  gcongr
  exact L.le_opNorm _

/-- For real values the Frobenius norm is the operator norm. -/
theorem norm_ofCLM_real (ℓ : E →L[ℝ] ℝ) : ‖ofCLM E ℝ ℓ‖ = ‖ℓ‖ :=
  FrobeniusMultilinear.norm_toFrobenius_continuousMultilinearCurryFin1_symm ℓ

end HSHom

/-! ### The divergence -/

variable (E F) in
/-- The contraction `T ↦ ∑ i, T bᵢ bᵢ` of a linear map `T : E → HSHom E F`. The divergence of `Φ`
is the contraction of its derivative. -/
def contraction : (E →L[ℝ] HSHom E F) →L[ℝ] F :=
  ∑ i, HSHom.eval (stdOrthonormalBasis ℝ E i) ∘L
    ContinuousLinearMap.apply ℝ (HSHom E F) (stdOrthonormalBasis ℝ E i)

/-- The contraction in the standard orthonormal basis. -/
theorem contraction_apply (T : E →L[ℝ] HSHom E F) :
    contraction E F T = ∑ i, HSHom.eval (stdOrthonormalBasis ℝ E i)
      (T (stdOrthonormalBasis ℝ E i)) := by
  simp [contraction]

/-- The contraction may be computed in any orthonormal basis. -/
theorem contraction_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (T : E →L[ℝ] HSHom E F) : contraction E F T = ∑ i, HSHom.eval (b i) (T (b i)) := by
  classical
  set a := stdOrthonormalBasis ℝ E
  have key : ∀ i, HSHom.eval (b i) (T (b i)) =
      ∑ j, ∑ k, (⟪a j, b i⟫ * ⟪b i, a k⟫) • HSHom.eval (a k) (T (a j)) := fun i ↦ by
    conv_lhs => rw [← a.sum_repr' (b i)]
    simp only [HSHom.eval_sum, HSHom.eval_smul, map_sum, map_smul, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_comm (b i) (a k)]
  simp only [key, contraction_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, b.sum_inner_mul_inner, a.inner_eq_ite, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

/-- The **divergence** `∑ i, (∂ᵢ Φ)(x) bᵢ` of a field `Φ` of linear maps `E → F`, a function with
values in `F`. -/
def fieldDiv (Φ : E → HSHom E F) (x : E) : F := contraction E F (fderiv ℝ Φ x)

/-- The divergence may be computed in any orthonormal basis. -/
theorem fieldDiv_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (Φ : E → HSHom E F) (x : E) :
    fieldDiv Φ x = ∑ i, HSHom.eval (b i) (fderiv ℝ Φ x (b i)) :=
  contraction_eq_sum b _

/-- The divergence as a sum of partial derivatives of the columns `x ↦ Φ x bᵢ`. -/
theorem fieldDiv_eq_sum_fderiv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {Φ : E → HSHom E F} {x : E} (hΦ : DifferentiableAt ℝ Φ x) :
    fieldDiv Φ x = ∑ i, fderiv ℝ (fun y ↦ HSHom.eval (b i) (Φ y)) x (b i) := by
  rw [fieldDiv_eq_sum b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : HasFDerivAt (fun y ↦ HSHom.eval (b i) (Φ y))
      ((HSHom.eval (b i)) ∘L fderiv ℝ Φ x) x :=
    (HSHom.eval (b i)).hasFDerivAt.comp x hΦ.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- The divergence commutes with linear maps on the values. -/
theorem fieldDiv_postcomp (L : F →L[ℝ] G) {Φ : E → HSHom E F} {x : E}
    (hΦ : DifferentiableAt ℝ Φ x) :
    fieldDiv (fun y ↦ HSHom.postcomp L (Φ y)) x = L (fieldDiv Φ x) := by
  have h : HasFDerivAt (fun y ↦ HSHom.postcomp L (Φ y))
      ((HSHom.postcomp L) ∘L fderiv ℝ Φ x) x :=
    (HSHom.postcomp L).hasFDerivAt.comp x hΦ.hasFDerivAt
  rw [fieldDiv, h.fderiv]
  simp [fieldDiv, contraction_apply]

section TestField

variable {Ω : Opens E}

/-- The divergence of a test field on `Ω`, as an `F`-valued test function on `Ω`. -/
def divTest (Φ : 𝓓(Ω, HSHom E F)) : 𝓓(Ω, F) :=
  TestFunction.postcompCLM (contraction E F) (TestFunction.fderivCLM ℝ ⊤ ⊤ Φ)

/-- `divTest Φ` is the divergence of `Φ`. -/
@[simp]
theorem divTest_apply (Φ : 𝓓(Ω, HSHom E F)) (x : E) : divTest Φ x = fieldDiv Φ x := by
  rw [divTest, TestFunction.postcompCLM_apply, Function.comp_apply,
    TestFunction.fderivCLM_apply_of_le _ le_top, fieldDiv]

/-- The divergence of test fields is additive. -/
theorem divTest_add (Φ Ψ : 𝓓(Ω, HSHom E F)) : divTest (Φ + Ψ) = divTest Φ + divTest Ψ := by
  simp [divTest]

/-- The divergence of test fields is homogeneous. -/
theorem divTest_smul (c : ℝ) (Φ : 𝓓(Ω, HSHom E F)) : divTest (c • Φ) = c • divTest Φ := by
  simp [divTest]

/-- The divergence of test fields commutes with negation. -/
theorem divTest_neg (Φ : 𝓓(Ω, HSHom E F)) : divTest (-Φ) = -divTest Φ := by
  simp [divTest]

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- For `u` locally integrable on `Ω` and a test function `ψ` on `Ω`, `⟪u, ψ⟫` is integrable. -/
theorem integrable_inner_testFunction [NormedSpace ℝ E] {u : E → F} (hu : LocallyIntegrableOn u Ω μ)
    (ψ : 𝓓(Ω, F)) : Integrable (fun x ↦ ⟪u x, ψ x⟫) μ := by
  refine (ψ.integrable_bilin (innerSL ℝ) hu).congr (.of_forall fun x ↦ ?_)
  exact real_inner_comm _ _

/-- For `u` locally integrable on `Ω` and a test field `Φ` on `Ω`, `⟪u, div Φ⟫` is integrable. -/
theorem integrable_inner_fieldDiv {u : E → F} (hu : LocallyIntegrableOn u Ω μ)
    (Φ : 𝓓(Ω, HSHom E F)) : Integrable (fun x ↦ ⟪u x, fieldDiv Φ x⟫) μ := by
  simpa only [divTest_apply] using integrable_inner_testFunction hu (divTest Φ)

end TestField

end PDEResLib
