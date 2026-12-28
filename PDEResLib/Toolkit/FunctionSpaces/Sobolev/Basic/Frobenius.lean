import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Defs

/-!
# The pointwise norm of derivatives: the Frobenius norm of multilinear maps

The bundled Sobolev spaces measure the weak differential `D^j u(x)`, a continuous `j`-multilinear
map `E₂^j → F₂`, pointwise in one fixed norm. Here `E₂` is a finite-dimensional real inner-product
space and `F₂` any real normed space. With `b = stdOrthonormalBasis ℝ E₂`,

`‖A‖ = (Σ_{s : Fin j → Fin n} ‖A (b ∘ s)‖²)^{1/2}`,  `n = dim E₂`,

the `ℓ²` norm of the values of `A` on tuples of basis vectors. It is equivalent to the operator
norm, so `W^{k,p}(Ω; F₂)` is a Banach space for every Banach space `F₂`.

When `F₂` is an inner-product space, this norm is the **Frobenius (Hilbert–Schmidt) norm**: it is
induced by the Frobenius inner product `⟪A, B⟫ = Σ_s ⟪A (b ∘ s), B (b ∘ s)⟫`
(`PDEResLib.frobeniusInnerWith`, defined in `Sobolev/Basic/Defs.lean`), and it does not depend on
the orthonormal basis. This makes `H^k = W^{k,2}` a Hilbert space for Hilbert-valued functions.
For other `F₂` the norm depends on the choice of `b` (all choices give equivalent norms).

## Main definitions

* `PDEResLib.FrobeniusMultilinear E₂ F₂ j`: a type synonym (a one-field structure, as `WithLp`)
  for `E₂ [×j]→L[ℝ] F₂`, with `toFrobenius`/`ofFrobenius`, carrying the norm above. The
  operator-norm instances of `ContinuousMultilinearMap` are not inherited.
* `PDEResLib.FrobeniusMultilinear.toPiLpStd`, `toPiLpStdₗᵢ`: the values on tuples of vectors of
  `stdOrthonormalBasis ℝ E₂`, a linear isometry into `PiLp 2 (fun _ : Fin j → Fin n ↦ F₂)`; it
  defines the norm (`NormedAddCommGroup.induced`).
* `PDEResLib.FrobeniusMultilinear.continuousLinearEquiv`: the identity map to the operator-norm
  space, a continuous linear equivalence (so the topology is the expected one).
* `PDEResLib.FrobeniusMultilinear.instInnerProductSpace`: for inner-product `F₂`, the Frobenius
  inner product, inducing the norm above.
* `PDEResLib.FrobeniusMultilinear.toPiLp b`: for inner-product `F₂`, the values on tuples of
  vectors of any orthonormal basis `b`, a linear isometry into `ℓ²`.
* `PDEResLib.frobeniusInnerₗ`: the Frobenius inner product as a bilinear form.

## Main results

* `PDEResLib.frobeniusInnerWith_eq`: the Frobenius inner product does not depend on the
  orthonormal basis (the two bases may have different index types); hence
  `FrobeniusMultilinear.norm_sq_eq_sum`: for inner-product `F₂`, `‖A‖² = Σ_s ‖A (b ∘ s)‖²` in any
  orthonormal basis `b`.
* `PDEResLib.FrobeniusMultilinear.inner_eq_sum_inner_orthonormalBasis`: the Frobenius inner
  product over `𝕜 = ℝ` or `ℂ` may be computed in any orthonormal basis.
* `PDEResLib.frobeniusInner_comm`, `frobeniusInner_add_left`, `frobeniusInner_smul_left`, ...,
  `frobeniusInner_self_nonneg`, `frobeniusInner_self_eq_zero`: algebraic properties.
* `PDEResLib.FrobeniusMultilinear.instCompleteSpace`: a Banach space whenever `F₂` is (no
  finite-dimensionality of `F₂` is needed), and a Hilbert space whenever `F₂` is one.
* `PDEResLib.finiteDimensional_continuousMultilinearMap`: the instance
  `FiniteDimensional ℝ (E [×j]→L[ℝ] F)` for finite-dimensional `E`, `F`.
* `PDEResLib.enorm_toFrobenius_sq`: `‖A‖ₑ² = Σ_s ‖A (b ∘ s)‖ₑ²` for `b = stdOrthonormalBasis ℝ E₂`.
* `PDEResLib.FrobeniusMultilinear.norm_ofFrobenius_le`: `‖A‖_op ≤ ‖A‖`, and
  `norm_le_sqrt_finrank_pow_mul`: `‖A‖ ≤ √(n ^ j) ‖A‖_op`.
* Low orders: `norm_toFrobenius_of_fin_zero` (`‖A‖ = ‖A 0‖` for `j = 0`, any `F₂`),
  `norm_toFrobenius_sq_of_fin_one` (`‖A‖² = Σ_k ‖A (b k)‖²` for `j = 1`, inner-product `F₂`), and
  `norm_toFrobenius_of_fin_one` (`‖A‖ = ‖A‖_op` for `j = 1` and `F₂ = ℝ`; false for general
  `F₂`).

## Implementation notes

* **Scalars.** The module, normed-space and inner-product structures are generic over the scalars
  `𝕜` acting on `F₂` (`[SMulCommClass ℝ 𝕜 F₂]`; `𝕜 = ℝ` or `ℂ` for the inner product, with
  `inner_eq_sum_inner_ofFrobenius`), so `ℂ`-valued maps form a complex Hilbert space. The real
  structure is the case `𝕜 = ℝ` (one instance family, no diamond); for `𝕜 = ℝ` the inner product
  is `frobeniusInner`.
* The norm is induced by the injective linear map `toPiLpStd` (`NormedAddCommGroup.induced`), for
  every normed `F₂`. For inner-product `F₂`, `instInnerProductSpace` adds the Frobenius inner
  product `⟪A, B⟫ = frobeniusInner j A.ofFrobenius B.ofFrobenius` (definitionally) on top of this
  norm, so there is a single norm and no instance diamond.
* Fixing one basis is what allows non-Hilbert values: a basis-free `ℓ²`-type norm of
  multilinear maps into a Banach space (the γ-radonifying norm) needs Gaussian measures, and the
  operator norm does not make `H^k` a Hilbert space (for `k ≥ 2`, or vector values and `k = 1`).
* Since `FrobeniusMultilinear` is a new type, its only topology is the one of this norm, and
  `FrobeniusMultilinear.continuousLinearEquiv` identifies it with the operator-norm topology.
-/

open Module Finset
open scoped RealInnerProductSpace

noncomputable section

namespace PDEResLib

section Expansion

variable {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {j : ℕ} {ι : Type*} [Fintype ι]

/-- Expansion of a continuous multilinear map in an orthonormal basis:
`A v = Σ_s (Π_i ⟪b (s i), v i⟫) • A (b ∘ s)`. -/
theorem continuousMultilinearMap_apply_eq_sum (b : OrthonormalBasis ι ℝ E₂)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E₂) G) (v : Fin j → E₂) :
    A v = ∑ s : Fin j → ι, (∏ i, ⟪b (s i), v i⟫) • A (fun i ↦ b (s i)) := by
  classical
  conv_lhs => rw [show v = fun i ↦ ∑ k, ⟪b k, v i⟫ • b k from
    funext fun i ↦ (b.sum_repr' (v i)).symm]
  rw [A.map_sum]
  simp_rw [A.map_smul_univ]

/-- Two continuous multilinear maps that agree on all tuples of vectors of an orthonormal basis
are equal. -/
theorem continuousMultilinearMap_ext_orthonormalBasis (b : OrthonormalBasis ι ℝ E₂)
    {A B : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E₂) G}
    (h : ∀ s : Fin j → ι, A (fun i ↦ b (s i)) = B (fun i ↦ b (s i))) : A = B := by
  ext v
  rw [continuousMultilinearMap_apply_eq_sum b A, continuousMultilinearMap_apply_eq_sum b B]
  simp_rw [h]

end Expansion

section FrobeniusWith

variable {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
  {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] {j : ℕ}
  {ι : Type*} [Fintype ι] {ι' : Type*} [Fintype ι']

/-- `∏ i, ⟪b (s i), b (s i)⟫` equals one. -/
private lemma prod_inner_self (b : OrthonormalBasis ι ℝ E₂) (s : Fin j → ι) :
    ∏ i, ⟪b (s i), b (s i)⟫ = 1 :=
  Finset.prod_eq_one fun i _ ↦ by rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow]

/-- If `s ≠ s'`, then `∏ i, ⟪b (s i), b (s' i)⟫` vanishes. -/
private lemma prod_inner_of_ne (b : OrthonormalBasis ι ℝ E₂) {s s' : Fin j → ι} (h : s ≠ s') :
    ∏ i, ⟪b (s i), b (s' i)⟫ = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ s' i := by
    by_contra! h'
    exact h (funext h')
  exact Finset.prod_eq_zero (mem_univ i) (b.orthonormal.2 hi)

/-- Parseval's identity for tuples: `Σ_t Π_i ⟪x i, b' (t i)⟫ ⟪y i, b' (t i)⟫ = Π_i ⟪x i, y i⟫`. -/
private lemma sum_prod_inner_mul_inner (b' : OrthonormalBasis ι' ℝ E₂) (x y : Fin j → E₂) :
    ∑ t : Fin j → ι', ∏ i, (⟪x i, b' (t i)⟫ * ⟪y i, b' (t i)⟫) = ∏ i, ⟪x i, y i⟫ := by
  classical
  rw [← Fintype.prod_sum (fun i k ↦ ⟪x i, b' k⟫ * ⟪y i, b' k⟫)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← b'.sum_inner_mul_inner]
  simp_rw [real_inner_comm (b' _) (y i)]

/-- **Basis independence** of the Frobenius inner product. -/
theorem frobeniusInnerWith_eq (b : OrthonormalBasis ι ℝ E₂) (b' : OrthonormalBasis ι' ℝ E₂)
    (j : ℕ) (A B : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E₂) F₂) :
    frobeniusInnerWith b j A B = frobeniusInnerWith b' j A B := by
  unfold frobeniusInnerWith
  symm
  simp_rw [continuousMultilinearMap_apply_eq_sum b A (fun i ↦ b' _),
    continuousMultilinearMap_apply_eq_sum b B (fun i ↦ b' _), sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.prod_mul_distrib,
    sum_prod_inner_mul_inner b' (fun i ↦ b (s i))]
  rw [Finset.sum_eq_single s (fun s' _ h ↦ by rw [prod_inner_of_ne b (Ne.symm h), zero_mul])
    (fun h ↦ absurd (mem_univ s) h), prod_inner_self, one_mul]

section Algebra

variable (b : OrthonormalBasis ι ℝ E₂)
  (A A₁ A₂ B B₁ B₂ : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E₂) F₂)

/-- `frobeniusInnerWith b j` is symmetric in its last two arguments. -/
theorem frobeniusInnerWith_comm :
    frobeniusInnerWith b j A B = frobeniusInnerWith b j B A := by
  simp_rw [frobeniusInnerWith, real_inner_comm]

/-- `frobeniusInnerWith` preserves addition in the first argument. -/
theorem frobeniusInnerWith_add_left :
    frobeniusInnerWith b j (A₁ + A₂) B =
      frobeniusInnerWith b j A₁ B + frobeniusInnerWith b j A₂ B := by
  simp [frobeniusInnerWith, inner_add_left, Finset.sum_add_distrib]

/-- `frobeniusInnerWith` preserves addition in the second argument. -/
theorem frobeniusInnerWith_add_right :
    frobeniusInnerWith b j A (B₁ + B₂) =
      frobeniusInnerWith b j A B₁ + frobeniusInnerWith b j A B₂ := by
  simp [frobeniusInnerWith, inner_add_right, Finset.sum_add_distrib]

/-- `frobeniusInnerWith b j (c • A) B` equals `c * frobeniusInnerWith b j A B`. -/
theorem frobeniusInnerWith_smul_left (c : ℝ) :
    frobeniusInnerWith b j (c • A) B = c * frobeniusInnerWith b j A B := by
  simp [frobeniusInnerWith, real_inner_smul_left, Finset.mul_sum]

/-- `frobeniusInnerWith b j A (c • B)` equals `c * frobeniusInnerWith b j A B`. -/
theorem frobeniusInnerWith_smul_right (c : ℝ) :
    frobeniusInnerWith b j A (c • B) = c * frobeniusInnerWith b j A B := by
  simp [frobeniusInnerWith, real_inner_smul_right, Finset.mul_sum]

/-- The Frobenius square norm is the sum of the squared norms of the values on basis tuples. -/
theorem frobeniusInnerWith_self :
    frobeniusInnerWith b j A A = ∑ s : Fin j → ι, ‖A (fun i ↦ b (s i))‖ ^ 2 := by
  simp_rw [frobeniusInnerWith, real_inner_self_eq_norm_sq]

/-- `frobeniusInnerWith b j A A` is nonnegative. -/
theorem frobeniusInnerWith_self_nonneg : 0 ≤ frobeniusInnerWith b j A A := by
  rw [frobeniusInnerWith_self]
  positivity

/-- `frobeniusInnerWith b j A A` vanishes if and only if `A` vanishes. -/
theorem frobeniusInnerWith_self_eq_zero : frobeniusInnerWith b j A A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, frobeniusInnerWith]⟩
  rw [frobeniusInnerWith_self, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity] at h
  refine continuousMultilinearMap_ext_orthonormalBasis b fun s ↦ ?_
  simpa using h s (mem_univ s)

end Algebra

end FrobeniusWith

section FrobeniusInner

variable {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] {j : ℕ}
  {ι : Type*} [Fintype ι]
  (A A₁ A₂ B B₁ B₂ : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E₂) F₂)

/-- The canonical Frobenius inner product may be computed in any orthonormal basis. -/
theorem frobeniusInner_eq_frobeniusInnerWith (b : OrthonormalBasis ι ℝ E₂) :
    frobeniusInner j A B = frobeniusInnerWith b j A B :=
  frobeniusInnerWith_eq _ _ _ _ _

/-- `frobeniusInner j` is symmetric in its last two arguments. -/
theorem frobeniusInner_comm : frobeniusInner j A B = frobeniusInner j B A :=
  frobeniusInnerWith_comm _ _ _

/-- `frobeniusInner` preserves addition in the first argument. -/
theorem frobeniusInner_add_left :
    frobeniusInner j (A₁ + A₂) B = frobeniusInner j A₁ B + frobeniusInner j A₂ B :=
  frobeniusInnerWith_add_left _ _ _ _

/-- `frobeniusInner` preserves addition in the second argument. -/
theorem frobeniusInner_add_right :
    frobeniusInner j A (B₁ + B₂) = frobeniusInner j A B₁ + frobeniusInner j A B₂ :=
  frobeniusInnerWith_add_right _ _ _ _

/-- `frobeniusInner j (c • A) B` equals `c * frobeniusInner j A B`. -/
theorem frobeniusInner_smul_left (c : ℝ) :
    frobeniusInner j (c • A) B = c * frobeniusInner j A B :=
  frobeniusInnerWith_smul_left _ _ _ _

/-- `frobeniusInner j A (c • B)` equals `c * frobeniusInner j A B`. -/
theorem frobeniusInner_smul_right (c : ℝ) :
    frobeniusInner j A (c • B) = c * frobeniusInner j A B :=
  frobeniusInnerWith_smul_right _ _ _ _

/-- `frobeniusInner j A A` is nonnegative. -/
theorem frobeniusInner_self_nonneg : 0 ≤ frobeniusInner j A A :=
  frobeniusInnerWith_self_nonneg _ _

/-- `frobeniusInner j A A` vanishes if and only if `A` vanishes. -/
theorem frobeniusInner_self_eq_zero : frobeniusInner j A A = 0 ↔ A = 0 :=
  frobeniusInnerWith_self_eq_zero _ _

variable (E₂ F₂ j) in
/-- The Frobenius inner product as a bilinear form. -/
def frobeniusInnerₗ :
    ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E₂) F₂ →ₗ[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E₂) F₂ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (frobeniusInner j) frobeniusInner_add_left
    (fun c A B ↦ frobeniusInner_smul_left A B c) frobeniusInner_add_right
    (fun c A B ↦ frobeniusInner_smul_right A B c)

/-- `frobeniusInnerₗ E₂ F₂ j A B` equals `frobeniusInner j A B`. -/
@[simp]
theorem frobeniusInnerₗ_apply : frobeniusInnerₗ E₂ F₂ j A B = frobeniusInner j A B := rfl

end FrobeniusInner

/-! ### The type synonym -/

/-- The space `E₂ [×j]→L[ℝ] F₂` of continuous `j`-multilinear maps, equipped (for a
finite-dimensional inner-product space `E₂`) with the norm `‖A‖ = (Σ_s ‖A (b ∘ s)‖²)^{1/2}`,
`b = stdOrthonormalBasis ℝ E₂`, instead of the operator norm. For an inner-product space `F₂` it is
the **Frobenius (Hilbert–Schmidt) norm**, independent of the orthonormal basis and induced by the
inner product `frobeniusInner`; then the space is a Hilbert space when `F₂` is complete.

Elements are built with `FrobeniusMultilinear.toFrobenius` and unpacked with
`FrobeniusMultilinear.ofFrobenius`, as for `WithLp`. -/
structure FrobeniusMultilinear (E₂ F₂ : Type*) [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (j : ℕ) where
  /-- View a continuous multilinear map as an element of `FrobeniusMultilinear E₂ F₂ j`. -/
  toFrobenius ::
  /-- The continuous multilinear map underlying an element of `FrobeniusMultilinear E₂ F₂ j`. -/
  ofFrobenius : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E₂) F₂

namespace FrobeniusMultilinear

section Algebraic

variable (E₂ F₂ : Type*) [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (j : ℕ)

/-- `FrobeniusMultilinear.ofFrobenius` and `FrobeniusMultilinear.toFrobenius` as an
equivalence. -/
@[simps]
protected def equiv :
    FrobeniusMultilinear E₂ F₂ j ≃ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E₂) F₂ where
  toFun := ofFrobenius
  invFun := toFrobenius
  left_inv _ := rfl
  right_inv _ := rfl

/-- The additive commutative group structure on `FrobeniusMultilinear E₂ F₂ j`. -/
instance instAddCommGroup : AddCommGroup (FrobeniusMultilinear E₂ F₂ j) :=
  (FrobeniusMultilinear.equiv E₂ F₂ j).addCommGroup

/-- The module structure over any ring of scalars `𝕜` acting on `F₂` (commuting with the real
scalars), transported from `ContinuousMultilinearMap`: `(c • A) v = c • A v`. For `𝕜 = ℝ` this is
the real vector space structure; for `ℂ`-valued maps it is the complex one. -/
instance instModule {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 F₂] [SMulCommClass ℝ 𝕜 F₂]
    [ContinuousConstSMul 𝕜 F₂] : Module 𝕜 (FrobeniusMultilinear E₂ F₂ j) :=
  fast_instance%
    ({ FrobeniusMultilinear.equiv E₂ F₂ j with map_add' := fun _ _ ↦ rfl } : _ ≃+ _).module 𝕜

/-- The successive scalar actions of `R` and `𝕜` are compatible with scalar multiplication on
`FrobeniusMultilinear E₂ F₂ j`. -/
instance instIsScalarTower {R 𝕜 : Type*} [Semiring R] [Semiring 𝕜] [Module R F₂] [Module 𝕜 F₂]
    [SMulCommClass ℝ R F₂] [SMulCommClass ℝ 𝕜 F₂] [ContinuousConstSMul R F₂]
    [ContinuousConstSMul 𝕜 F₂] [SMul R 𝕜] [IsScalarTower R 𝕜 F₂] :
    IsScalarTower R 𝕜 (FrobeniusMultilinear E₂ F₂ j) :=
  ⟨fun c d A ↦ congrArg toFrobenius (smul_assoc c d A.ofFrobenius)⟩

/-- The scalar actions of `R` and `𝕜` commute on `FrobeniusMultilinear E₂ F₂ j`. -/
instance instSMulCommClass {R 𝕜 : Type*} [Semiring R] [Semiring 𝕜] [Module R F₂] [Module 𝕜 F₂]
    [SMulCommClass ℝ R F₂] [SMulCommClass ℝ 𝕜 F₂] [ContinuousConstSMul R F₂]
    [ContinuousConstSMul 𝕜 F₂] [SMulCommClass R 𝕜 F₂] :
    SMulCommClass R 𝕜 (FrobeniusMultilinear E₂ F₂ j) :=
  ⟨fun c d A ↦ congrArg toFrobenius (smul_comm c d A.ofFrobenius)⟩

variable {E₂ F₂ j}

/-- `(toFrobenius A).ofFrobenius` equals `A`. -/
@[simp]
theorem ofFrobenius_toFrobenius (A : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E₂) F₂) :
    (toFrobenius A).ofFrobenius = A := rfl

/-- `toFrobenius A.ofFrobenius` equals `A`. -/
@[simp]
theorem toFrobenius_ofFrobenius (A : FrobeniusMultilinear E₂ F₂ j) :
    toFrobenius A.ofFrobenius = A := rfl

/-- If `A.ofFrobenius = B.ofFrobenius`, then `A` equals `B`. -/
@[ext]
theorem ext {A B : FrobeniusMultilinear E₂ F₂ j} (h : A.ofFrobenius = B.ofFrobenius) : A = B := by
  cases A; cases B; cases h; rfl

/-- `(0 : FrobeniusMultilinear E₂ F₂ j).ofFrobenius` vanishes. -/
@[simp] theorem ofFrobenius_zero : (0 : FrobeniusMultilinear E₂ F₂ j).ofFrobenius = 0 := rfl

/-- `(A + B).ofFrobenius` equals `A.ofFrobenius + B.ofFrobenius`. -/
@[simp]
theorem ofFrobenius_add (A B : FrobeniusMultilinear E₂ F₂ j) :
    (A + B).ofFrobenius = A.ofFrobenius + B.ofFrobenius := rfl

/-- `(-A).ofFrobenius` equals `-A.ofFrobenius`. -/
@[simp]
theorem ofFrobenius_neg (A : FrobeniusMultilinear E₂ F₂ j) :
    (-A).ofFrobenius = -A.ofFrobenius := rfl

/-- `(A - B).ofFrobenius` equals `A.ofFrobenius - B.ofFrobenius`. -/
@[simp]
theorem ofFrobenius_sub (A B : FrobeniusMultilinear E₂ F₂ j) :
    (A - B).ofFrobenius = A.ofFrobenius - B.ofFrobenius := rfl

/-- `ofFrobenius` commutes with scalars of any ring `𝕜` acting on `F₂`. -/
@[simp]
theorem ofFrobenius_smul {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 F₂] [SMulCommClass ℝ 𝕜 F₂]
    [ContinuousConstSMul 𝕜 F₂] (c : 𝕜) (A : FrobeniusMultilinear E₂ F₂ j) :
    (c • A).ofFrobenius = c • A.ofFrobenius := rfl

/-- `toFrobenius (0 : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E₂) F₂)` vanishes. -/
@[simp] theorem toFrobenius_zero :
    toFrobenius (0 : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E₂) F₂) = 0 := rfl

/-- `toFrobenius` preserves addition. -/
@[simp]
theorem toFrobenius_add (A B : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E₂) F₂) :
    toFrobenius (A + B) = toFrobenius A + toFrobenius B := rfl

/-- `toFrobenius` commutes with negation. -/
@[simp]
theorem toFrobenius_neg (A : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E₂) F₂) :
    toFrobenius (-A) = -toFrobenius A := rfl

/-- `toFrobenius` preserves subtraction. -/
@[simp]
theorem toFrobenius_sub (A B : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E₂) F₂) :
    toFrobenius (A - B) = toFrobenius A - toFrobenius B := rfl

/-- `toFrobenius` commutes with scalars of any ring `𝕜` acting on `F₂`. -/
@[simp]
theorem toFrobenius_smul {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 F₂] [SMulCommClass ℝ 𝕜 F₂]
    [ContinuousConstSMul 𝕜 F₂] (c : 𝕜) (A : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E₂) F₂) :
    toFrobenius (c • A) = c • toFrobenius A := rfl

variable (E₂ F₂ j) in
/-- `FrobeniusMultilinear.ofFrobenius` as a linear equivalence. -/
@[simps!]
protected def linearEquiv :
    FrobeniusMultilinear E₂ F₂ j ≃ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E₂) F₂ where
  __ := FrobeniusMultilinear.equiv E₂ F₂ j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Algebraic

/-! ### The norm: `ℓ²` of the values on the standard orthonormal basis -/

section Normed

variable {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {j : ℕ}

variable (E₂ F₂ j) in
/-- The values of a multilinear map on all tuples of vectors of the fixed orthonormal basis
`stdOrthonormalBasis ℝ E₂`, as a linear map into `PiLp 2`. It defines the norm of
`FrobeniusMultilinear E₂ F₂ j` (`FrobeniusMultilinear.norm_def`). -/
def toPiLpStd : FrobeniusMultilinear E₂ F₂ j →ₗ[ℝ]
    PiLp 2 (fun _ : Fin j → Fin (finrank ℝ E₂) ↦ F₂) where
  toFun A := WithLp.toLp 2 fun s ↦ A.ofFrobenius fun i ↦ stdOrthonormalBasis ℝ E₂ (s i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `toPiLpStd E₂ F₂ j A s` equals `A.ofFrobenius fun i ↦ stdOrthonormalBasis ℝ E₂ (s i)`. -/
@[simp]
theorem toPiLpStd_apply (A : FrobeniusMultilinear E₂ F₂ j) (s : Fin j → Fin (finrank ℝ E₂)) :
    toPiLpStd E₂ F₂ j A s = A.ofFrobenius fun i ↦ stdOrthonormalBasis ℝ E₂ (s i) := rfl

/-- A multilinear map is determined by its values on tuples of basis vectors. -/
theorem toPiLpStd_injective : Function.Injective (toPiLpStd E₂ F₂ j) := by
  refine (injective_iff_map_eq_zero _).2 fun A hA ↦ ext ?_
  refine continuousMultilinearMap_ext_orthonormalBasis (stdOrthonormalBasis ℝ E₂) fun s ↦ ?_
  have h := congrArg (fun G : PiLp 2 (fun _ : Fin j → Fin (finrank ℝ E₂) ↦ F₂) ↦ G s) hA
  simpa using h

/-- The **norm** of `FrobeniusMultilinear E₂ F₂ j`, induced by `toPiLpStd`:
`‖A‖ = (Σ_s ‖A (b ∘ s)‖²)^{1/2}` with `b = stdOrthonormalBasis ℝ E₂`. For an inner-product space
`F₂` this is the Frobenius norm, independent of the orthonormal basis (`norm_sq_eq_sum`). -/
instance instNormedAddCommGroup : NormedAddCommGroup (FrobeniusMultilinear E₂ F₂ j) :=
  NormedAddCommGroup.induced _ _ (toPiLpStd E₂ F₂ j) toPiLpStd_injective

/-- The norm of `A` equals the norm of `toPiLpStd E₂ F₂ j A`. -/
theorem norm_def (A : FrobeniusMultilinear E₂ F₂ j) : ‖A‖ = ‖toPiLpStd E₂ F₂ j A‖ := rfl

/-- The normed space structure over any normed field `𝕜` acting on `F₂` (commuting with the real
scalars): `toPiLpStd` commutes with the scalars of `𝕜`. For `𝕜 = ℝ` this is the structure
induced by `toPiLpStd` (`NormedSpace.induced`). -/
instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F₂] [SMulCommClass ℝ 𝕜 F₂] :
    NormedSpace 𝕜 (FrobeniusMultilinear E₂ F₂ j) where
  norm_smul_le c A := by
    rw [norm_def, norm_def]
    exact norm_smul_le c (toPiLpStd E₂ F₂ j A)

variable (E₂ F₂ j) in
/-- `toPiLpStd` as a linear isometry. -/
def toPiLpStdₗᵢ : FrobeniusMultilinear E₂ F₂ j →ₗᵢ[ℝ]
    PiLp 2 (fun _ : Fin j → Fin (finrank ℝ E₂) ↦ F₂) where
  toLinearMap := toPiLpStd E₂ F₂ j
  norm_map' _ := rfl

/-- The norm is the `ℓ²` norm of the values on tuples of vectors of `stdOrthonormalBasis ℝ E₂`. -/
theorem norm_eq_sqrt_sum_std (A : FrobeniusMultilinear E₂ F₂ j) :
    ‖A‖ = √(∑ s : Fin j → Fin (finrank ℝ E₂),
      ‖A.ofFrobenius (fun i ↦ stdOrthonormalBasis ℝ E₂ (s i))‖ ^ 2) := by
  rw [norm_def, PiLp.norm_eq_of_L2]
  rfl

/-- The squared Frobenius norm is the sum of the squared norms of the values on tuples from the
standard orthonormal basis. -/
theorem norm_sq_eq_sum_std (A : FrobeniusMultilinear E₂ F₂ j) :
    ‖A‖ ^ 2 = ∑ s : Fin j → Fin (finrank ℝ E₂),
      ‖A.ofFrobenius (fun i ↦ stdOrthonormalBasis ℝ E₂ (s i))‖ ^ 2 := by
  rw [norm_eq_sqrt_sum_std, Real.sq_sqrt (by positivity)]

/-! ### Comparison with the operator norm -/

/-- **Operator norm bound**: `‖A v‖ ≤ ‖A‖ Π_i ‖v i‖`. -/
theorem norm_ofFrobenius_apply_le (A : FrobeniusMultilinear E₂ F₂ j) (v : Fin j → E₂) :
    ‖A.ofFrobenius v‖ ≤ ‖A‖ * ∏ i, ‖v i‖ := by
  set b := stdOrthonormalBasis ℝ E₂
  calc ‖A.ofFrobenius v‖
      = ‖∑ s : Fin j → _, (∏ i, ⟪b (s i), v i⟫) • A.ofFrobenius (fun i ↦ b (s i))‖ := by
        rw [← continuousMultilinearMap_apply_eq_sum]
    _ ≤ ∑ s : Fin j → _, |∏ i, ⟪b (s i), v i⟫| * ‖A.ofFrobenius (fun i ↦ b (s i))‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        simp_rw [norm_smul, Real.norm_eq_abs]
    _ ≤ √(∑ s : Fin j → _, |∏ i, ⟪b (s i), v i⟫| ^ 2) *
          √(∑ s : Fin j → _, ‖A.ofFrobenius (fun i ↦ b (s i))‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = (∏ i, ‖v i‖) * ‖A‖ := by
        rw [← norm_eq_sqrt_sum_std]
        congr 1
        simp_rw [sq_abs, ← Finset.prod_pow]
        rw [← Fintype.prod_sum (fun i k ↦ ⟪b k, v i⟫ ^ 2)]
        simp_rw [b.sum_sq_inner_right]
        rw [Finset.prod_pow, Real.sqrt_sq (prod_nonneg fun i _ ↦ norm_nonneg _)]
    _ = ‖A‖ * ∏ i, ‖v i‖ := mul_comm _ _

/-- The operator norm is bounded by the norm of `FrobeniusMultilinear`. -/
theorem norm_ofFrobenius_le (A : FrobeniusMultilinear E₂ F₂ j) : ‖A.ofFrobenius‖ ≤ ‖A‖ :=
  ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) (norm_ofFrobenius_apply_le A)

/-- The operator norm is bounded by the norm of `FrobeniusMultilinear`. -/
theorem norm_le_norm_toFrobenius (A : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E₂) F₂) :
    ‖A‖ ≤ ‖toFrobenius A‖ :=
  norm_ofFrobenius_le (toFrobenius A)

/-- The norm of `FrobeniusMultilinear` is bounded by `√(n ^ j)` times the operator norm,
`n = dim E₂`. -/
theorem norm_le_sqrt_finrank_pow_mul (A : FrobeniusMultilinear E₂ F₂ j) :
    ‖A‖ ≤ √((finrank ℝ E₂ : ℝ) ^ j) * ‖A.ofFrobenius‖ := by
  set b := stdOrthonormalBasis ℝ E₂
  rw [norm_eq_sqrt_sum_std, ← Real.sqrt_sq (norm_nonneg A.ofFrobenius),
    ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ s : Fin j → Fin (finrank ℝ E₂), ‖A.ofFrobenius (fun i ↦ b (s i))‖ ^ 2
      ≤ ∑ _s : Fin j → Fin (finrank ℝ E₂), ‖A.ofFrobenius‖ ^ 2 := by
        gcongr with s
        refine (A.ofFrobenius.le_opNorm _).trans_eq ?_
        simp [b.norm_eq_one]
    _ = (finrank ℝ E₂ : ℝ) ^ j * ‖A.ofFrobenius‖ ^ 2 := by simp

/-- The norm of `FrobeniusMultilinear` is bounded by `√(n ^ j)` times the operator norm,
`n = dim E₂`. -/
theorem norm_toFrobenius_le (A : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E₂) F₂) :
    ‖toFrobenius A‖ ≤ √((finrank ℝ E₂ : ℝ) ^ j) * ‖A‖ :=
  norm_le_sqrt_finrank_pow_mul (toFrobenius A)

/-! ### Topology and completeness -/

variable (E₂ F₂ j) in
/-- The identity map between the norm of `FrobeniusMultilinear` and the operator norm on
continuous multilinear maps is a continuous linear equivalence: the two norms are equivalent, even
when `F₂` is infinite-dimensional. -/
protected def continuousLinearEquiv :
    FrobeniusMultilinear E₂ F₂ j ≃L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E₂) F₂ :=
  (FrobeniusMultilinear.linearEquiv E₂ F₂ j).toContinuousLinearEquivOfBounds 1
    √((finrank ℝ E₂ : ℝ) ^ j) (fun A ↦ by simpa using norm_ofFrobenius_le A)
    norm_toFrobenius_le

/-- The underlying function of `FrobeniusMultilinear.continuousLinearEquiv E₂ F₂ j` equals
`ofFrobenius`. -/
@[simp]
theorem coe_continuousLinearEquiv :
    ⇑(FrobeniusMultilinear.continuousLinearEquiv E₂ F₂ j) = ofFrobenius := rfl

/-- The underlying function of `(FrobeniusMultilinear.continuousLinearEquiv E₂ F₂ j).symm` equals
`toFrobenius`. -/
@[simp]
theorem coe_continuousLinearEquiv_symm :
    ⇑(FrobeniusMultilinear.continuousLinearEquiv E₂ F₂ j).symm = toFrobenius := rfl

/-- `(ofFrobenius : FrobeniusMultilinear E₂ F₂ j → _)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofFrobenius : Continuous (ofFrobenius : FrobeniusMultilinear E₂ F₂ j → _) :=
  (FrobeniusMultilinear.continuousLinearEquiv E₂ F₂ j).continuous

/-- `(toFrobenius : _ → FrobeniusMultilinear E₂ F₂ j)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_toFrobenius :
    Continuous (toFrobenius : _ → FrobeniusMultilinear E₂ F₂ j) :=
  (FrobeniusMultilinear.continuousLinearEquiv E₂ F₂ j).symm.continuous

/-- `toFrobenius ∘ A` is a.e. strongly measurable iff `A` is. -/
theorem aestronglyMeasurable_toFrobenius_iff {α : Type*} {m : MeasurableSpace α}
    {ν : MeasureTheory.Measure α} {A : α → E₂ [×j]→L[ℝ] F₂} :
    MeasureTheory.AEStronglyMeasurable
      (fun x ↦ (toFrobenius (A x) : FrobeniusMultilinear E₂ F₂ j)) ν ↔
      MeasureTheory.AEStronglyMeasurable A ν :=
  (FrobeniusMultilinear.continuousLinearEquiv E₂ F₂
    j).symm.toHomeomorph.isEmbedding.aestronglyMeasurable_comp_iff

/-- `FrobeniusMultilinear E₂ F₂ j` is a Banach space when `F₂` is (and a Hilbert space when `F₂`
is one, `instInnerProductSpace`). -/
instance instCompleteSpace [CompleteSpace F₂] : CompleteSpace (FrobeniusMultilinear E₂ F₂ j) :=
  (completeSpace_congr
    (FrobeniusMultilinear.continuousLinearEquiv E₂ F₂ j).isUniformEmbedding).2 inferInstance

/-! ### Order zero -/

/-- For `j = 0`, the norm is the norm of the value. -/
theorem norm_toFrobenius_of_fin_zero (A : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ E₂) F₂) :
    ‖toFrobenius A‖ = ‖A 0‖ := by
  rw [norm_eq_sqrt_sum_std, Fintype.sum_unique, Real.sqrt_sq (norm_nonneg _),
    ofFrobenius_toFrobenius]
  congr 2
  exact Subsingleton.elim _ _

/-- For `j = 0`, the norm of the constant map with value `y` is `‖y‖`. -/
@[simp]
theorem norm_toFrobenius_continuousMultilinearCurryFin0_symm (y : F₂) :
    ‖toFrobenius ((continuousMultilinearCurryFin0 ℝ E₂ F₂).symm y)‖ = ‖y‖ :=
  norm_toFrobenius_of_fin_zero _

end Normed

/-! ### Values in an inner-product space: the Frobenius inner product -/

section InnerProductScalar

variable {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {j : ℕ}
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F₂] [SMulCommClass ℝ 𝕜 F₂]

/-- For values in an inner-product space over `𝕜 = ℝ` or `ℂ` (whose scalars commute with the
real ones), the norm of `FrobeniusMultilinear E₂ F₂ j` is the **Frobenius norm**, induced by the
Frobenius inner product `⟪A, B⟫ = Σ_s ⟪A (b ∘ s), B (b ∘ s)⟫_𝕜`, `b = stdOrthonormalBasis ℝ E₂`
(`inner_eq_sum_inner_ofFrobenius`): an inner-product space over `𝕜`, and a Hilbert space when
`F₂` is complete. For `𝕜 = ℝ` the inner product is `frobeniusInner` (`inner_def`). -/
instance instInnerProductSpace : InnerProductSpace 𝕜 (FrobeniusMultilinear E₂ F₂ j) where
  inner A B := ∑ s : Fin j → Fin (finrank ℝ E₂), inner 𝕜
    (A.ofFrobenius fun i ↦ stdOrthonormalBasis ℝ E₂ (s i))
    (B.ofFrobenius fun i ↦ stdOrthonormalBasis ℝ E₂ (s i))
  norm_sq_eq_re_inner A := by
    rw [norm_sq_eq_sum_std, map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ (inner_self_eq_norm_sq _).symm
  conj_inner_symm A B := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ inner_conj_symm _ _
  add_left A B C := by
    simp only [ofFrobenius_add, add_apply, inner_add_left, Finset.sum_add_distrib]
  smul_left A B c := by
    simp only [ofFrobenius_smul, smul_apply, inner_smul_left, Finset.mul_sum]

/-- The Frobenius inner product over `𝕜`, in the basis `b = stdOrthonormalBasis ℝ E₂`:
`⟪A, B⟫ = Σ_s ⟪A (b ∘ s), B (b ∘ s)⟫_𝕜`. -/
theorem inner_eq_sum_inner_ofFrobenius (A B : FrobeniusMultilinear E₂ F₂ j) :
    inner 𝕜 A B = ∑ s : Fin j → Fin (finrank ℝ E₂), inner 𝕜
      (A.ofFrobenius fun i ↦ stdOrthonormalBasis ℝ E₂ (s i))
      (B.ofFrobenius fun i ↦ stdOrthonormalBasis ℝ E₂ (s i)) := rfl

/-- For `j = 0`, the Frobenius inner product (over `𝕜`) is the inner product of the values. -/
theorem inner_toFrobenius_of_fin_zero
    (A B : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ E₂) F₂) :
    inner 𝕜 (toFrobenius A) (toFrobenius B) = inner 𝕜 (A 0) (B 0) := by
  rw [inner_eq_sum_inner_ofFrobenius, Fintype.sum_unique]
  congr <;> exact Subsingleton.elim _ _

open scoped InnerProductSpace in
variable [IsScalarTower ℝ 𝕜 F₂] {ι : Type*} [Fintype ι] in
/-- **Basis independence** of the Frobenius inner product over `𝕜 = ℝ` or `ℂ`: it may be computed
on tuples of vectors of any orthonormal basis `b` of `E₂`,
`⟪A, B⟫ = Σ_s ⟪A (b ∘ s), B (b ∘ s)⟫_𝕜`. -/
theorem inner_eq_sum_inner_orthonormalBasis (b : OrthonormalBasis ι ℝ E₂)
    (A B : FrobeniusMultilinear E₂ F₂ j) :
    inner 𝕜 A B = ∑ s : Fin j → ι, inner 𝕜 (A.ofFrobenius fun i ↦ b (s i))
      (B.ofFrobenius fun i ↦ b (s i)) := by
  classical
  rw [inner_eq_sum_inner_ofFrobenius]
  set b' := stdOrthonormalBasis ℝ E₂
  have hpars : ∀ s s' : Fin j → ι, ∑ t : Fin j → Fin (Module.finrank ℝ E₂),
      (∏ i, ⟪b (s i), b' (t i)⟫_ℝ) * ∏ i, ⟪b (s' i), b' (t i)⟫_ℝ =
        if s = s' then 1 else 0 := by
    intro s s'
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i k ↦ ⟪b (s i), b' k⟫_ℝ * ⟪b (s' i), b' k⟫_ℝ)]
    have e : ∀ i, ∑ k, ⟪b (s i), b' k⟫_ℝ * ⟪b (s' i), b' k⟫_ℝ = ⟪b (s i), b (s' i)⟫_ℝ :=
      fun i ↦ by
        rw [← b'.sum_inner_mul_inner]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm (b' k) (b (s' i))]
    simp_rw [e]
    split_ifs with h
    · subst h
      exact Finset.prod_eq_one fun i _ ↦ by
        rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (b.orthonormal.2 hi)
  have hsm : ∀ (r : ℝ) (x : F₂), r • x = (r : 𝕜) • x := fun r x ↦
    RCLike.real_smul_eq_coe_smul r x
  have hA : ∀ (C : FrobeniusMultilinear E₂ F₂ j) (t : Fin j → Fin (Module.finrank ℝ E₂)),
      C.ofFrobenius (fun i ↦ b' (t i)) = ∑ s : Fin j → ι,
        (∏ i, ⟪b (s i), b' (t i)⟫_ℝ) • C.ofFrobenius (fun i ↦ b (s i)) := fun C t ↦
    continuousMultilinearMap_apply_eq_sum b C.ofFrobenius _
  simp_rw [hA, hsm, sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_sum, hpars]
  simp

end InnerProductScalar

section InnerProduct

variable {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] {j : ℕ}
  {ι : Type*} [Fintype ι]

/-- `⟪A, B⟫` equals `frobeniusInner j A.ofFrobenius B.ofFrobenius`. -/
theorem inner_def (A B : FrobeniusMultilinear E₂ F₂ j) :
    ⟪A, B⟫ = frobeniusInner j A.ofFrobenius B.ofFrobenius := rfl

/-- `⟪toFrobenius A, toFrobenius B⟫` equals `frobeniusInner j A B`. -/
@[simp]
theorem inner_toFrobenius (A B : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E₂) F₂) :
    ⟪toFrobenius A, toFrobenius B⟫ = frobeniusInner j A B := rfl

/-- The Frobenius inner product may be computed in any orthonormal basis. -/
theorem inner_eq_frobeniusInnerWith (b : OrthonormalBasis ι ℝ E₂)
    (A B : FrobeniusMultilinear E₂ F₂ j) :
    ⟪A, B⟫ = frobeniusInnerWith b j A.ofFrobenius B.ofFrobenius :=
  frobeniusInnerWith_eq _ _ _ _ _

/-- **Basis independence** for values in an inner-product space: the squared norm is the sum of
the squared norms of the values on tuples of vectors of *any* orthonormal basis. -/
theorem norm_sq_eq_sum (b : OrthonormalBasis ι ℝ E₂) (A : FrobeniusMultilinear E₂ F₂ j) :
    ‖A‖ ^ 2 = ∑ s : Fin j → ι, ‖A.ofFrobenius (fun i ↦ b (s i))‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_frobeniusInnerWith b, frobeniusInnerWith_self]

/-- The Frobenius norm is the square root of the sum of the squared norms of the values on tuples
from the orthonormal basis `b`. -/
theorem norm_eq_sqrt_sum (b : OrthonormalBasis ι ℝ E₂) (A : FrobeniusMultilinear E₂ F₂ j) :
    ‖A‖ = √(∑ s : Fin j → ι, ‖A.ofFrobenius (fun i ↦ b (s i))‖ ^ 2) := by
  rw [← norm_sq_eq_sum b, Real.sqrt_sq (norm_nonneg _)]

/-- The values of a multilinear map on all tuples of vectors of any orthonormal basis `b`, as a
linear isometry into `ℓ²` (for values in an inner-product space). -/
def toPiLp (b : OrthonormalBasis ι ℝ E₂) :
    FrobeniusMultilinear E₂ F₂ j →ₗᵢ[ℝ] PiLp 2 (fun _ : Fin j → ι ↦ F₂) where
  toFun A := WithLp.toLp 2 fun s ↦ A.ofFrobenius fun i ↦ b (s i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' A := by
    rw [PiLp.norm_eq_of_L2, norm_eq_sqrt_sum b]
    rfl

/-- `toPiLp b A s` equals `A.ofFrobenius fun i ↦ b (s i)`. -/
@[simp]
theorem toPiLp_apply (b : OrthonormalBasis ι ℝ E₂) (A : FrobeniusMultilinear E₂ F₂ j)
    (s : Fin j → ι) : toPiLp b A s = A.ofFrobenius fun i ↦ b (s i) := rfl

/-! ### Low orders -/

/-- For `j = 1`, the squared Frobenius norm is the squared Hilbert–Schmidt norm
`Σ_k ‖A (b k)‖²`, in any orthonormal basis `b`. (It differs from the squared operator norm in
general.) -/
theorem norm_toFrobenius_sq_of_fin_one (b : OrthonormalBasis ι ℝ E₂)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ E₂) F₂) :
    ‖toFrobenius A‖ ^ 2 = ∑ k, ‖A (fun _ ↦ b k)‖ ^ 2 := by
  rw [norm_sq_eq_sum b, ← (Equiv.funUnique (Fin 1) ι).sum_comp]
  refine Fintype.sum_congr _ _ fun s ↦ ?_
  congr 3
  funext i
  rw [Subsingleton.elim i default]
  rfl

/-- For `j = 1` and scalar values, the Frobenius norm of the multilinear map associated with a
linear form `ℓ` is the operator norm of `ℓ` (which is also the norm of its Riesz representative,
the gradient vector). -/
theorem norm_toFrobenius_continuousMultilinearCurryFin1_symm (ℓ : E₂ →L[ℝ] ℝ) :
    ‖toFrobenius ((continuousMultilinearCurryFin1 ℝ E₂ ℝ).symm ℓ)‖ = ‖ℓ‖ := by
  classical
  set b := stdOrthonormalBasis ℝ E₂
  set N := ‖toFrobenius ((continuousMultilinearCurryFin1 ℝ E₂ ℝ).symm ℓ)‖
  refine le_antisymm ?_ ?_
  · -- test `ℓ` against `g = Σ_k ℓ (b k) • b k`, whose norm is `N`
    set g : E₂ := ∑ k, ℓ (b k) • b k
    have hk : ∀ k, ⟪b k, g⟫ = ℓ (b k) := fun k ↦ by
      simp_rw [g, inner_sum, real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, ite_eq_left (mem_univ _)]
    have hN : N ^ 2 = ℓ g := by
      simp [N, g, norm_toFrobenius_sq_of_fin_one b, map_sum, sq]
    have hg : ‖g‖ = N := by
      refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      simp [← b.sum_sq_inner_right, norm_toFrobenius_sq_of_fin_one b, hk]
    have h : N ^ 2 ≤ ‖ℓ‖ * N := hN ▸ hg ▸ (le_abs_self _).trans (ℓ.le_opNorm g)
    nlinarith [norm_nonneg ℓ, (norm_nonneg _ : 0 ≤ N)]
  · simpa using norm_le_norm_toFrobenius ((continuousMultilinearCurryFin1 ℝ E₂ ℝ).symm ℓ)

/-- For `j = 1` and scalar values, the Frobenius norm equals the operator norm. This fails for
vector values in general: the Frobenius norm is then the Hilbert–Schmidt norm
(`norm_toFrobenius_sq_of_fin_one`), which exceeds the operator norm unless the rank is at most
one. -/
theorem norm_toFrobenius_of_fin_one (A : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ E₂) ℝ) :
    ‖toFrobenius A‖ = ‖A‖ := by
  obtain ⟨ℓ, rfl⟩ := (continuousMultilinearCurryFin1 ℝ E₂ ℝ).symm.surjective A
  rw [norm_toFrobenius_continuousMultilinearCurryFin1_symm, LinearIsometryEquiv.norm_map]

end InnerProduct

end FrobeniusMultilinear

section Enorm

variable {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- The squared pointwise Frobenius norm, in the basis `stdOrthonormalBasis ℝ E₂`. -/
theorem enorm_toFrobenius_sq {j : ℕ} (A : E₂ [×j]→L[ℝ] F₂) :
    ‖FrobeniusMultilinear.toFrobenius A‖ₑ ^ 2 =
      ∑ s : Fin j → Fin (finrank ℝ E₂), ‖A fun i ↦ stdOrthonormalBasis ℝ E₂ (s i)‖ₑ ^ 2 := by
  have h : ∀ s : Fin j → Fin (finrank ℝ E₂), ‖A fun i ↦ stdOrthonormalBasis ℝ E₂ (s i)‖ₑ ^ 2 =
      ENNReal.ofReal (‖A fun i ↦ stdOrthonormalBasis ℝ E₂ (s i)‖ ^ 2) := fun s ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    FrobeniusMultilinear.norm_sq_eq_sum_std, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [h]

end Enorm

section FiniteDimensional

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Continuous multilinear maps between finite-dimensional spaces form a finite-dimensional space:
`A ↦ (A (b v₁, …, b vⱼ))_v` (values on tuples of vectors of a basis `b` of `E`) is injective. -/
instance finiteDimensional_continuousMultilinearMap (j : ℕ) :
    FiniteDimensional ℝ (E [×j]→L[ℝ] F) := by
  set b := Module.finBasis ℝ E
  let L : (E [×j]→L[ℝ] F) →ₗ[ℝ] ((Fin j → Fin (Module.finrank ℝ E)) → F) :=
    { toFun := fun A v ↦ A fun i ↦ b (v i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact FiniteDimensional.of_injective L fun A B h ↦
    ContinuousMultilinearMap.toMultilinearMap_injective
      (Module.Basis.ext_multilinear (fun _ ↦ b) fun v ↦ congrFun h v)

end FiniteDimensional

end PDEResLib
