import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Zero

/-!
# `H^{-k}(Ω; F)` as the space of derivatives of `L²` functions

Let `E` be a finite-dimensional real inner-product space with a measure `μ`, `Ω ⊆ E` open, and `F` a
real Hilbert space. The negative Sobolev space `H^{-k}(Ω; F)` (`PDEResLib.HkNeg`, in
`Sobolev/Basic/Zero.lean`) is the dual of `H^k₀(Ω; F)`. This file shows that its elements are
exactly the distributions `Σ_{j ≤ k} (-1)^j (D^j)^* f_j` with `f_j ∈ L²(Ω)`: every family
`g = (f_j)_{j ≤ k}` defines the bounded functional `v ↦ Σ_j ∫_Ω ⟪f_j, D^j v⟫`, and every
`ℓ ∈ H^{-k}` arises this way. In particular, for `k = 1`,

`H^{-1}(Ω; F) = {f₀ - Σᵢ ∂ᵢ fᵢ : f₀, f₁, …, f_n ∈ L²(Ω; F)}`,

where `⟨f₀ - Σᵢ ∂ᵢ fᵢ, v⟩ = ∫_Ω ⟪f₀, v⟫ + Σᵢ ∫_Ω ⟪fᵢ, ∂ᵢ v⟫`, the partial derivatives `∂ᵢ` being
taken along any orthonormal basis of `E`. Moreover the norm of `ℓ ∈ H^{-k}` is the least `L²` norm
of a representing family, and it is attained (by the derivatives of the Riesz representative of
`ℓ`).

## Main definitions

* `PDEResLib.HkNeg.ofPiLp μ Ω k F : PiLp 2 (fun j ↦ L²(Ω; FrobeniusMultilinear E F j)) →L[ℝ]
  H^{-k}(Ω; F)`: the family `(f_j)_{j ≤ k}` acts by `v ↦ Σ_j ⟪f_j, D^j v⟫_{L²}`.
* `PDEResLib.HkNeg.ofDerivLp μ Ω k F j hj`: a single term, `f ↦ (v ↦ ⟪f, D^j v⟫_{L²})`
  (the distribution `(-1)^j (D^j)^* f`; for `j = 1` it is `-div f`).
* `PDEResLib.H1Neg.lineDeriv μ Ω F w : L²(Ω; F) →L[ℝ] H^{-1}(Ω; F)`: the distributional derivative
  `∂_w f` of `f ∈ L²` along `w ∈ E`, `⟨∂_w f, v⟩ = -∫_Ω ⟪f, ∂_w v⟫`.

## Main results

* `HkNeg.ofPiLp_apply_eq_sum_integral`: the integral form of `ofPiLp`;
  `HkNeg.norm_ofPiLp_le`: `‖ofPiLp‖ ≤ 1`.
* `HkNeg.ofPiLp_toPiLp_riesz_symm`, `HkNeg.exists_ofPiLp_eq`, `HkNeg.ofPiLp_surjective`: **every
  `ℓ ∈ H^{-k}` is `Σ_j (-1)^j (D^j)^* f_j`**, with `f_j = D^j w` for the Riesz representative
  `w ∈ H^k₀` of `ℓ` and `‖(f_j)_j‖ = ‖ℓ‖`; `HkNeg.isLeast_norm_ofPiLp`: `‖ℓ‖_{H^{-k}}` is the least
  norm of a representing family.
* `HkNeg.ofLp_apply_eq_integral`, `HkNeg.ofDerivLp_apply_eq_integral`,
  `H1Neg.lineDeriv_apply`: integral forms of the pairings.
* `H1Neg.exists_eq_ofLp_add_ofDerivLp` (basis-free): **every `ℓ ∈ H^{-1}` is `f₀ - div f₁`** with
  `f₀ ∈ L²(Ω; F)`, `f₁ ∈ L²(Ω; FrobeniusMultilinear E F 1)` and `‖f₀‖² + ‖f₁‖² = ‖ℓ‖²`.
* `H1Neg.exists_eq_ofLp_sub_sum_lineDeriv`: **every `ℓ ∈ H^{-1}` is `f₀ - Σᵢ ∂_{bᵢ} fᵢ`** for any
  orthonormal basis `b` of `E`, with `‖f₀‖² + Σᵢ ‖fᵢ‖² = ‖ℓ‖²`;
  `H1Neg.exists_eq_ofLp_sub_sum_lineDeriv_single`: the coordinate form on
  `EuclideanSpace ℝ (Fin n)`. Conversely `H1Neg.ofLp_sub_sum_lineDeriv_apply` (the pairing
  `∫ ⟪f₀, v⟫ + Σᵢ ∫ ⟪fᵢ, ∂_{wᵢ} v⟫`) and `H1Neg.norm_ofLp_sub_sum_lineDeriv_le`
  (`‖f₀ - Σᵢ ∂_{wᵢ} fᵢ‖ ≤ ‖f₀‖ + Σᵢ ‖wᵢ‖ ‖fᵢ‖`).

Auxiliary: `FrobeniusMultilinear.applyCLM` (evaluation of multilinear maps, measured in the
Frobenius norm), `FrobeniusMultilinear.inner_eq_sum_applyCLM` and
`FrobeniusMultilinear.inner_lp_eq_sum_applyCLM` (the Frobenius inner product of `1`-multilinear
maps in an orthonormal basis, pointwise and in `L²`), `WkpSpace.inner_derivLp_zero`
(`⟪D⁰u, D⁰v⟫_{L²} = ⟪u, v⟫_{L²}`) and
`HkZero.toPiLpCLM` (the isometry `v ↦ (D^j v)_{j ≤ k}` on `H^k₀`).

## Implementation notes

* The representing family lives in `PiLp 2 (fun j ↦ L²(Ω; FrobeniusMultilinear E F j))`, the
  target of the isometry `WkpSpace.toPiLp` defining the norm of `H^k`. Hence
  `ofPiLp g = ⟪g, toPiLp ·⟫`, the transpose of `toPiLp`, has norm at most `1`, and
  `ofPiLp (toPiLp w) = ⟪w, ·⟫` is the Riesz map: surjectivity and the norm identity are the Riesz
  representation theorem. No regularity of `∂Ω` and no boundedness of `Ω` is needed.
* The orthonormal-basis form evaluates `f₁(x) ∈ FrobeniusMultilinear E F 1` at the basis vectors:
  the Frobenius inner product of `1`-multilinear maps is `Σᵢ ⟪A bᵢ, B bᵢ⟫` in every orthonormal
  basis `b`.
-/

open MeasureTheory TopologicalSpace Filter
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

/-! ### Evaluation of multilinear maps in the Frobenius norm -/

namespace FrobeniusMultilinear

section Apply

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ}

/-- Evaluation `A ↦ A m` of a multilinear map at `m : Fin j → E`, as a continuous linear map on
`FrobeniusMultilinear E F j`. -/
def applyCLM (m : Fin j → E) : FrobeniusMultilinear E F j →L[ℝ] F :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ E) F m).comp
    (FrobeniusMultilinear.continuousLinearEquiv E F j : FrobeniusMultilinear E F j →L[ℝ] _)

/-- `applyCLM m` evaluates at `m`. -/
@[simp]
theorem applyCLM_apply (m : Fin j → E) (A : FrobeniusMultilinear E F j) :
    applyCLM m A = A.ofFrobenius m :=
  rfl

/-- `‖A m‖ ≤ ‖A‖ Π_i ‖m i‖` for the Frobenius norm `‖A‖`. -/
theorem norm_applyCLM_le (m : Fin j → E) :
    ‖(applyCLM m : FrobeniusMultilinear E F j →L[ℝ] F)‖ ≤ ∏ i, ‖m i‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A ↦
    (A.ofFrobenius.le_opNorm m).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_ofFrobenius_le A) (by positivity))

end Apply

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι : Type*} [Fintype ι]

/-- The Frobenius inner product of `1`-multilinear maps in an orthonormal basis `b`:
`⟪A, B⟫ = Σᵢ ⟪A (bᵢ), B (bᵢ)⟫`. -/
theorem inner_eq_sum_applyCLM (b : OrthonormalBasis ι ℝ E) (A B : FrobeniusMultilinear E F 1) :
    ⟪A, B⟫ = ∑ i, ⟪applyCLM (fun _ ↦ b i) A, applyCLM (fun _ ↦ b i) B⟫ := by
  rw [inner_eq_frobeniusInnerWith b, frobeniusInnerWith,
    ← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  rfl

/-- The `L²` inner product of `L²` functions with values in `FrobeniusMultilinear E F 1`, in an
orthonormal basis `b`: `⟪f, g⟫ = Σᵢ ⟪f (bᵢ), g (bᵢ)⟫_{L²}`. -/
theorem inner_lp_eq_sum_applyCLM {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (b : OrthonormalBasis ι ℝ E) (f g : Lp (FrobeniusMultilinear E F 1) 2 ν) :
    ⟪f, g⟫ = ∑ i, ⟪(applyCLM (fun _ ↦ b i)).compLp f, (applyCLM (fun _ ↦ b i)).compLp g⟫ := by
  simp_rw [L2.inner_def]
  let U (i : ι) : Lp F 2 ν := (applyCLM (fun _ : Fin 1 ↦ b i)).compLp f
  let V (i : ι) : Lp F 2 ν := (applyCLM (fun _ : Fin 1 ↦ b i)).compLp g
  change (∫ x, ⟪f x, g x⟫ ∂ν) = ∑ i, ∫ x, ⟪U i x, V i x⟫ ∂ν
  rw [← integral_finsetSum Finset.univ (f := fun i x ↦ ⟪U i x, V i x⟫)
    fun i _ ↦ L2.integrable_inner (U i) (V i)]
  refine integral_congr_ae ?_
  dsimp only [U, V]
  have hf := fun i ↦ (applyCLM (F := F) (fun _ : Fin 1 ↦ b i)).coeFn_compLp (p := 2) f
  have hg := fun i ↦ (applyCLM (F := F) (fun _ : Fin 1 ↦ b i)).coeFn_compLp (p := 2) g
  filter_upwards [ae_all_iff.2 hf, ae_all_iff.2 hg] with x hfx hgx
  rw [inner_eq_sum_applyCLM b]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hfx i, hgx i]

end Inner

end FrobeniusMultilinear

/-! ### Auxiliary facts on `W^{k,p}` -/

namespace WkpSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ}

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The order-`0` term of the inner product of `H^k`: `⟪D⁰u, D⁰v⟫_{L²} = ⟪u, v⟫_{L²}`. -/
theorem inner_derivLp_zero (u v : WkpSpace μ Ω 2 k F) :
    ⟪u.derivLp 0 (Nat.zero_le k), v.derivLp 0 (Nat.zero_le k)⟫ = ⟪u.toLp, v.toLp⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_derivLp 0 (Nat.zero_le k) u, coeFn_derivLp 0 (Nat.zero_le k) v]
    with x hu hv
  rw [hu, hv, FrobeniusMultilinear.inner_toFrobenius_of_fin_zero, weakIteratedFDeriv_zero_apply,
    weakIteratedFDeriv_zero_apply]
  simp

end WkpSpace

/-! ### `H^{-k}` as the space of families of `L²` functions -/

namespace HkZero

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

variable (μ Ω k F) in
/-- The isometry `v ↦ (D^j v)_{j ≤ k}` of `H^k₀(Ω; F)` into
`PiLp 2 (fun j ↦ L²(Ω; FrobeniusMultilinear E F j))` (`WkpSpace.toPiLp` on `H^k₀`), as a
continuous linear map. -/
def toPiLpCLM : HkZero μ Ω k F →L[ℝ]
    PiLp 2 (fun j : Fin (k + 1) ↦ Lp (FrobeniusMultilinear E F j) 2 (μ.restrict Ω)) :=
  (WkpSpace.toPiLpₗᵢ μ Ω 2 k F).toContinuousLinearMap.comp (WkpZero μ Ω 2 k F).subtypeL

/-- `HkZero.toPiLpCLM` is `WkpSpace.toPiLp`. -/
theorem toPiLpCLM_apply (v : HkZero μ Ω k F) :
    toPiLpCLM μ Ω k F v = WkpSpace.toPiLp μ Ω 2 k F v :=
  rfl

/-- `HkZero.toPiLpCLM` is an isometry. -/
theorem norm_toPiLpCLM_apply (v : HkZero μ Ω k F) : ‖toPiLpCLM μ Ω k F v‖ = ‖v‖ :=
  (WkpSpace.toPiLpₗᵢ μ Ω 2 k F).norm_map (v : WkpSpace μ Ω 2 k F)

end HkZero

namespace HkNeg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

variable (μ Ω k F) in
/-- `ofPiLp` as a linear map. -/
private def ofPiLpₗ :
    PiLp 2 (fun j : Fin (k + 1) ↦ Lp (FrobeniusMultilinear E F j) 2 (μ.restrict Ω)) →ₗ[ℝ]
      HkNeg μ Ω k F where
  toFun g := (innerSL ℝ g).comp (HkZero.toPiLpCLM μ Ω k F)
  map_add' g g' := by ext v; simp
  map_smul' c g := by ext v; simp

/-- The norm of `ofPiLpₗ μ Ω k F g` is bounded above by the norm of `g`. -/
private theorem norm_ofPiLpₗ_le
    (g : PiLp 2 (fun j : Fin (k + 1) ↦ Lp (FrobeniusMultilinear E F j) 2 (μ.restrict Ω))) :
    ‖ofPiLpₗ μ Ω k F g‖ ≤ ‖g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun v ↦
    (norm_inner_le_norm g _).trans_eq (congrArg (‖g‖ * ·) (HkZero.norm_toPiLpCLM_apply v))

variable (μ Ω k F) in
/-- A family `g = (f_j)_{j ≤ k}`, `f_j ∈ L²(Ω; FrobeniusMultilinear E F j)`, as an element of
`H^{-k}(Ω; F)`: the functional `v ↦ ⟪g, (D^j v)_j⟫ = Σ_j ⟪f_j, D^j v⟫_{L²}`, i.e. the distribution
`Σ_j (-1)^j (D^j)^* f_j`. It is the transpose of the isometry `HkZero.toPiLpCLM`. -/
def ofPiLp :
    PiLp 2 (fun j : Fin (k + 1) ↦ Lp (FrobeniusMultilinear E F j) 2 (μ.restrict Ω)) →L[ℝ]
      HkNeg μ Ω k F :=
  (ofPiLpₗ μ Ω k F).mkContinuous 1 fun g ↦ (norm_ofPiLpₗ_le g).trans_eq (one_mul _).symm

/-- `ofPiLp g` pairs `v ∈ H^k₀` with `g` through the isometry `toPiLp`. -/
theorem ofPiLp_apply
    (g : PiLp 2 (fun j : Fin (k + 1) ↦ Lp (FrobeniusMultilinear E F j) 2 (μ.restrict Ω)))
    (v : HkZero μ Ω k F) :
    ofPiLp μ Ω k F g v = ⟪g, WkpSpace.toPiLp μ Ω 2 k F v⟫ :=
  rfl

/-- `ofPiLp g v = Σ_j ⟪f_j, D^j v⟫_{L²}`. -/
theorem ofPiLp_apply_eq_sum
    (g : PiLp 2 (fun j : Fin (k + 1) ↦ Lp (FrobeniusMultilinear E F j) 2 (μ.restrict Ω)))
    (v : HkZero μ Ω k F) :
    ofPiLp μ Ω k F g v = ∑ j : Fin (k + 1),
      ⟪g j, (v : WkpSpace μ Ω 2 k F).derivLp j (Nat.lt_succ_iff.1 j.isLt)⟫ := by
  rw [ofPiLp_apply, PiLp.inner_apply]
  rfl

/-- Integral form of `ofPiLp`: `ofPiLp g v = Σ_j ∫_Ω ⟪f_j(x), D^j v(x)⟫ dμ`, with the Frobenius
inner product of `j`-multilinear maps. -/
theorem ofPiLp_apply_eq_sum_integral
    (g : PiLp 2 (fun j : Fin (k + 1) ↦ Lp (FrobeniusMultilinear E F j) 2 (μ.restrict Ω)))
    (v : HkZero μ Ω k F) :
    ofPiLp μ Ω k F g v = ∑ j : Fin (k + 1), ∫ x in Ω, frobeniusInner j (g j x).ofFrobenius
      (weakIteratedFDeriv μ Ω j (v : WkpSpace μ Ω 2 k F) x) ∂μ := by
  rw [ofPiLp_apply_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [WkpSpace.coeFn_derivLp j (Nat.lt_succ_iff.1 j.isLt) (v : WkpSpace μ Ω 2 k F)]
    with x hx
  rw [hx]
  rfl

/-- `ofPiLp` has norm at most `1`. -/
theorem norm_ofPiLp_le : ‖ofPiLp μ Ω k F‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `‖ofPiLp g‖_{H^{-k}} ≤ ‖g‖`. -/
theorem norm_ofPiLp_apply_le
    (g : PiLp 2 (fun j : Fin (k + 1) ↦ Lp (FrobeniusMultilinear E F j) 2 (μ.restrict Ω))) :
    ‖ofPiLp μ Ω k F g‖ ≤ ‖g‖ :=
  ((ofPiLp μ Ω k F).le_of_opNorm_le norm_ofPiLp_le g).trans_eq (one_mul _)

/-- The family of weak differentials of `w ∈ H^k₀` represents `⟪w, ·⟫`:
`ofPiLp ((D^j w)_j) v = ⟪w, v⟫_{H^k}`. -/
theorem ofPiLp_toPiLp (w v : HkZero μ Ω k F) :
    ofPiLp μ Ω k F (WkpSpace.toPiLp μ Ω 2 k F w) v = ⟪w, v⟫ := by
  rw [ofPiLp_apply, ← WkpSpace.inner_eq_inner_toPiLp]
  rfl

variable [μ.IsAddHaarMeasure]

/-- **`H^{-k}` is spanned by derivatives of `L²` functions**: every `ℓ ∈ H^{-k}(Ω; F)` is
`ofPiLp ((D^j w)_j)` for its Riesz representative `w = R⁻¹ ℓ ∈ H^k₀(Ω; F)`. -/
theorem ofPiLp_toPiLp_riesz_symm (ℓ : HkNeg μ Ω k F) :
    ofPiLp μ Ω k F (WkpSpace.toPiLp μ Ω 2 k F ((HkZero.riesz μ Ω k F).symm ℓ)) = ℓ := by
  ext v
  rw [ofPiLp_toPiLp, HkZero.inner_riesz_symm_apply]

/-- **Characterization of `H^{-k}(Ω; F)`**: every `ℓ ∈ H^{-k}` is `Σ_j (-1)^j (D^j)^* f_j` for a
family `g = (f_j)_{j ≤ k}` of `L²` functions with `‖g‖ = ‖ℓ‖`. -/
theorem exists_ofPiLp_eq (ℓ : HkNeg μ Ω k F) :
    ∃ g : PiLp 2 (fun j : Fin (k + 1) ↦ Lp (FrobeniusMultilinear E F j) 2 (μ.restrict Ω)),
      ofPiLp μ Ω k F g = ℓ ∧ ‖g‖ = ‖ℓ‖ := by
  refine ⟨_, ofPiLp_toPiLp_riesz_symm ℓ, ?_⟩
  rw [← WkpSpace.norm_def, ← HkZero.norm_def, LinearIsometryEquiv.norm_map]

/-- `ofPiLp` is surjective onto `H^{-k}(Ω; F)`. -/
theorem ofPiLp_surjective : Function.Surjective (ofPiLp μ Ω k F) :=
  fun ℓ ↦ (exists_ofPiLp_eq ℓ).imp fun _ h ↦ h.1

/-- **The norm of `H^{-k}` is the least norm of a representing family**: `‖ℓ‖_{H^{-k}}` is the
minimum of `‖g‖` over the families `g` with `ofPiLp g = ℓ`. -/
theorem isLeast_norm_ofPiLp (ℓ : HkNeg μ Ω k F) :
    IsLeast {r | ∃ g : PiLp 2 (fun j : Fin (k + 1) ↦
      Lp (FrobeniusMultilinear E F j) 2 (μ.restrict Ω)), ofPiLp μ Ω k F g = ℓ ∧ ‖g‖ = r} ‖ℓ‖ := by
  refine ⟨exists_ofPiLp_eq ℓ, ?_⟩
  rintro _ ⟨g, rfl, rfl⟩
  exact norm_ofPiLp_apply_le g

end HkNeg

/-! ### Single terms: `L² → H^{-k}` and `L² → H^{-1}` -/

namespace HkNeg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Integral form of the inclusion `L² → H^{-k}`: `⟨f, v⟩ = ∫_Ω ⟪f(x), v(x)⟫ dμ`. -/
theorem ofLp_apply_eq_integral (f : Lp F 2 (μ.restrict Ω)) (v : HkZero μ Ω k F) :
    ofLp μ Ω k F f v = ∫ x in Ω, ⟪f x, (v : WkpSpace μ Ω 2 k F) x⟫ ∂μ := by
  rw [ofLp_apply, L2.inner_def]

variable (μ Ω k F) in
/-- `ofDerivLp` as a linear map. -/
private def ofDerivLpₗ (j : ℕ) (hj : j ≤ k) :
    Lp (FrobeniusMultilinear E F j) 2 (μ.restrict Ω) →ₗ[ℝ] HkNeg μ Ω k F where
  toFun f := (innerSL ℝ f).comp
    ((WkpSpace.derivLpCLM ℝ μ Ω 2 k F j hj).comp (WkpZero μ Ω 2 k F).subtypeL)
  map_add' f f' := by ext v; simp
  map_smul' c f := by ext v; simp

/-- If `j ≤ k`, then the norm of `ofDerivLpₗ μ Ω k F j hj f` is bounded above by the norm of `f`.
-/
private theorem norm_ofDerivLpₗ_le (j : ℕ) (hj : j ≤ k)
    (f : Lp (FrobeniusMultilinear E F j) 2 (μ.restrict Ω)) :
    ‖ofDerivLpₗ μ Ω k F j hj f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun v ↦
    (norm_inner_le_norm f _).trans (mul_le_mul_of_nonneg_left
      (WkpSpace.norm_derivLp_le j hj (v : WkpSpace μ Ω 2 k F)) (norm_nonneg f))

variable (μ Ω k F) in
/-- The functional `v ↦ ⟪f, D^j v⟫_{L²}` on `H^k₀(Ω; F)` (`j ≤ k`), for
`f ∈ L²(Ω; FrobeniusMultilinear E F j)`: the distribution `(-1)^j (D^j)^* f`, e.g. `-div f` for
`j = 1`. -/
def ofDerivLp (j : ℕ) (hj : j ≤ k) :
    Lp (FrobeniusMultilinear E F j) 2 (μ.restrict Ω) →L[ℝ] HkNeg μ Ω k F :=
  (ofDerivLpₗ μ Ω k F j hj).mkContinuous 1 fun f ↦
    (norm_ofDerivLpₗ_le j hj f).trans_eq (one_mul _).symm

/-- `ofDerivLp f v = ⟪f, D^j v⟫_{L²}`. -/
theorem ofDerivLp_apply (j : ℕ) (hj : j ≤ k) (f : Lp (FrobeniusMultilinear E F j) 2 (μ.restrict Ω))
    (v : HkZero μ Ω k F) :
    ofDerivLp μ Ω k F j hj f v = ⟪f, (v : WkpSpace μ Ω 2 k F).derivLp j hj⟫ :=
  rfl

/-- Integral form: `ofDerivLp f v = ∫_Ω ⟪f(x), D^j v(x)⟫ dμ` (Frobenius inner product). -/
theorem ofDerivLp_apply_eq_integral (j : ℕ) (hj : j ≤ k)
    (f : Lp (FrobeniusMultilinear E F j) 2 (μ.restrict Ω)) (v : HkZero μ Ω k F) :
    ofDerivLp μ Ω k F j hj f v = ∫ x in Ω, frobeniusInner j (f x).ofFrobenius
      (weakIteratedFDeriv μ Ω j (v : WkpSpace μ Ω 2 k F) x) ∂μ := by
  rw [ofDerivLp_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [WkpSpace.coeFn_derivLp j hj (v : WkpSpace μ Ω 2 k F)] with x hx
  rw [hx]
  rfl

/-- `ofDerivLp` has norm at most `1`. -/
theorem norm_ofDerivLp_le (j : ℕ) (hj : j ≤ k) : ‖ofDerivLp μ Ω k F j hj‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end HkNeg

namespace H1Neg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

open FrobeniusMultilinear

/-- **Characterization of `H^{-1}(Ω; F)`, basis-free**: every `ℓ ∈ H^{-1}` is `f₀ - div f₁`, i.e.
`ℓ v = ⟪f₀, v⟫_{L²} + ⟪f₁, Dv⟫_{L²}`, with `f₀ ∈ L²(Ω; F)`,
`f₁ ∈ L²(Ω; FrobeniusMultilinear E F 1)` and `‖f₀‖² + ‖f₁‖² = ‖ℓ‖²`. -/
theorem exists_eq_ofLp_add_ofDerivLp [μ.IsAddHaarMeasure] (ℓ : H1Neg μ Ω F) :
    ∃ (f₀ : Lp F 2 (μ.restrict Ω)) (f₁ : Lp (FrobeniusMultilinear E F 1) 2 (μ.restrict Ω)),
      ℓ = HkNeg.ofLp μ Ω 1 F f₀ + HkNeg.ofDerivLp μ Ω 1 F 1 le_rfl f₁ ∧
        ‖f₀‖ ^ 2 + ‖f₁‖ ^ 2 = ‖ℓ‖ ^ 2 := by
  set w := (HkZero.riesz μ Ω 1 F).symm ℓ
  refine ⟨(w : WkpSpace μ Ω 2 1 F).toLp, (w : WkpSpace μ Ω 2 1 F).derivLp 1 le_rfl, ?_, ?_⟩
  · ext v
    rw [add_apply, HkNeg.ofLp_apply, HkNeg.ofDerivLp_apply,
      ← HkZero.inner_riesz_symm_apply ℓ v, ← HkNeg.ofPiLp_toPiLp, HkNeg.ofPiLp_apply_eq_sum,
      Fin.sum_univ_two, ← WkpSpace.inner_derivLp_zero]
    rfl
  · rw [← (HkZero.riesz μ Ω 1 F).symm.norm_map ℓ, HkZero.norm_def, WkpSpace.norm_sq_eq_sum,
      Fin.sum_univ_two, ← WkpSpace.norm_derivLp_zero]
    rfl

variable (μ Ω F) in
/-- `lineDeriv` as a linear map. -/
private def lineDerivₗ (w : E) : Lp F 2 (μ.restrict Ω) →ₗ[ℝ] H1Neg μ Ω F where
  toFun f := -(innerSL ℝ f).comp
    (((applyCLM fun _ : Fin 1 ↦ w).compLpL 2 (μ.restrict Ω)).comp
      ((WkpSpace.derivLpCLM ℝ μ Ω 2 1 F 1 le_rfl).comp (WkpZero μ Ω 2 1 F).subtypeL))
  map_add' f f' := by ext v; simp; ring
  map_smul' c f := by ext v; simp

/-- The norm of `lineDerivₗ μ Ω F w f` is bounded above by `‖w‖ * ‖f‖`. -/
private theorem norm_lineDerivₗ_le (w : E) (f : Lp F 2 (μ.restrict Ω)) :
    ‖lineDerivₗ μ Ω F w f‖ ≤ ‖w‖ * ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [lineDerivₗ, LinearMap.coe_mk, AddHom.coe_mk, neg_apply, norm_neg]
  refine (norm_inner_le_norm f _).trans ?_
  rw [mul_comm ‖w‖, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg f)
  refine (ContinuousLinearMap.norm_compLp_le _ _).trans ?_
  refine mul_le_mul ?_ (WkpSpace.norm_derivLp_le 1 le_rfl (v : WkpSpace μ Ω 2 1 F)) (norm_nonneg _)
    (norm_nonneg _)
  simpa using norm_applyCLM_le (F := F) (fun _ : Fin 1 ↦ w)

variable (μ Ω F) in
/-- The **distributional derivative** `∂_w f ∈ H^{-1}(Ω; F)` of `f ∈ L²(Ω; F)` along `w ∈ E`:
`⟨∂_w f, v⟩ = -∫_Ω ⟪f, ∂_w v⟫` for `v ∈ H¹₀(Ω; F)`, a continuous linear map of norm at most
`‖w‖`. -/
def lineDeriv (w : E) : Lp F 2 (μ.restrict Ω) →L[ℝ] H1Neg μ Ω F :=
  (lineDerivₗ μ Ω F w).mkContinuous ‖w‖ (norm_lineDerivₗ_le w)

/-- `⟨∂_w f, v⟩ = -⟪f, ∂_w v⟫_{L²}`, with `∂_w v = Dv (w)` as an element of `L²(Ω; F)`. -/
theorem lineDeriv_apply_eq_inner (w : E) (f : Lp F 2 (μ.restrict Ω)) (v : H1Zero μ Ω F) :
    lineDeriv μ Ω F w f v =
      -⟪f, (applyCLM fun _ : Fin 1 ↦ w).compLp ((v : WkpSpace μ Ω 2 1 F).derivLp 1 le_rfl)⟫ :=
  rfl

/-- Integral form: `⟨∂_w f, v⟩ = -∫_Ω ⟪f(x), Dv(x) w⟫ dμ`. -/
theorem lineDeriv_apply (w : E) (f : Lp F 2 (μ.restrict Ω)) (v : H1Zero μ Ω F) :
    lineDeriv μ Ω F w f v =
      -∫ x in Ω, ⟪f x, weakFDeriv μ Ω (v : WkpSpace μ Ω 2 1 F) x w⟫ ∂μ := by
  rw [lineDeriv_apply_eq_inner, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(applyCLM (F := F) fun _ : Fin 1 ↦ w).coeFn_compLp (p := 2)
      ((v : WkpSpace μ Ω 2 1 F).derivLp 1 le_rfl),
    WkpSpace.coeFn_derivLp 1 le_rfl (v : WkpSpace μ Ω 2 1 F)] with x h1 h2
  rw [h1, h2, applyCLM_apply, weakFDeriv_apply]

/-- `‖∂_w‖_{L² → H^{-1}} ≤ ‖w‖`. -/
theorem norm_lineDeriv_le (w : E) : ‖lineDeriv μ Ω F w‖ ≤ ‖w‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg w) _

/-- The pairing of `f₀ - Σᵢ ∂_{wᵢ} fᵢ ∈ H^{-1}` with `v ∈ H¹₀`:
`∫_Ω ⟪f₀, v⟫ + Σᵢ ∫_Ω ⟪fᵢ, ∂_{wᵢ} v⟫`. -/
theorem ofLp_sub_sum_lineDeriv_apply {ι : Type*} [Fintype ι] (w : ι → E)
    (f₀ : Lp F 2 (μ.restrict Ω)) (f : ι → Lp F 2 (μ.restrict Ω)) (v : H1Zero μ Ω F) :
    (HkNeg.ofLp μ Ω 1 F f₀ - ∑ i, lineDeriv μ Ω F (w i) (f i)) v =
      ∫ x in Ω, ⟪f₀ x, (v : WkpSpace μ Ω 2 1 F) x⟫ ∂μ +
        ∑ i, ∫ x in Ω, ⟪f i x, weakFDeriv μ Ω (v : WkpSpace μ Ω 2 1 F) x (w i)⟫ ∂μ := by
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply,
    HkNeg.ofLp_apply_eq_integral, lineDeriv_apply, Finset.sum_neg_distrib, sub_neg_eq_add]

/-- `‖f₀ - Σᵢ ∂_{wᵢ} fᵢ‖_{H^{-1}} ≤ ‖f₀‖ + Σᵢ ‖wᵢ‖ ‖fᵢ‖`; for an orthonormal family `w` the bound
is `‖f₀‖ + Σᵢ ‖fᵢ‖`. -/
theorem norm_ofLp_sub_sum_lineDeriv_le {ι : Type*} [Fintype ι] (w : ι → E)
    (f₀ : Lp F 2 (μ.restrict Ω)) (f : ι → Lp F 2 (μ.restrict Ω)) :
    ‖HkNeg.ofLp μ Ω 1 F f₀ - ∑ i, lineDeriv μ Ω F (w i) (f i)‖ ≤
      ‖f₀‖ + ∑ i, ‖w i‖ * ‖f i‖ := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)))
  · exact ((HkNeg.ofLp μ Ω 1 F).le_of_opNorm_le HkNeg.norm_ofLp_le_one f₀).trans_eq (one_mul _)
  · exact (lineDeriv μ Ω F (w i)).le_of_opNorm_le (norm_lineDeriv_le (w i)) (f i)

/-- **Characterization of `H^{-1}(Ω; F)` in an orthonormal basis**: for every orthonormal basis
`b` of `E`, every `ℓ ∈ H^{-1}(Ω; F)` is `f₀ - Σᵢ ∂_{bᵢ} fᵢ` with `f₀, fᵢ ∈ L²(Ω; F)` and
`‖f₀‖² + Σᵢ ‖fᵢ‖² = ‖ℓ‖²` (take `f₀ = w`, `fᵢ = ∂_{bᵢ} w` for the Riesz representative `w` of
`ℓ`). -/
theorem exists_eq_ofLp_sub_sum_lineDeriv [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (ℓ : H1Neg μ Ω F) :
    ∃ (f₀ : Lp F 2 (μ.restrict Ω)) (f : ι → Lp F 2 (μ.restrict Ω)),
      ℓ = HkNeg.ofLp μ Ω 1 F f₀ - ∑ i, lineDeriv μ Ω F (b i) (f i) ∧
        ‖f₀‖ ^ 2 + ∑ i, ‖f i‖ ^ 2 = ‖ℓ‖ ^ 2 := by
  obtain ⟨f₀, f₁, rfl, hn⟩ := exists_eq_ofLp_add_ofDerivLp ℓ
  refine ⟨f₀, fun i ↦ (applyCLM fun _ : Fin 1 ↦ b i).compLp f₁, ?_, ?_⟩
  · ext v
    simp only [add_apply, sub_apply,
      FunLike.coe_sum, Finset.sum_apply, lineDeriv_apply_eq_inner,
      Finset.sum_neg_distrib, sub_neg_eq_add, HkNeg.ofDerivLp_apply]
    rw [inner_lp_eq_sum_applyCLM b]
  · rw [← hn]
    congr 1
    rw [← real_inner_self_eq_norm_sq, inner_lp_eq_sum_applyCLM b]
    simp only [real_inner_self_eq_norm_sq]

/-- **Characterization of `H^{-1}(Ω; F)` in coordinates**: for `Ω ⊆ ℝⁿ` open, every
`ℓ ∈ H^{-1}(Ω; F)` is `f₀ - Σᵢ ∂ᵢ fᵢ` with `f₀, fᵢ ∈ L²(Ω; F)` and
`‖f₀‖² + Σᵢ ‖fᵢ‖² = ‖ℓ‖²`, where `∂ᵢ` is the derivative along the `i`-th unit vector. -/
theorem exists_eq_ofLp_sub_sum_lineDeriv_single {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [μ.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin n))} (ℓ : H1Neg μ Ω F) :
    ∃ (f₀ : Lp F 2 (μ.restrict Ω)) (f : Fin n → Lp F 2 (μ.restrict Ω)),
      ℓ = HkNeg.ofLp μ Ω 1 F f₀ - ∑ i, lineDeriv μ Ω F (EuclideanSpace.single i 1) (f i) ∧
        ‖f₀‖ ^ 2 + ∑ i, ‖f i‖ ^ 2 = ‖ℓ‖ ^ 2 := by
  have hb : ∀ i, EuclideanSpace.basisFun (Fin n) ℝ i = EuclideanSpace.single i 1 :=
    EuclideanSpace.basisFun_apply (Fin n) ℝ
  obtain ⟨f₀, f, h, hn⟩ := exists_eq_ofLp_sub_sum_lineDeriv (EuclideanSpace.basisFun (Fin n) ℝ) ℓ
  simp only [hb] at h
  exact ⟨f₀, f, h, hn⟩

end H1Neg

end PDEResLib
