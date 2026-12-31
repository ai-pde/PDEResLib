import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Euclidean.PartialDeriv
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Space

/-!
# Sobolev norms on `ℝⁿ` in coordinates

For `E = EuclideanSpace ℝ (Fin n)`, the Sobolev norm of `W^{k,p}(Ω; F)` measures `D^j u`
pointwise in the Frobenius norm. This file compares it with the textbook norm
`(Σ_{|α| ≤ k} ‖∂^α u‖ₚᵖ)^{1/p}` built from the weak partial derivatives
`weakPartialDeriv μ Ω α u` (`Sobolev/Basic/Euclidean/PartialDeriv.lean`), and with the analogous
sum over ordered tuples of directions. Norms of functions are Mathlib's `lpNorm`.

## Main results

* Pointwise, for a multilinear map `A`: `norm_toFrobenius_sq_eq_sum_norm_apply_single`
  (`|A|²_Frob = Σ_s ‖A (e_s)‖²` for values in an inner-product space), and for values in any
  normed space `norm_apply_single_le_norm_toFrobenius` (`‖A (e_s)‖ ≤ |A|_Frob`),
  `ContinuousMultilinearMap.norm_le_sum_norm_apply_single` (`‖A‖_op ≤ Σ_s ‖A (e_s)‖`),
  `norm_toFrobenius_le_sum_norm_apply_single` (`|A|_Frob ≤ √(nʲ) Σ_s ‖A (e_s)‖`). For a linear
  form `ℓ` on `ℝⁿ` (a gradient): `norm_sq_eq_sum_sq_apply_single` (`‖ℓ‖² = Σᵢ ℓ(eᵢ)²`) and
  `norm_le_sqrt_mul_of_forall_abs_apply_single_le` (`|ℓ(eᵢ)| ≤ M` for all `i` gives `‖ℓ‖ ≤ √n M`).
* `MemWkp.ae_norm_toFrobenius_sq_eq_sum_multinomial`: `|D^j u|² = Σ_{|α| = j} (j!/α!) |∂^α u|²`
  a.e., for values in an inner-product space.
* `p = 2`, values in a Hilbert space (identities): `WkpSpace.norm_sq_eq_sum_lpNorm_apply_single`
  (`‖u‖² = Σ_{j ≤ k} Σ_s ‖D^j u (e_s)‖²_{L²}`) and
  `WkpSpace.norm_sq_eq_sum_multinomial_mul_lpNorm_weakPartialDeriv`
  (`‖u‖² = Σ_{|α| ≤ k} (|α|!/α!) ‖∂^α u‖²_{L²}`).
* `1 ≤ p < ∞`, values in a Banach space, `K = max(n, 1)ᵏ` (two-sided equivalence):
  `WkpSpace.sum_lpNorm_weakPartialDeriv_rpow_le` (`Σ_{|α| ≤ k} ‖∂^α u‖ₚᵖ ≤ K ‖u‖ᵖ`) and
  `WkpSpace.norm_rpow_le_sum_lpNorm_weakPartialDeriv` (`‖u‖ᵖ ≤ K^{3p/2 - 1} k! Σ_{|α| ≤ k}
  ‖∂^α u‖ₚᵖ`); the same for ordered tuples, without the factor `k!`:
  `WkpSpace.sum_lpNorm_apply_single_rpow_le`, `WkpSpace.norm_rpow_le_sum_lpNorm_apply_single`.

## Implementation notes

* For a non-Hilbert value space the Frobenius norm is computed in `stdOrthonormalBasis`, which
  need not be the coordinate basis, so the comparison goes through the operator norm and has
  dimensional constants. They are crude (not optimized); only their dependence on `n`, `k`, `p`
  alone matters.
* Multi-indices of order `≤ k` are summed as `Σ_{j : Fin (k + 1)} Σ_{α ∈ piAntidiag univ j}`,
  matching `WkpSpace.norm_eq_sum`.
-/

open MeasureTheory TopologicalSpace Filter Finset
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {k j : ℕ}

/-! ### Pointwise norms of multilinear maps in coordinates -/

section Pointwise

omit [CompleteSpace F]

variable {n : ℕ}

/-- `‖A (e_{s 0}, …, e_{s (j-1)})‖ ≤ |A|_Frob`. -/
theorem norm_apply_single_le_norm_toFrobenius
    (A : EuclideanSpace ℝ (Fin n) [×j]→L[ℝ] F) (s : Fin j → Fin n) :
    ‖A fun m ↦ EuclideanSpace.single (s m) 1‖ ≤ ‖FrobeniusMultilinear.toFrobenius A‖ := by
  simpa using FrobeniusMultilinear.norm_ofFrobenius_apply_le (FrobeniusMultilinear.toFrobenius A)
    fun m ↦ EuclideanSpace.single (s m) (1 : ℝ)

/-- The norm of a multilinear map on `EuclideanSpace ℝ ι` is at most the sum of the norms of its
values on tuples of standard basis vectors. -/
theorem _root_.ContinuousMultilinearMap.norm_le_sum_norm_apply_single {ι : Type*}
    [Fintype ι] [DecidableEq ι] {n : ℕ} (M : EuclideanSpace ℝ ι [×n]→L[ℝ] F) :
    ‖M‖ ≤ ∑ r : Fin n → ι, ‖M fun k ↦ EuclideanSpace.single (r k) 1‖ := by
  refine M.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hv : v = fun k ↦ ∑ j, v k j • EuclideanSpace.single j (1 : ℝ) := funext fun k ↦ by
    simpa using ((EuclideanSpace.basisFun ι ℝ).sum_repr (v k)).symm
  calc ‖M v‖ = ‖M fun k ↦ ∑ j, v k j • EuclideanSpace.single j (1 : ℝ)‖ := by rw [← hv]
    _ = ‖∑ r : Fin n → ι, (∏ k, v k (r k)) • M fun k ↦ EuclideanSpace.single (r k) 1‖ := by
        rw [M.map_sum]; simp_rw [M.map_smul_univ]
    _ ≤ ∑ r : Fin n → ι, (∏ k, ‖v k‖) * ‖M fun k ↦ EuclideanSpace.single (r k) 1‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [norm_smul, norm_prod]
        gcongr with k
        exact PiLp.norm_apply_le (v k) (r k)
    _ = _ := by rw [Finset.sum_mul]; simp_rw [mul_comm]

/-- `|A|_Frob ≤ √(nʲ) Σ_s ‖A (e_s)‖`, for values in any normed space. -/
theorem norm_toFrobenius_le_sum_norm_apply_single (A : EuclideanSpace ℝ (Fin n) [×j]→L[ℝ] F) :
    ‖FrobeniusMultilinear.toFrobenius A‖ ≤
      √((n : ℝ) ^ j) * ∑ s : Fin j → Fin n, ‖A fun m ↦ EuclideanSpace.single (s m) 1‖ := by
  refine (FrobeniusMultilinear.norm_toFrobenius_le A).trans ?_
  rw [finrank_euclideanSpace_fin]
  gcongr
  exact A.norm_le_sum_norm_apply_single

/-- For values in an inner-product space, `|A|²_Frob = Σ_s ‖A (e_{s 0}, …, e_{s (j-1)})‖²`, the sum
over all ordered tuples of coordinate directions. -/
theorem norm_toFrobenius_sq_eq_sum_norm_apply_single {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] (A : EuclideanSpace ℝ (Fin n) [×j]→L[ℝ] G) :
    ‖FrobeniusMultilinear.toFrobenius A‖ ^ 2 =
      ∑ s : Fin j → Fin n, ‖A fun m ↦ EuclideanSpace.single (s m) 1‖ ^ 2 := by
  simpa using FrobeniusMultilinear.norm_sq_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ)
    (FrobeniusMultilinear.toFrobenius A)

/-- **The Frobenius norm in multi-index form**: for `u ∈ W^{k,p}(Ω)` with values in an
inner-product space and `j ≤ k`, `|D^j u|² = Σ_{|α| = j} (j!/α!) |∂^α u|²` a.e. on `Ω`. -/
theorem MemWkp.ae_norm_toFrobenius_sq_eq_sum_multinomial {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} {u : EuclideanSpace ℝ (Fin n) → G}
    (h : MemWkp μ Ω p k u) (hj : j ≤ k) :
    ∀ᵐ x ∂μ.restrict Ω, ‖FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω j u x)‖ ^ 2 =
      ∑ α ∈ piAntidiag univ j, (Nat.multinomial univ α : ℝ) * ‖weakPartialDeriv μ Ω α u x‖ ^ 2 := by
  have : ∀ᵐ x ∂μ.restrict Ω, ∀ s : Fin j → Fin n, weakPartialDeriv μ Ω (multiIndexOf s) u x =
      weakIteratedFDeriv μ Ω j u x fun m ↦ EuclideanSpace.single (s m) 1 :=
    ae_all_iff.2 fun s ↦ h.weakPartialDeriv_ae_eq s rfl hj
  filter_upwards [this] with x hx
  rw [norm_toFrobenius_sq_eq_sum_norm_apply_single]
  simp_rw [← hx]
  exact sum_comp_multiIndexOf fun α ↦ ‖weakPartialDeriv μ Ω α u x‖ ^ 2

/-- The sum of the `q`-th powers of the entries of `A` is at most `n^j` times the `q`-th power of
its Frobenius norm. -/
private theorem sum_norm_apply_single_rpow_le (A : EuclideanSpace ℝ (Fin n) [×j]→L[ℝ] F)
    {q : ℝ} (hq : 0 ≤ q) :
    ∑ s : Fin j → Fin n, ‖A fun m ↦ EuclideanSpace.single (s m) 1‖ ^ q ≤
      (n : ℝ) ^ j * ‖FrobeniusMultilinear.toFrobenius A‖ ^ q := by
  calc ∑ s : Fin j → Fin n, ‖A fun m ↦ EuclideanSpace.single (s m) 1‖ ^ q
      ≤ ∑ _s : Fin j → Fin n, ‖FrobeniusMultilinear.toFrobenius A‖ ^ q := by
        gcongr with s
        exact norm_apply_single_le_norm_toFrobenius A s
    _ = (n : ℝ) ^ j * ‖FrobeniusMultilinear.toFrobenius A‖ ^ q := by simp

/-- The `q`-th power of the Frobenius norm of `A` is bounded by the sum of the `q`-th powers of its
entries. -/
private theorem norm_toFrobenius_rpow_le (A : EuclideanSpace ℝ (Fin n) [×j]→L[ℝ] F) {q : ℝ}
    (hq : 1 ≤ q) :
    ‖FrobeniusMultilinear.toFrobenius A‖ ^ q ≤ ((n : ℝ) ^ j) ^ (q / 2) * ((n : ℝ) ^ j) ^ (q - 1) *
      ∑ s : Fin j → Fin n, ‖A fun m ↦ EuclideanSpace.single (s m) 1‖ ^ q := by
  have h0 : (0 : ℝ) ≤ (n : ℝ) ^ j := by positivity
  calc ‖FrobeniusMultilinear.toFrobenius A‖ ^ q
      ≤ (√((n : ℝ) ^ j) * ∑ s : Fin j → Fin n, ‖A fun m ↦ EuclideanSpace.single (s m) 1‖) ^ q :=
        Real.rpow_le_rpow (norm_nonneg _) (norm_toFrobenius_le_sum_norm_apply_single A)
          (by linarith)
    _ = ((n : ℝ) ^ j) ^ (q / 2) *
          (∑ s : Fin j → Fin n, ‖A fun m ↦ EuclideanSpace.single (s m) 1‖) ^ q := by
        rw [Real.mul_rpow (Real.sqrt_nonneg _) (sum_nonneg fun _ _ ↦ norm_nonneg _),
          Real.sqrt_eq_rpow, ← Real.rpow_mul h0]
        ring_nf
    _ ≤ ((n : ℝ) ^ j) ^ (q / 2) * (((n : ℝ) ^ j) ^ (q - 1) *
          ∑ s : Fin j → Fin n, ‖A fun m ↦ EuclideanSpace.single (s m) 1‖ ^ q) := by
        gcongr
        simpa using Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := univ)
          (f := fun s : Fin j → Fin n ↦ ‖A fun m ↦ EuclideanSpace.single (s m) 1‖) hq
          (fun _ _ ↦ norm_nonneg _)
    _ = _ := by ring

/-- **The norm of a linear form on `ℝⁿ` in coordinates**: `‖ℓ‖² = Σᵢ ℓ(eᵢ)²`, the squared Euclidean
length of the gradient vector `(ℓ(e₁), …, ℓ(eₙ))`. -/
theorem norm_sq_eq_sum_sq_apply_single (ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ‖ℓ‖ ^ 2 = ∑ i, ℓ (EuclideanSpace.single i 1) ^ 2 := by
  rw [← FrobeniusMultilinear.norm_toFrobenius_continuousMultilinearCurryFin1_symm ℓ,
    FrobeniusMultilinear.norm_toFrobenius_sq_of_fin_one (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [EuclideanSpace.basisFun_apply]

/-- **Coordinate bounds for a linear form on `ℝⁿ`**: `|ℓ(eᵢ)| ≤ M` for all `i` gives
`‖ℓ‖ ≤ √n M`. -/
theorem norm_le_sqrt_mul_of_forall_abs_apply_single_le (ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    {M : ℝ} (h : ∀ i, |ℓ (EuclideanSpace.single i 1)| ≤ M) : ‖ℓ‖ ≤ √(n : ℝ) * M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 := norm_sq_eq_sum_sq_apply_single ℓ
    simp only [univ_eq_empty, sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      pow_eq_zero_iff, norm_eq_zero] at h0
    simp [h0]
  have hM : 0 ≤ M := (abs_nonneg _).trans (h ⟨0, hn⟩)
  rw [← Real.sqrt_sq (norm_nonneg ℓ), norm_sq_eq_sum_sq_apply_single, ← Real.sqrt_sq hM,
    ← Real.sqrt_mul (Nat.cast_nonneg n)]
  refine Real.sqrt_le_sqrt ((sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]))
  exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (h i) 2)
end Pointwise

/-! ### The Sobolev norm in coordinates -/

section Norm

variable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {p : ℝ≥0∞}

/-- `Σ_s ‖∂_s u‖ₚ^q = Σ_{|α| = j} (j!/α!) ‖∂^α u‖ₚ^q` over the tuples `s` of `j ≤ k` directions. -/
private theorem MemWkp.sum_lpNorm_apply_single_rpow_eq {u : EuclideanSpace ℝ (Fin n) → F}
    (h : MemWkp μ Ω p k u) (hj : j ≤ k) (q : ℝ) :
    ∑ s : Fin j → Fin n, lpNorm (fun x ↦ weakIteratedFDeriv μ Ω j u x fun m ↦
      EuclideanSpace.single (s m) 1) p (μ.restrict Ω) ^ q =
      ∑ α ∈ piAntidiag univ j, (Nat.multinomial univ α : ℝ) *
        lpNorm (weakPartialDeriv μ Ω α u) p (μ.restrict Ω) ^ q := by
  rw [← sum_comp_multiIndexOf]
  exact sum_congr rfl fun s _ ↦ by rw [lpNorm_congr_ae (h.weakPartialDeriv_ae_eq s rfl hj)]

/-- `1 ≤ |α|!/α! ≤ k!` for `|α| = j ≤ k`. -/
private theorem one_le_multinomial_le {α : Fin n → ℕ} (hα : α ∈ piAntidiag univ j) (hj : j ≤ k) :
    1 ≤ (Nat.multinomial univ α : ℝ) ∧ (Nat.multinomial univ α : ℝ) ≤ k.factorial := by
  refine ⟨by exact_mod_cast Nat.multinomial_pos univ α, ?_⟩
  have h := Nat.multinomial_spec univ α
  rw [(mem_piAntidiag.1 hα).1] at h
  exact_mod_cast (Nat.le_mul_of_pos_left _ (prod_pos fun i _ ↦ Nat.factorial_pos (α i))).trans
    (h.le.trans (Nat.factorial_le hj))

namespace WkpSpace

variable [Fact (1 ≤ p)]

/-- If `p ≠ ∞`, then `p.toReal` is nonzero. -/
private theorem toReal_ne_zero (hp : p ≠ ∞) : p.toReal ≠ 0 :=
  ENNReal.toReal_ne_zero.2 ⟨(zero_lt_one.trans_le Fact.out).ne', hp⟩

/-- `‖u‖ᵖ = Σ_{j ≤ k} ∫_Ω |D^j u|ᵖ`. -/
private theorem norm_rpow_eq_sum_integral (hp : p ≠ ∞) (u : WkpSpace μ Ω p k F) :
    ‖u‖ ^ p.toReal = ∑ j : Fin (k + 1), ∫ x in Ω,
      ‖FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω j u x)‖ ^ p.toReal ∂μ := by
  rw [norm_eq_sum hp, one_div, Real.rpow_inv_rpow (sum_nonneg fun _ _ ↦ by positivity)
    (toReal_ne_zero hp)]
  refine sum_congr rfl fun j _ ↦ ?_
  have hm := u.memLp_toFrobenius_weakIteratedFDeriv (Nat.lt_succ_iff.1 j.isLt)
  rw [← lpNorm_rpow_eq_integral hm.aestronglyMeasurable (zero_lt_one.trans_le Fact.out).ne' hp,
    Lp.norm_def,
    eLpNorm_congr_ae (coeFn_derivLp _ _ u), toReal_eLpNorm]

/-- If `p ≠ ∞` and `j ≤ k`, then `lpNorm (fun x ↦ weakIteratedFDeriv μ Ω j u x fun m ↦
EuclideanSpace.single (s m) 1) p (μ.restrict Ω) ^ p.toReal` is the integral `∫ x in Ω,
‖weakIteratedFDeriv μ Ω j u x fun m ↦ EuclideanSpace.single (s m) 1‖ ^ p.toReal ∂μ`. -/
private theorem lpNorm_apply_single_rpow_eq (hp : p ≠ ∞) (u : WkpSpace μ Ω p k F) (j : ℕ)
    (hj : j ≤ k) (s : Fin j → Fin n) :
    lpNorm (fun x ↦ weakIteratedFDeriv μ Ω j u x fun m ↦ EuclideanSpace.single (s m) 1) p
      (μ.restrict Ω) ^ p.toReal = ∫ x in Ω,
        ‖weakIteratedFDeriv μ Ω j u x fun m ↦ EuclideanSpace.single (s m) 1‖ ^ p.toReal ∂μ :=
  lpNorm_rpow_eq_integral
    (memLp_apply_const (u.memWkp.memLp_weakIteratedFDeriv hj) _).aestronglyMeasurable
    (zero_lt_one.trans_le Fact.out).ne' hp

/-- If `p ≠ ∞` and `j ≤ k`, then `fun x ↦ ‖weakIteratedFDeriv μ Ω j u x fun m ↦
EuclideanSpace.single (s m) 1‖ ^ p.toReal` is integrable with respect to `μ.restrict Ω`. -/
private theorem integrable_norm_apply_single_rpow (hp : p ≠ ∞) (u : WkpSpace μ Ω p k F) (j : ℕ)
    (hj : j ≤ k) (s : Fin j → Fin n) :
    Integrable (fun x ↦ ‖weakIteratedFDeriv μ Ω j u x fun m ↦ EuclideanSpace.single (s m) 1‖ ^
      p.toReal) (μ.restrict Ω) :=
  (memLp_apply_const (u.memWkp.memLp_weakIteratedFDeriv hj) _).integrable_norm_rpow
    (zero_lt_one.trans_le Fact.out).ne' hp

/-- The `p`-th power of the Frobenius norm of a weak derivative of a `W^{k,p}` function is
integrable. -/
private theorem integrable_norm_toFrobenius_rpow (hp : p ≠ ∞) (u : WkpSpace μ Ω p k F) (j : ℕ)
    (hj : j ≤ k) :
    Integrable (fun x ↦ ‖FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω j u x)‖ ^
      p.toReal) (μ.restrict Ω) :=
  (u.memLp_toFrobenius_weakIteratedFDeriv hj).integrable_norm_rpow
    (zero_lt_one.trans_le Fact.out).ne' hp

/-- The number `nʲ` of tuples `Fin j → Fin n` is at most `max(n, 1)ᵏ` for `j ≤ k`. -/
private theorem pow_le_max_pow (hj : j ≤ k) : (n : ℝ) ^ j ≤ (max (n : ℝ) 1) ^ k :=
  (pow_le_pow_left₀ (Nat.cast_nonneg n) (le_max_left _ _) j).trans
    (pow_le_pow_right₀ (le_max_right _ _) hj)

/-- **Partial derivatives are bounded by the Sobolev norm** (ordered tuples): for `1 ≤ p < ∞`,
`Σ_{j ≤ k} Σ_{s : Fin j → Fin n} ‖D^j u (e_s)‖ₚᵖ ≤ max(n, 1)ᵏ ‖u‖ᵖ`. -/
theorem sum_lpNorm_apply_single_rpow_le (hp : p ≠ ∞) (u : WkpSpace μ Ω p k F) :
    ∑ j : Fin (k + 1), ∑ s : Fin j → Fin n,
      lpNorm (fun x ↦ weakIteratedFDeriv μ Ω j u x fun m ↦ EuclideanSpace.single (s m) 1) p
        (μ.restrict Ω) ^ p.toReal ≤ (max (n : ℝ) 1) ^ k * ‖u‖ ^ p.toReal := by
  rw [norm_rpow_eq_sum_integral hp, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
  simp_rw [lpNorm_apply_single_rpow_eq hp u j hj]
  rw [← integral_finsetSum _ fun s _ ↦ integrable_norm_apply_single_rpow hp u j hj s,
    ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun s _ ↦
    integrable_norm_apply_single_rpow hp u j hj s)
    ((integrable_norm_toFrobenius_rpow hp u j hj).const_mul _) fun x ↦ ?_
  refine (sum_norm_apply_single_rpow_le _ ENNReal.toReal_nonneg).trans ?_
  gcongr
  exact pow_le_max_pow hj

/-- **The Sobolev norm is bounded by the partial derivatives** (ordered tuples): for `1 ≤ p < ∞`
and `K = max(n, 1)ᵏ`, `‖u‖ᵖ ≤ K^{3p/2 - 1} Σ_{j ≤ k} Σ_{s : Fin j → Fin n} ‖D^j u (e_s)‖ₚᵖ`. -/
theorem norm_rpow_le_sum_lpNorm_apply_single (hp : p ≠ ∞) (u : WkpSpace μ Ω p k F) :
    ‖u‖ ^ p.toReal ≤ ((max (n : ℝ) 1) ^ k) ^ (3 * p.toReal / 2 - 1) *
      ∑ j : Fin (k + 1), ∑ s : Fin j → Fin n,
        lpNorm (fun x ↦ weakIteratedFDeriv μ Ω j u x fun m ↦ EuclideanSpace.single (s m) 1) p
          (μ.restrict Ω) ^ p.toReal := by
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  set K : ℝ := (max (n : ℝ) 1) ^ k
  have hK : 1 ≤ K := one_le_pow₀ (le_max_right _ _)
  rw [norm_rpow_eq_sum_integral hp, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
  simp_rw [lpNorm_apply_single_rpow_eq hp u j hj]
  rw [← integral_finsetSum _ fun s _ ↦ integrable_norm_apply_single_rpow hp u j hj s,
    ← integral_const_mul]
  refine integral_mono (integrable_norm_toFrobenius_rpow hp u j hj)
    ((integrable_finsetSum _ fun s _ ↦
      integrable_norm_apply_single_rpow hp u j hj s).const_mul _) fun x ↦ ?_
  refine (norm_toFrobenius_rpow_le _ hq).trans ?_
  have hC : ((n : ℝ) ^ (j : ℕ)) ^ (p.toReal / 2) * ((n : ℝ) ^ (j : ℕ)) ^ (p.toReal - 1) ≤
      K ^ (3 * p.toReal / 2 - 1) := by
    calc ((n : ℝ) ^ (j : ℕ)) ^ (p.toReal / 2) * ((n : ℝ) ^ (j : ℕ)) ^ (p.toReal - 1)
        ≤ K ^ (p.toReal / 2) * K ^ (p.toReal - 1) := by
          gcongr <;> exact pow_le_max_pow hj
      _ = K ^ (3 * p.toReal / 2 - 1) := by
          rw [← Real.rpow_add (zero_lt_one.trans_le hK)]
          ring_nf
  gcongr

/-- **The `H^k` norm in coordinates** (ordered tuples): for values in a Hilbert space,
`‖u‖²_{H^k} = Σ_{j ≤ k} Σ_{s : Fin j → Fin n} ‖D^j u (e_s)‖²_{L²}`. -/
theorem norm_sq_eq_sum_lpNorm_apply_single {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] (u : WkpSpace μ Ω 2 k G) :
    ‖u‖ ^ 2 = ∑ j : Fin (k + 1), ∑ s : Fin j → Fin n,
      lpNorm (fun x ↦ weakIteratedFDeriv μ Ω j u x fun m ↦ EuclideanSpace.single (s m) 1) 2
        (μ.restrict Ω) ^ 2 := by
  have h := norm_rpow_eq_sum_integral (p := 2) ENNReal.ofNat_ne_top u
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [h]
  refine sum_congr rfl fun j _ ↦ ?_
  have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
  have h' := fun s ↦ lpNorm_apply_single_rpow_eq (p := 2) ENNReal.ofNat_ne_top u j hj s
  have hi := fun s ↦ integrable_norm_apply_single_rpow (p := 2) ENNReal.ofNat_ne_top u j hj s
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h' hi
  simp_rw [h', norm_toFrobenius_sq_eq_sum_norm_apply_single]
  exact integral_finsetSum _ fun s _ ↦ hi s

/-- **The `H^k` norm in multi-index form**: for values in a Hilbert space,
`‖u‖²_{H^k} = Σ_{|α| ≤ k} (|α|!/α!) ‖∂^α u‖²_{L²}`. -/
theorem norm_sq_eq_sum_multinomial_mul_lpNorm_weakPartialDeriv {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] (u : WkpSpace μ Ω 2 k G) :
    ‖u‖ ^ 2 = ∑ j : Fin (k + 1), ∑ α ∈ piAntidiag univ (j : ℕ),
      (Nat.multinomial univ α : ℝ) * lpNorm (weakPartialDeriv μ Ω α u) 2 (μ.restrict Ω) ^ 2 := by
  rw [norm_sq_eq_sum_lpNorm_apply_single]
  refine sum_congr rfl fun j _ ↦ ?_
  have h := u.memWkp.sum_lpNorm_apply_single_rpow_eq (Nat.lt_succ_iff.1 j.isLt) 2
  simp only [Real.rpow_two] at h
  exact h

/-- **Partial derivatives are bounded by the Sobolev norm** (multi-indices): for `1 ≤ p < ∞`,
`Σ_{|α| ≤ k} ‖∂^α u‖ₚᵖ ≤ max(n, 1)ᵏ ‖u‖ᵖ`. -/
theorem sum_lpNorm_weakPartialDeriv_rpow_le (hp : p ≠ ∞) (u : WkpSpace μ Ω p k F) :
    ∑ j : Fin (k + 1), ∑ α ∈ piAntidiag univ (j : ℕ),
      lpNorm (weakPartialDeriv μ Ω α u) p (μ.restrict Ω) ^ p.toReal ≤
        (max (n : ℝ) 1) ^ k * ‖u‖ ^ p.toReal := by
  refine le_trans ?_ (sum_lpNorm_apply_single_rpow_le hp u)
  refine sum_le_sum fun j _ ↦ ?_
  rw [u.memWkp.sum_lpNorm_apply_single_rpow_eq (Nat.lt_succ_iff.1 j.isLt)]
  refine sum_le_sum fun α hα ↦ ?_
  exact le_mul_of_one_le_left (Real.rpow_nonneg lpNorm_nonneg _)
    (one_le_multinomial_le hα (Nat.lt_succ_iff.1 j.isLt)).1

/-- **The Sobolev norm is bounded by the partial derivatives** (multi-indices): for `1 ≤ p < ∞`
and `K = max(n, 1)ᵏ`, `‖u‖ᵖ ≤ K^{3p/2 - 1} k! Σ_{|α| ≤ k} ‖∂^α u‖ₚᵖ`. -/
theorem norm_rpow_le_sum_lpNorm_weakPartialDeriv (hp : p ≠ ∞) (u : WkpSpace μ Ω p k F) :
    ‖u‖ ^ p.toReal ≤ ((max (n : ℝ) 1) ^ k) ^ (3 * p.toReal / 2 - 1) * k.factorial *
      ∑ j : Fin (k + 1), ∑ α ∈ piAntidiag univ (j : ℕ),
        lpNorm (weakPartialDeriv μ Ω α u) p (μ.restrict Ω) ^ p.toReal := by
  refine (norm_rpow_le_sum_lpNorm_apply_single hp u).trans ?_
  rw [mul_assoc]
  gcongr
  rw [mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [u.memWkp.sum_lpNorm_apply_single_rpow_eq (Nat.lt_succ_iff.1 j.isLt), mul_sum]
  refine sum_le_sum fun α hα ↦ ?_
  exact mul_le_mul_of_nonneg_right (one_le_multinomial_le hα (Nat.lt_succ_iff.1 j.isLt)).2
    (Real.rpow_nonneg lpNorm_nonneg _)

end WkpSpace

end Norm

end PDEResLib
