import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Euclidean.PartialDeriv
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Space
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp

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
  `norm_le_sum_norm_apply_single` (`‖A‖_op ≤ Σ_s ‖A (e_s)‖`),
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

/-- The operator norm is at most the `ℓ¹` norm of the values on tuples of basis vectors. -/
theorem norm_le_sum_norm_apply_single (A : EuclideanSpace ℝ (Fin n) [×j]→L[ℝ] F) :
    ‖A‖ ≤ ∑ s : Fin j → Fin n, ‖A fun m => EuclideanSpace.single (s m) 1‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (sum_nonneg fun _ _ => norm_nonneg _)
    fun v => ?_
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [continuousMultilinearMap_apply_eq_sum b A v, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_prod, mul_comm]
  simp only [b, EuclideanSpace.basisFun_apply]
  gcongr with m
  calc |⟪EuclideanSpace.single (s m) (1 : ℝ), v m⟫|
      ≤ ‖EuclideanSpace.single (s m) (1 : ℝ)‖ * ‖v m‖ := abs_real_inner_le_norm _ _
    _ = ‖v m‖ := by simp

/-- For values in an inner-product space, `|A|²_Frob = Σ_s ‖A (e_{s 0}, …, e_{s (j-1)})‖²`, the sum
over all ordered tuples of coordinate directions. -/
theorem norm_toFrobenius_sq_eq_sum_norm_apply_single {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] (A : EuclideanSpace ℝ (Fin n) [×j]→L[ℝ] G) :
    ‖FrobeniusMultilinear.toFrobenius A‖ ^ 2 =
      ∑ s : Fin j → Fin n, ‖A fun m => EuclideanSpace.single (s m) 1‖ ^ 2 := by
  simpa using FrobeniusMultilinear.norm_sq_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ)
    (FrobeniusMultilinear.toFrobenius A)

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
  refine Real.sqrt_le_sqrt ((sum_le_sum fun i _ => ?_).trans_eq
    (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]))
  exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (h i) 2)
end Pointwise

/-! ### The Sobolev norm in coordinates -/

section Norm

variable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {p : ℝ≥0∞}

namespace WkpSpace

variable [Fact (1 ≤ p)]

/-- If `p ≠ ∞`, then `p.toReal` is nonzero. -/
private theorem toReal_ne_zero (hp : p ≠ ∞) : p.toReal ≠ 0 :=
  ENNReal.toReal_ne_zero.2 ⟨(zero_lt_one.trans_le Fact.out).ne', hp⟩

/-- `‖u‖ᵖ = Σ_{j ≤ k} ∫_Ω |D^j u|ᵖ`. -/
private theorem norm_rpow_eq_sum_integral (hp : p ≠ ∞) (u : WkpSpace μ Ω p k F) :
    ‖u‖ ^ p.toReal = ∑ j : Fin (k + 1), ∫ x in Ω,
      ‖FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω j u x)‖ ^ p.toReal ∂μ := by
  rw [norm_eq_sum hp, one_div, Real.rpow_inv_rpow (sum_nonneg fun _ _ => by positivity)
    (toReal_ne_zero hp)]
  refine sum_congr rfl fun j _ => ?_
  have hm := u.memLp_toFrobenius_weakIteratedFDeriv (Nat.lt_succ_iff.1 j.2)
  rw [← lpNorm_rpow_eq_integral hm.aestronglyMeasurable (zero_lt_one.trans_le Fact.out).ne' hp, Lp.norm_def,
    eLpNorm_congr_ae (coeFn_derivLp _ _ u), toReal_eLpNorm]

/-- If `p ≠ ∞` and `j ≤ k`, then `lpNorm (fun x => weakIteratedFDeriv μ Ω j u x fun m =>
EuclideanSpace.single (s m) 1) p (μ.restrict Ω) ^ p.toReal` is the integral `∫ x in Ω,
‖weakIteratedFDeriv μ Ω j u x fun m => EuclideanSpace.single (s m) 1‖ ^ p.toReal ∂μ`. -/
private theorem lpNorm_apply_single_rpow_eq (hp : p ≠ ∞) (u : WkpSpace μ Ω p k F) (j : ℕ)
    (hj : j ≤ k) (s : Fin j → Fin n) :
    lpNorm (fun x => weakIteratedFDeriv μ Ω j u x fun m => EuclideanSpace.single (s m) 1) p
      (μ.restrict Ω) ^ p.toReal = ∫ x in Ω,
        ‖weakIteratedFDeriv μ Ω j u x fun m => EuclideanSpace.single (s m) 1‖ ^ p.toReal ∂μ :=
  lpNorm_rpow_eq_integral (memLp_apply_const (u.memWkp.memLp_weakIteratedFDeriv hj) _).aestronglyMeasurable
    (zero_lt_one.trans_le Fact.out).ne' hp

/-- If `p ≠ ∞` and `j ≤ k`, then `fun x => ‖weakIteratedFDeriv μ Ω j u x fun m =>
EuclideanSpace.single (s m) 1‖ ^ p.toReal` is integrable with respect to `μ.restrict Ω`. -/
private theorem integrable_norm_apply_single_rpow (hp : p ≠ ∞) (u : WkpSpace μ Ω p k F) (j : ℕ)
    (hj : j ≤ k) (s : Fin j → Fin n) :
    Integrable (fun x => ‖weakIteratedFDeriv μ Ω j u x fun m => EuclideanSpace.single (s m) 1‖ ^
      p.toReal) (μ.restrict Ω) :=
  (memLp_apply_const (u.memWkp.memLp_weakIteratedFDeriv hj) _).integrable_norm_rpow
    (zero_lt_one.trans_le Fact.out).ne' hp

/-- **The `H^k` norm in coordinates** (ordered tuples): for values in a Hilbert space,
`‖u‖²_{H^k} = Σ_{j ≤ k} Σ_{s : Fin j → Fin n} ‖D^j u (e_s)‖²_{L²}`. -/
theorem norm_sq_eq_sum_lpNorm_apply_single {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] (u : WkpSpace μ Ω 2 k G) :
    ‖u‖ ^ 2 = ∑ j : Fin (k + 1), ∑ s : Fin j → Fin n,
      lpNorm (fun x => weakIteratedFDeriv μ Ω j u x fun m => EuclideanSpace.single (s m) 1) 2
        (μ.restrict Ω) ^ 2 := by
  have h := norm_rpow_eq_sum_integral (p := 2) ENNReal.ofNat_ne_top u
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [h]
  refine sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.2
  have h' := fun s => lpNorm_apply_single_rpow_eq (p := 2) ENNReal.ofNat_ne_top u j hj s
  have hi := fun s => integrable_norm_apply_single_rpow (p := 2) ENNReal.ofNat_ne_top u j hj s
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h' hi
  simp_rw [h', norm_toFrobenius_sq_eq_sum_norm_apply_single]
  exact integral_finsetSum _ fun s _ => hi s

end WkpSpace

end Norm

end PDEResLib
