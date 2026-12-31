import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkp
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Frobenius

/-!
# Weak partial derivatives on `ℝⁿ` and multi-indices

The `ℝⁿ` coordinate interface of the Sobolev core: for `E = EuclideanSpace ℝ (Fin n)`, any
measure `μ`, any open `Ω` and any Banach space `F`, the weak partial derivative `∂ᵢ` is the weak
derivative along `e_i = EuclideanSpace.single i 1`, and `∂^α u` is the weak differential
`D^{|α|} u` evaluated at a tuple of basis vectors with multi-index `α`. No second notion of weak
derivative is introduced. The textbook definition of `W^{k,p}(Ω)` (all weak `∂^α u`, `|α| ≤ k`,
exist and lie in `Lᵖ(Ω)`) is a theorem about `MemWkp`.

## Main definitions

* `PDEResLib.multiIndexOf s`: the multi-index `α : Fin n → ℕ` of a tuple of directions
  `s : Fin j → Fin n` (`α i` counts the occurrences of `i` in `s`; `|α| = j`).
* `PDEResLib.multiIndexTuple α`: the canonical tuple of directions with multi-index `α`, the
  sorted tuple `(0, …, 0, 1, …, 1, …)` listing each direction `i` exactly `α i` times.
* `PDEResLib.weakPartialDeriv μ Ω α u`: the weak partial derivative
  `∂^α u = D^{|α|} u (e_{s 0}, …, e_{s (|α| - 1)})`, `s = multiIndexTuple α`.
* `PDEResLib.weakPartialDerivSingle μ Ω i u`: the first-order weak partial derivative
  `∂ᵢu = ∂^{eᵢ} u`.

## Main results

* **Evans' definition of `∂^α u`**: `MemWkp.setIntegral_iteratedFDeriv_smul_eq_weakPartialDeriv`
  (`∫_Ω ∂^α φ • u = (-1)^{|α|} ∫_Ω φ • ∂^α u` for every test function `φ`, `|α| ≤ k`).
* First order: `MemWkp.weakPartialDeriv_single_ae_eq`, `MemWkp.weakPartialDerivSingle_ae_eq`
  (`∂ᵢu = Du eᵢ` a.e.), `multiIndexOf_fin_one`, and the pointwise bounds
  `ContinuousLinearMap.norm_le_sum_norm_single`, `norm_le_sum_norm_apply_single_fin_one`
  (`‖A‖ ≤ Σᵢ ‖A eᵢ‖`).
* **Iterated partial derivatives**: `HasWeakFTaylorSeriesUpTo.hasWeakLineDeriv_apply_single`
  (`D^{j+1} u (e_i, e_s) = ∂ᵢ [D^j u (e_s)]` weakly) and
  `HasWeakFTaylorSeriesUpTo.ae_eq_apply_single_of_partials` (any family of iterated weak partial
  derivatives `∂_{s 0} ⋯ ∂_{s (j-1)} u` agrees a.e. with `D^j u (e_s)`);
  `HasWeakFTaylorSeriesUpTo.ae_apply_single_eq_of_multiIndexOf_eq` (only the multi-index of `s`
  matters).
* **The textbook definition of `W^{k,p}` as a theorem** (`n ≥ 1`):
  `memWkp_iff_exists_partials` (ordered tuples of directions),
  `memWkp_iff_exists_multiIndex` (multi-indices: `∂ᵢ ∂^α u = ∂^{α + eᵢ} u` weakly and
  `∂^α u ∈ Lᵖ(Ω)` for `|α| ≤ k`), and `memWkp_iff_weakPartialDeriv` (the same for
  `weakPartialDeriv μ Ω α u`). Properties: `MemWkp.weakPartialDeriv_ae_eq`,
  `MemWkp.hasWeakLineDeriv_weakPartialDeriv`, `MemWkp.memLp_weakPartialDeriv`,
  `weakPartialDeriv_zero`.
* Combinatorics: `card_multiIndexOf_eq` (`#{s | multiIndexOf s = α} = |α|!/α!`) and
  `sum_comp_multiIndexOf` (`Σ_s f (α(s)) = Σ_{|α| = j} (j!/α!) f α`).

## Implementation notes

* **Multi-indices** are functions `α : Fin n → ℕ` with `|α| = ∑ i, α i`. Mathlib's multinomial
  API is stated for functions (`Nat.multinomial`, `Finset.piAntidiag`,
  `Finset.sum_pow_eq_sum_piAntidiag`), and `Fin n →₀ ℕ` would only add coercions. The
  multi-indices of order `j` are `Finset.piAntidiag Finset.univ j`.
* **Ordered tuples first.** The core differential is evaluated on ordered tuples
  `s : Fin j → Fin n`, with `D^{j+1} u (e_i, e_s) = ∂ᵢ [D^j u (e_s)]` (the new direction is the
  first argument, as for `iteratedFDeriv`). Multi-indices enter through the symmetry of the weak
  differentials (`MemWkp.ae_weakIteratedFDeriv_apply_comp_perm`, in `Sobolev/Basic/MemWkp.lean`).
* `weakPartialDeriv` uses the canonical tuple `multiIndexTuple α`; by symmetry every tuple with
  multi-index `α` gives the same function a.e. on `Ω` (`MemWkp.weakPartialDeriv_ae_eq`).
* The textbook characterizations assume `n ≥ 1` (`[NeZero n]`): for `n = 0` there are no
  directions, and they would not force the local integrability of `u` that `W^{k,p}`, `k ≥ 1`,
  contains.

## Sobolev spaces on `ℝⁿ` in coordinates

The Sobolev core (`Sobolev/Basic/Defs.lean`, ...) is coordinate-free: `f ∈ W^{k,p}(Ω; F)` asks for
multilinear weak differentials `D^j f : E → E [×j]→L[ℝ] F`, measured pointwise in the Frobenius
norm. Papers on `ℝⁿ` write `∂ᵢu`, `∂^α u` and `Σ_{|α| ≤ k} ‖∂^α u‖_{Lᵖ}`. The files of
`Sobolev/Basic/Euclidean/` state that textbook view as theorems about the core definitions, for
`E = EuclideanSpace ℝ (Fin n)`, any measure, any open set and any Banach space of values. They
introduce no second notion of weak derivative.

* `Sobolev/Basic/Euclidean/PartialDeriv.lean` (this file): symmetry of weak differentials,
  multi-indices (`multiIndexOf`, `card_multiIndexOf_eq`), the weak partial derivatives
  `weakPartialDeriv`, and the textbook definition of `W^{k,p}` as a theorem
  (`memWkp_iff_exists_partials`, `memWkp_iff_exists_multiIndex`, `memWkp_iff_weakPartialDeriv`).
* `Sobolev/Basic/Euclidean/Norm.lean`: the Frobenius norm in coordinates, the identity
  `‖u‖²_{H^k} = Σ_{|α| ≤ k} (|α|!/α!) ‖∂^α u‖²_{L²}`, and the equivalence of the `W^{k,p}` norm with
  `(Σ_{|α| ≤ k} ‖∂^α u‖ₚᵖ)^{1/p}` for `1 ≤ p < ∞` with explicit constants.
* `Sobolev/Basic/Euclidean/PartialDerivNorm.lean`: `‖∂^α u‖_{Lᵖ(Ω)} ≤ ‖u‖_{W^{k,p}(Ω)}` for
  `|α| ≤ k` and every `1 ≤ p ≤ ∞`.
* `Sobolev/Basic/Euclidean/Distributional.lean`: the converse of Evans' identities, the
  distributional characterization of `W^{k,p}(Ω)` by weak partial derivatives `∂^α u ∈ Lᵖ(Ω)`.
-/

open MeasureTheory TopologicalSpace Filter Distributions Finset
open scoped ENNReal LineDeriv RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {k j : ℕ}

/-! ### Multi-indices -/

section MultiIndex

variable {n : ℕ}

/-- The **multi-index** `α : Fin n → ℕ` of a tuple of directions `s : Fin j → Fin n`: `α i` is the
number of occurrences of `i` in `s`, so that `∂_{s 0} ⋯ ∂_{s (j-1)} = ∂^α`. -/
def multiIndexOf (s : Fin j → Fin n) : Fin n → ℕ := fun i ↦ #{m | s m = i}

/-- `(multiIndexOf s) i = #{m | s m = i}`. -/
theorem multiIndexOf_apply (s : Fin j → Fin n) (i : Fin n) :
    multiIndexOf s i = #{m | s m = i} :=
  rfl

/-- The empty tuple has multi-index `0`. -/
@[simp]
theorem multiIndexOf_of_fin_zero (s : Fin 0 → Fin n) : multiIndexOf s = 0 := by
  funext i; simp [multiIndexOf]

/-- Adding a direction `i` in front adds `eᵢ` to the multi-index. -/
theorem multiIndexOf_cons (i : Fin n) (s : Fin j → Fin n) :
    multiIndexOf (Fin.cons i s : Fin (j + 1) → Fin n) = multiIndexOf s + Pi.single i 1 := by
  funext i'
  simp only [multiIndexOf, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Pi.add_apply, Pi.single_apply]
  split_ifs <;> simp_all [add_comm]

/-- The tuple `(i)` of one direction has multi-index `eᵢ`. -/
theorem multiIndexOf_fin_one (i : Fin n) : multiIndexOf (fun _ : Fin 1 ↦ i) = Pi.single i 1 := by
  have : (fun _ : Fin 1 ↦ i) = Fin.cons i (Fin.elim0 : Fin 0 → Fin n) := by
    funext m
    rw [Subsingleton.elim m 0, Fin.cons_zero]
  rw [this, multiIndexOf_cons, multiIndexOf_of_fin_zero, zero_add]

/-- The order of the multi-index of a `j`-tuple is `j`. -/
theorem sum_multiIndexOf (s : Fin j → Fin n) : ∑ i, multiIndexOf s i = j := by
  simpa [multiIndexOf] using (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := s)
    fun m _ ↦ mem_univ (s m)).symm

/-- Lowering and raising the `i`-th entry of a multi-index gives it back when `α i ≠ 0`. -/
private theorem sub_single_add_single {α : Fin n → ℕ} {i : Fin n} (hi : α i ≠ 0) :
    α - Pi.single i 1 + Pi.single i 1 = α := by
  funext i'
  by_cases h : i' = i
  · subst h; simp; omega
  · simp [h]

/-- Lowering a nonzero entry of a multi-index lowers its order by one. -/
private theorem sum_sub_single_add_one {α : Fin n → ℕ} {i : Fin n} (hi : α i ≠ 0) :
    ∑ m, (α - Pi.single i 1 : Fin n → ℕ) m + 1 = ∑ m, α m := by
  conv_rhs => rw [← sub_single_add_single hi]
  simp [sum_add_distrib]

omit [CompleteSpace F] in
/-- The multi-index of `l.get` (up to a reindexing of `Fin`) counts the occurrences in `l`. -/
private theorem multiIndexOf_get_cast (l : List (Fin n)) (h : j = l.length) (i : Fin n) :
    multiIndexOf (fun m : Fin j ↦ l.get (Fin.cast h m)) i = l.count i := by
  subst h
  conv_rhs => rw [← Multiset.coe_count, ← List.ofFn_get l, ← Fin.univ_val_map, Multiset.count_map]
  simp only [multiIndexOf, Fin.cast_eq_self, Finset.card, Finset.filter_val, eq_comm]

/-- The **canonical tuple of directions** with multi-index `α`: the sorted tuple
`(0, …, 0, 1, …, 1, …, n - 1, …, n - 1)` that lists each direction `i` exactly `α i` times. -/
def multiIndexTuple (α : Fin n → ℕ) : Fin (∑ i, α i) → Fin n :=
  fun m ↦ ((List.finRange n).flatMap fun i ↦ List.replicate (α i) i).get
    (Fin.cast (by simp [List.length_flatMap, Fin.sum_univ_def]) m)

/-- The canonical tuple `multiIndexTuple α` has multi-index `α`. -/
@[simp]
theorem multiIndexOf_multiIndexTuple (α : Fin n → ℕ) : multiIndexOf (multiIndexTuple α) = α := by
  funext i
  refine (multiIndexOf_get_cast _ _ i).trans ?_
  simp [List.count_flatMap, List.count_replicate, ← Fin.sum_univ_def]

/-- Every multi-index is the multi-index of a tuple. -/
theorem exists_multiIndexOf_eq (α : Fin n → ℕ) :
    ∃ s : Fin (∑ i, α i) → Fin n, multiIndexOf s = α :=
  ⟨multiIndexTuple α, multiIndexOf_multiIndexTuple α⟩

/-- Two tuples with the same multi-index differ by a permutation. -/
theorem exists_perm_of_multiIndexOf_eq {s t : Fin j → Fin n}
    (h : multiIndexOf s = multiIndexOf t) : ∃ σ : Equiv.Perm (Fin j), t = s ∘ σ := by
  have e : ∀ c, {a // t a = c} ≃ {b // s b = c} := fun c ↦
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact (congrFun h c).symm)
  exact ⟨Equiv.ofFiberEquiv e, funext fun a ↦ (Equiv.ofFiberEquiv_map e a).symm⟩

/-- Pascal's rule for multinomial coefficients:
`|α|!/α! = Σ_{i, αᵢ ≠ 0} (|α| - 1)!/(α - eᵢ)!`. -/
private theorem multinomial_eq_sum (α : Fin n → ℕ) (hα : ∑ i, α i = j + 1) :
    Nat.multinomial univ α =
      ∑ i, if α i = 0 then 0 else Nat.multinomial univ (α - Pi.single i 1) := by
  classical
  set P : (Fin n → ℕ) → ℕ := fun β ↦ ∏ i, (β i).factorial
  have hspec : ∀ β, P β * Nat.multinomial univ β = (∑ i, β i).factorial := fun β ↦
    Nat.multinomial_spec _ _
  have hPi : ∀ i, α i ≠ 0 → P α = α i * P (α - Pi.single i 1) := by
    intro i hi
    simp only [P]
    rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i, ← mul_assoc]
    congr 1
    · simp [Nat.mul_factorial_pred hi]
    · refine prod_congr rfl fun m hm ↦ ?_
      rw [mem_compl, mem_singleton] at hm
      simp [hm]
  have hP : 0 < P α := prod_pos fun i _ ↦ Nat.factorial_pos (α i)
  refine Nat.eq_of_mul_eq_mul_left hP ?_
  rw [hspec, hα, mul_sum]
  calc (j + 1).factorial = ∑ i, α i * j.factorial := by
        rw [← sum_mul, hα, Nat.factorial_succ]
    _ = _ := by
        refine sum_congr rfl fun i _ ↦ ?_
        split_ifs with hi
        · simp [hi]
        · have := sum_sub_single_add_one hi
          rw [hPi i hi, mul_assoc, hspec,
            show ∑ m, (α - Pi.single i 1 : Fin n → ℕ) m = j by omega]

/-- The number of tuples `s : Fin j → Fin n` with multi-index `α` (`|α| = j`) is the multinomial
coefficient `j!/α!`. -/
theorem card_multiIndexOf_eq (α : Fin n → ℕ) (hα : ∑ i, α i = j) :
    #{s : Fin j → Fin n | multiIndexOf s = α} = Nat.multinomial univ α := by
  classical
  induction j generalizing α with
  | zero =>
    obtain rfl : α = 0 := funext fun i ↦ sum_eq_zero_iff.1 hα i (mem_univ i)
    have h1 := Nat.multinomial_spec (univ : Finset (Fin n)) (0 : Fin n → ℕ)
    simp only [Pi.zero_apply, Nat.factorial_zero, prod_const_one, one_mul, sum_const_zero] at h1
    rw [h1, filter_true_of_mem fun s _ ↦ multiIndexOf_of_fin_zero s]
    simp
  | succ j ih =>
    rw [multinomial_eq_sum α hα, card_filter,
      ← (Fin.consEquiv fun _ : Fin (j + 1) ↦ Fin n).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [show ∀ y : Fin j → Fin n, (Fin.consEquiv fun _ : Fin (j + 1) ↦ Fin n) (i, y) =
      Fin.cons i y from fun y ↦ rfl, multiIndexOf_cons]
    split_ifs with hi
    · refine sum_eq_zero fun t _ ↦ ite_eq_right fun h ↦ ?_
      have := congrFun h i
      simp [hi] at this
    · have := sum_sub_single_add_one hi
      rw [← ih _ (by omega), card_filter]
      refine sum_congr rfl fun t _ ↦ ?_
      congr 1
      refine propext ⟨fun h ↦ ?_, fun h ↦ by rw [h, sub_single_add_single hi]⟩
      rw [← h]
      funext m
      simp

/-- Sums over `j`-tuples of a function of the multi-index: `Σ_s f (α(s)) = Σ_{|α| = j} (j!/α!) f α`.
-/
theorem sum_comp_multiIndexOf (f : (Fin n → ℕ) → ℝ) :
    ∑ s : Fin j → Fin n, f (multiIndexOf s) =
      ∑ α ∈ piAntidiag univ j, (Nat.multinomial univ α : ℝ) * f α := by
  classical
  rw [← sum_fiberwise_of_maps_to' (t := piAntidiag univ j) (g := multiIndexOf)
    (fun s _ ↦ mem_piAntidiag.2 ⟨sum_multiIndexOf s, fun i _ ↦ mem_univ i⟩) f]
  refine sum_congr rfl fun α hα ↦ ?_
  rw [sum_const, nsmul_eq_mul, card_multiIndexOf_eq α (mem_piAntidiag.1 hα).1]

end MultiIndex

/-! ### Operator norms in coordinates -/

section Pointwise

omit [CompleteSpace F]

variable {n : ℕ}

/-- `‖A‖ ≤ Σᵢ ‖A eᵢ‖` for a continuous linear map `A` on `ℝⁿ`. -/
theorem _root_.ContinuousLinearMap.norm_le_sum_norm_single
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] F) : ‖A‖ ≤ ∑ i, ‖A (EuclideanSpace.single i 1)‖ := by
  refine A.opNorm_le_bound (sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
  calc ‖A v‖ = ‖∑ i, v i • A (EuclideanSpace.single i 1)‖ := by
        conv_lhs => rw [hv]
        simp only [map_sum, map_smul]
    _ ≤ ∑ i, ‖v i • A (EuclideanSpace.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖A (EuclideanSpace.single i 1)‖ * ‖v‖ := sum_le_sum fun i _ ↦ by
        rw [norm_smul, mul_comm]
        gcongr
        exact PiLp.norm_apply_le v i
    _ = (∑ i, ‖A (EuclideanSpace.single i 1)‖) * ‖v‖ := (sum_mul _ _ _).symm

/-- `‖A‖ ≤ Σᵢ ‖A eᵢ‖` for a `1`-multilinear map `A` on `ℝⁿ`. -/
theorem norm_le_sum_norm_apply_single_fin_one (A : EuclideanSpace ℝ (Fin n) [×1]→L[ℝ] F) :
    ‖A‖ ≤ ∑ i, ‖A fun _ ↦ EuclideanSpace.single i 1‖ := by
  rw [← LinearIsometryEquiv.norm_map (continuousMultilinearCurryFin1 ℝ _ F) A]
  refine (ContinuousLinearMap.norm_le_sum_norm_single _).trans (le_of_eq ?_)
  refine sum_congr rfl fun i _ ↦ ?_
  rw [continuousMultilinearCurryFin1_apply]
  congr 2

end Pointwise

/-! ### Weak partial derivatives on `ℝⁿ` -/

section Partial

variable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {p : ℝ≥0∞} {u : EuclideanSpace ℝ (Fin n) → F}
  {D : (j : ℕ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [×j]→L[ℝ] F}

/-- `fun m ↦ EuclideanSpace.single ((Fin.cons i s : Fin (j + 1) → Fin n) m) (1 : ℝ)` equals
`Fin.cons (EuclideanSpace.single i (1 : ℝ)) fun m ↦ EuclideanSpace.single (s m) (1 : ℝ)`. -/
private theorem single_comp_cons (i : Fin n) (s : Fin j → Fin n) :
    (fun m ↦ EuclideanSpace.single ((Fin.cons i s : Fin (j + 1) → Fin n) m) (1 : ℝ)) =
      Fin.cons (EuclideanSpace.single i (1 : ℝ)) fun m ↦ EuclideanSpace.single (s m) (1 : ℝ) :=
  Fin.comp_cons (fun i ↦ EuclideanSpace.single i (1 : ℝ)) i s

/-- **Partial derivatives**: `D^{j+1} u (e_i, e_{s 0}, …) = ∂ᵢ [D^j u (e_{s 0}, …)]` weakly. -/
theorem HasWeakFTaylorSeriesUpTo.hasWeakLineDeriv_apply_single
    (h : HasWeakFTaylorSeriesUpTo μ Ω k u D) (hj : j < k) (i : Fin n) (s : Fin j → Fin n) :
    HasWeakLineDeriv μ Ω (fun x ↦ D j x fun m ↦ EuclideanSpace.single (s m) 1)
      (EuclideanSpace.single i 1)
      (fun x ↦ D (j + 1) x fun m ↦
        EuclideanSpace.single ((Fin.cons i s : Fin (j + 1) → Fin n) m) 1) := by
  rw [single_comp_cons]
  exact h.hasWeakLineDeriv_apply hj _ _

/-- **Partial derivatives** of a Sobolev function: `D^{j+1} u (e_i, e_s) = ∂ᵢ [D^j u (e_s)]`
weakly, for `j < k`. -/
theorem MemWkp.hasWeakLineDeriv_weakIteratedFDeriv_apply_single (h : MemWkp μ Ω p k u)
    (hj : j < k) (i : Fin n) (s : Fin j → Fin n) :
    HasWeakLineDeriv μ Ω (fun x ↦ weakIteratedFDeriv μ Ω j u x fun m ↦
      EuclideanSpace.single (s m) 1) (EuclideanSpace.single i 1)
      (fun x ↦ weakIteratedFDeriv μ Ω (j + 1) u x fun m ↦
        EuclideanSpace.single ((Fin.cons i s : Fin (j + 1) → Fin n) m) 1) :=
  h.hasWeakFTaylorSeriesUpTo.hasWeakLineDeriv_apply_single hj i s

/-- **Iterated weak partial derivatives**: if `g j s` (`s : Fin j → Fin n`) are iterated weak
partial derivatives of `u`, `g 0 = u` and `g (j + 1) (i, s) = ∂ᵢ (g j s)`, so that
`g j s = ∂_{s 0} ⋯ ∂_{s (j-1)} u`, then `g j s = D^j u (e_{s 0}, …, e_{s (j-1)})` a.e. on `Ω`. -/
theorem HasWeakFTaylorSeriesUpTo.ae_eq_apply_single_of_partials
    (h : HasWeakFTaylorSeriesUpTo μ Ω k u D)
    {g : (j : ℕ) → (Fin j → Fin n) → EuclideanSpace ℝ (Fin n) → F} (hg₀ : ∀ s, g 0 s = u)
    (hg : ∀ j < k, ∀ i s, HasWeakLineDeriv μ Ω (g j s) (EuclideanSpace.single i 1)
      (g (j + 1) (Fin.cons i s)))
    (hj : j ≤ k) (s : Fin j → Fin n) :
    g j s =ᵐ[μ.restrict Ω] fun x ↦ D j x fun m ↦ EuclideanSpace.single (s m) 1 := by
  induction j with
  | zero =>
    refine Eventually.of_forall fun x ↦ ?_
    rw [hg₀]
    change u x = D 0 x _
    rw [h.1 x]
    simp
  | succ j ih =>
    rw [← Fin.cons_self_tail s]
    exact ((hg j (by omega) (s 0) (Fin.tail s)).congr_ae (ih (by omega) (Fin.tail s))
      EventuallyEq.rfl).ae_eq (h.hasWeakLineDeriv_apply_single (by omega) (s 0) (Fin.tail s))

/-- **Symmetry in coordinates**: `D^j u (e_s) = D^j u (e_t)` whenever `s` and `t` have the same
multi-index, simultaneously for all `s, t`, a.e. on `Ω`. -/
theorem HasWeakFTaylorSeriesUpTo.ae_apply_single_eq_of_multiIndexOf_eq
    (h : HasWeakFTaylorSeriesUpTo μ Ω k u D) (hj : j ≤ k) :
    ∀ᵐ x ∂μ.restrict Ω, ∀ s t : Fin j → Fin n, multiIndexOf s = multiIndexOf t →
      (D j x fun m ↦ EuclideanSpace.single (s m) 1) =
        D j x fun m ↦ EuclideanSpace.single (t m) 1 := by
  filter_upwards [h.ae_apply_comp_perm hj] with x hx s t hst
  obtain ⟨σ, rfl⟩ := exists_perm_of_multiIndexOf_eq hst
  exact (hx σ _).symm

variable (μ Ω) in
/-- The **weak partial derivative** `∂^α u = D^{|α|} u (e_{s 0}, …, e_{s (|α|-1)})`, where `s` is
a tuple of directions with multi-index `α` (`multiIndexTuple α`). For `u ∈ W^{k,p}(Ω)` and
`|α| ≤ k`, any other such tuple gives the same function a.e. on `Ω`
(`MemWkp.weakPartialDeriv_ae_eq`). -/
def weakPartialDeriv (α : Fin n → ℕ) (u : EuclideanSpace ℝ (Fin n) → F) :
    EuclideanSpace ℝ (Fin n) → F :=
  fun x ↦ weakIteratedFDeriv μ Ω (∑ i, α i) u x fun m ↦
    EuclideanSpace.single (multiIndexTuple α m) 1

/-- `∂^0 u = u`. -/
@[simp]
theorem weakPartialDeriv_zero : weakPartialDeriv μ Ω (0 : Fin n → ℕ) u = u := by
  have key : ∀ j (_ : j = 0) (v : Fin j → EuclideanSpace ℝ (Fin n)) x,
      weakIteratedFDeriv μ Ω j u x v = u x := by
    rintro j rfl v x
    simp
  funext x
  exact key _ (by simp) _ x

/-- For `u ∈ W^{k,p}(Ω)` and a tuple `s` of `j ≤ k` directions with multi-index `α`,
`∂^α u = D^j u (e_{s 0}, …, e_{s (j-1)})` a.e. on `Ω`. -/
theorem MemWkp.weakPartialDeriv_ae_eq (h : MemWkp μ Ω p k u) {α : Fin n → ℕ} (s : Fin j → Fin n)
    (hs : multiIndexOf s = α) (hj : j ≤ k) :
    weakPartialDeriv μ Ω α u =ᵐ[μ.restrict Ω]
      fun x ↦ weakIteratedFDeriv μ Ω j u x fun m ↦ EuclideanSpace.single (s m) 1 := by
  subst hs
  have key : ∀ {j₁ j₂ : ℕ} (_ : j₁ = j₂) (s₁ : Fin j₁ → Fin n) (s₂ : Fin j₂ → Fin n),
      j₂ ≤ k → multiIndexOf s₁ = multiIndexOf s₂ →
      (fun x ↦ weakIteratedFDeriv μ Ω j₁ u x fun m ↦ EuclideanSpace.single (s₁ m) 1) =ᵐ[
        μ.restrict Ω] fun x ↦ weakIteratedFDeriv μ Ω j₂ u x fun m ↦
          EuclideanSpace.single (s₂ m) 1 := by
    rintro j₁ j₂ rfl s₁ s₂ hk hs
    filter_upwards [h.hasWeakFTaylorSeriesUpTo.ae_apply_single_eq_of_multiIndexOf_eq hk]
      with x hx
    exact hx s₁ s₂ hs
  exact key (sum_multiIndexOf s) _ s hj (multiIndexOf_multiIndexTuple _)

/-- `∂ᵢ ∂^α u = ∂^{α + eᵢ} u` weakly, for `u ∈ W^{k,p}(Ω)` and `|α| < k`. -/
theorem MemWkp.hasWeakLineDeriv_weakPartialDeriv (h : MemWkp μ Ω p k u) {α : Fin n → ℕ}
    (hα : ∑ i, α i < k) (i : Fin n) :
    HasWeakLineDeriv μ Ω (weakPartialDeriv μ Ω α u) (EuclideanSpace.single i 1)
      (weakPartialDeriv μ Ω (α + Pi.single i 1) u) :=
  (h.hasWeakLineDeriv_weakIteratedFDeriv_apply_single hα i (multiIndexTuple α)).congr_ae
    EventuallyEq.rfl (h.weakPartialDeriv_ae_eq _
      (by rw [multiIndexOf_cons, multiIndexOf_multiIndexTuple]) hα).symm

/-- `∂^α u ∈ Lᵖ(Ω)` for `u ∈ W^{k,p}(Ω)` and `|α| ≤ k`. -/
theorem MemWkp.memLp_weakPartialDeriv (h : MemWkp μ Ω p k u) {α : Fin n → ℕ}
    (hα : ∑ i, α i ≤ k) : MemLp (weakPartialDeriv μ Ω α u) p (μ.restrict Ω) :=
  memLp_apply_const (h.memLp_weakIteratedFDeriv hα) _

/-- **Evans' definition of the weak partial derivatives**: for `u ∈ W^{k,p}(Ω)` and `|α| ≤ k`,
`∫_Ω ∂^α φ • u = (-1)^{|α|} ∫_Ω φ • ∂^α u` for every test function `φ`, where
`∂^α φ = D^{|α|} φ (e_{s 0}, …, e_{s (|α|-1)})`, `s = multiIndexTuple α`, is the classical
iterated partial derivative of `φ`. -/
theorem MemWkp.setIntegral_iteratedFDeriv_smul_eq_weakPartialDeriv (h : MemWkp μ Ω p k u)
    {α : Fin n → ℕ} (hα : ∑ i, α i ≤ k) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in Ω, iteratedFDeriv ℝ (∑ i, α i) φ x
        (fun m ↦ EuclideanSpace.single (multiIndexTuple α m) 1) • u x ∂μ =
      (-1 : ℝ) ^ (∑ i, α i) • ∫ x in Ω, φ x • weakPartialDeriv μ Ω α u x ∂μ :=
  h.setIntegral_iteratedFDeriv_smul_eq hα φ _

/-- The weak partial derivative `∂ᵢu` is the weak differential applied to `eᵢ`, a.e. on `Ω`. -/
theorem MemWkp.weakPartialDeriv_single_ae_eq (hu : MemWkp μ Ω p k u) (hk : 1 ≤ k) (i : Fin n) :
    weakPartialDeriv μ Ω (Pi.single i 1) u =ᵐ[μ.restrict Ω]
      fun x ↦ weakIteratedFDeriv μ Ω 1 u x fun _ ↦ EuclideanSpace.single i 1 :=
  hu.weakPartialDeriv_ae_eq _ (multiIndexOf_fin_one i) hk

variable (μ Ω) in
/-- The first-order **weak partial derivative** `∂ᵢu = ∂^{eᵢ} u` along the `i`-th coordinate
direction, that is `weakPartialDeriv μ Ω (Pi.single i 1) u`. For `u ∈ W^{k,p}(Ω)`, `k ≥ 1`, it is
`Du eᵢ` a.e. on `Ω` (`MemWkp.weakPartialDerivSingle_ae_eq`). -/
abbrev weakPartialDerivSingle (i : Fin n) (u : EuclideanSpace ℝ (Fin n) → F) :
    EuclideanSpace ℝ (Fin n) → F :=
  weakPartialDeriv μ Ω (Pi.single i 1) u

/-- `∂ᵢu = Du eᵢ` a.e. on `Ω` for `u ∈ W^{k,p}(Ω)`, `k ≥ 1`, with the weak differential
`Du = weakFDeriv μ Ω u`. -/
theorem MemWkp.weakPartialDerivSingle_ae_eq (hu : MemWkp μ Ω p k u) (hk : 1 ≤ k) (i : Fin n) :
    weakPartialDerivSingle μ Ω i u =ᵐ[μ.restrict Ω]
      fun x ↦ weakFDeriv μ Ω u x (EuclideanSpace.single i 1) :=
  (hu.weakPartialDeriv_single_ae_eq hk i).mono fun x hx ↦ by simpa only [weakFDeriv_apply] using hx

/-! #### The textbook definition of `W^{k,p}` -/

/-- The product of coordinates `v ↦ Π_m (v m)_{s m}`. -/
private def coordProd (s : Fin j → Fin n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin j) ℝ).compContinuousLinearMap
    fun m ↦ EuclideanSpace.proj (s m)

/-- `coordProd s (fun m ↦ EuclideanSpace.single (t m) (1 : ℝ))` equals `if s = t then 1 else 0`.
-/
private theorem coordProd_apply_single (s t : Fin j → Fin n) :
    coordProd s (fun m ↦ EuclideanSpace.single (t m) (1 : ℝ)) = if s = t then 1 else 0 := by
  simp only [coordProd, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]
  simp [PiLp.single_apply, Fintype.prod_boole, funext_iff]

/-- The multilinear map with values `c t` on the tuples `(e_{t 0}, …, e_{t (j-1)})`. -/
private def ofSingleValues (c : (Fin j → Fin n) → F) :
    EuclideanSpace ℝ (Fin n) [×j]→L[ℝ] F :=
  ∑ s, ContinuousMultilinearMap.smulRightL ℝ _ F (coordProd s) (c s)

omit [CompleteSpace F] in
/-- `ofSingleValues c (fun m ↦ EuclideanSpace.single (t m) 1)` equals `c t`. -/
private theorem ofSingleValues_apply_single (c : (Fin j → Fin n) → F) (t : Fin j → Fin n) :
    ofSingleValues c (fun m ↦ EuclideanSpace.single (t m) 1) = c t := by
  simp [ofSingleValues, coordProd_apply_single]

/-- A weak differential given through a linear isometry equivalence `L`, tested on the
coordinate directions. (Stated for general `G₁`, `G₂`, since elaborating it for spaces of
multilinear maps triggers an expensive unification of the two topologies on `E →L[ℝ] G₁`.) -/
private theorem hasWeakFDeriv_of_linearIsometryEquiv_single {G₁ G₂ : Type*}
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [CompleteSpace G₁] [NormedAddCommGroup G₂]
    [NormedSpace ℝ G₂] (L : G₂ ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] G₁))
    {g : EuclideanSpace ℝ (Fin n) → G₁} {h : EuclideanSpace ℝ (Fin n) → G₂}
    (hg : LocallyIntegrableOn g Ω μ) (hh : LocallyIntegrableOn h Ω μ)
    (H : ∀ i, HasWeakLineDeriv μ Ω g (EuclideanSpace.single i 1)
      (fun x ↦ L (h x) (EuclideanSpace.single i 1))) :
    HasWeakFDeriv μ Ω g (fun x ↦ L (h x)) := by
  rw [hasWeakFDeriv_iff_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  refine ⟨hg, (L : G₂ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] G₁).locallyIntegrableOn_comp hh,
    fun i ↦ ?_⟩
  simpa using H i

/-- **The textbook definition of `W^{k,p}(Ω)`, with ordered tuples of directions**: `u ∈ W^{k,p}`
iff there are iterated weak partial derivatives `g j s = ∂_{s 0} ⋯ ∂_{s (j-1)} u`
(`s : Fin j → Fin n`, `j ≤ k`), i.e. `g 0 = u` and `g (j + 1) (i, s) = ∂ᵢ (g j s)` weakly, all
in `Lᵖ(Ω)`. They are then `D^j u (e_s)` (`HasWeakFTaylorSeriesUpTo.ae_eq_apply_single_of_partials`).
-/
theorem memWkp_iff_exists_partials [NeZero n] :
    MemWkp μ Ω p k u ↔ ∃ g : (j : ℕ) → (Fin j → Fin n) → EuclideanSpace ℝ (Fin n) → F,
      (∀ s, g 0 s = u) ∧
      (∀ j < k, ∀ i s, HasWeakLineDeriv μ Ω (g j s) (EuclideanSpace.single i 1)
        (g (j + 1) (Fin.cons i s))) ∧
      ∀ j ≤ k, ∀ s, MemLp (g j s) p (μ.restrict Ω) := by
  constructor
  · intro h
    obtain ⟨D, hD, hp⟩ := h.exists_hasWeakFTaylorSeriesUpTo
    refine ⟨fun j s x ↦ D j x fun m ↦ EuclideanSpace.single (s m) 1, fun s ↦ ?_,
      fun j hj i s ↦ hD.hasWeakLineDeriv_apply_single hj i s,
      fun j hj s ↦ memLp_apply_const (hp j hj) _⟩
    funext x
    simp [hD.1 x]
  · rintro ⟨g, hg₀, hg, hp⟩
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let L : (j : ℕ) → (Fin j → Fin n) → F →L[ℝ] EuclideanSpace ℝ (Fin n) [×j]→L[ℝ] F :=
      fun j s ↦ ContinuousMultilinearMap.smulRightL ℝ _ F (coordProd s)
    -- the multilinear map with the prescribed values on tuples of basis vectors
    let D : (j : ℕ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [×j]→L[ℝ] F :=
      fun j x ↦ ofSingleValues fun s ↦ g j s x
    have hDs : ∀ j x (t : Fin j → Fin n), D j x (fun m ↦ EuclideanSpace.single (t m) 1) =
        g j t x := fun j x t ↦ ofSingleValues_apply_single _ t
    refine ⟨D, fun x ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · refine continuousMultilinearMap_ext_orthonormalBasis b fun s ↦ ?_
      simp only [b, EuclideanSpace.basisFun_apply, hDs, hg₀]
      simp
    · rw [show D j = fun x ↦ ∑ s, L j s (g j s x) from rfl]
      exact memLp_finsetSum (ε' := EuclideanSpace ℝ (Fin n) [×j]→L[ℝ] F) _
        fun s _ ↦ (L j s).comp_memLp' (hp j hj s)
    · have hsum : ∀ i, HasWeakLineDeriv μ Ω (D j) (EuclideanSpace.single i 1)
          (fun x ↦ ∑ s, L j s (g (j + 1) (Fin.cons i s) x)) := fun i ↦
        hasWeakLineDeriv_finset_sum _ fun s _ ↦ (hg j hj i s).continuousLinearMap_comp (L j s)
      have hloc : LocallyIntegrableOn (D (j + 1)) Ω μ := by
        rw [show D (j + 1) = fun x ↦ ∑ s, L (j + 1) s (g (j + 1) s x) from rfl]
        refine locallyIntegrableOn_finset_sum _ fun t _ ↦
          (L (j + 1) t).locallyIntegrableOn_comp ?_
        rw [← Fin.cons_self_tail t]
        exact (hg j hj (t 0) (Fin.tail t)).locallyIntegrableOn_deriv
      refine hasWeakFDeriv_of_linearIsometryEquiv_single _ (hsum 0).locallyIntegrableOn hloc
        fun i ↦ ?_
      convert hsum i using 1
      funext x
      refine continuousMultilinearMap_ext_orthonormalBasis b fun t ↦ ?_
      simp only [b, EuclideanSpace.basisFun_apply, continuousMultilinearCurryLeftEquiv_apply]
      rw [← single_comp_cons, hDs]
      exact (ofSingleValues_apply_single (fun s ↦ g (j + 1) (Fin.cons i s) x) t).symm

/-- **The textbook definition of `W^{k,p}(Ω)`, with multi-indices**: `u ∈ W^{k,p}` iff there are
functions `g α` (`α : Fin n → ℕ`) with `g 0 = u`, `∂ᵢ (g α) = g (α + eᵢ)` weakly for `|α| < k`, and
`g α ∈ Lᵖ(Ω)` for `|α| ≤ k`; that is, all weak partial derivatives `∂^α u`, `|α| ≤ k`, exist (as
iterated weak partial derivatives along the coordinate directions) and lie in `Lᵖ(Ω)`. -/
theorem memWkp_iff_exists_multiIndex [NeZero n] :
    MemWkp μ Ω p k u ↔ ∃ g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → F, g 0 = u ∧
      (∀ α : Fin n → ℕ, ∑ i, α i < k → ∀ i, HasWeakLineDeriv μ Ω (g α)
        (EuclideanSpace.single i 1) (g (α + Pi.single i 1))) ∧
      ∀ α : Fin n → ℕ, ∑ i, α i ≤ k → MemLp (g α) p (μ.restrict Ω) := by
  refine ⟨fun h ↦ ⟨fun α ↦ weakPartialDeriv μ Ω α u, weakPartialDeriv_zero,
    fun α hα i ↦ h.hasWeakLineDeriv_weakPartialDeriv hα i,
    fun α hα ↦ h.memLp_weakPartialDeriv hα⟩, fun ⟨g, hg₀, hg, hp⟩ ↦ ?_⟩
  refine memWkp_iff_exists_partials.2 ⟨fun j s ↦ g (multiIndexOf s), fun s ↦ by simpa using hg₀,
    fun j hj i s ↦ ?_, fun j hj s ↦ hp _ (by rwa [sum_multiIndexOf])⟩
  dsimp only
  rw [multiIndexOf_cons]
  exact hg _ (by rwa [sum_multiIndexOf]) i

/-- **The textbook definition of `W^{k,p}(Ω)` for the weak partial derivatives**: `u ∈ W^{k,p}`
iff `∂ᵢ ∂^α u = ∂^{α + eᵢ} u` weakly for `|α| < k` and `∂^α u ∈ Lᵖ(Ω)` for `|α| ≤ k`. -/
theorem memWkp_iff_weakPartialDeriv [NeZero n] :
    MemWkp μ Ω p k u ↔
      (∀ α : Fin n → ℕ, ∑ i, α i < k → ∀ i, HasWeakLineDeriv μ Ω (weakPartialDeriv μ Ω α u)
        (EuclideanSpace.single i 1) (weakPartialDeriv μ Ω (α + Pi.single i 1) u)) ∧
      ∀ α : Fin n → ℕ, ∑ i, α i ≤ k → MemLp (weakPartialDeriv μ Ω α u) p (μ.restrict Ω) :=
  ⟨fun h ↦ ⟨fun _ hα i ↦ h.hasWeakLineDeriv_weakPartialDeriv hα i,
    fun _ hα ↦ h.memLp_weakPartialDeriv hα⟩,
    fun ⟨h1, h2⟩ ↦ memWkp_iff_exists_multiIndex.2 ⟨_, weakPartialDeriv_zero, h1, h2⟩⟩

end Partial

end PDEResLib
