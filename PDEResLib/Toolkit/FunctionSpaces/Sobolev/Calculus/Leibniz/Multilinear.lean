import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-!
# The Leibniz multilinear map

The Leibniz formula for the `j`-th derivative of a product `ψ • f` of a scalar function and a
vector-valued function, in basis-free multilinear form:

`D^j (ψ • f) x (m) = Σ_{s ⊆ {0, …, j-1}} D^{|s|} ψ x (m|_s) • D^{j-|s|} f x (m|_{sᶜ})`,

where `m|_s : Fin |s| → E` lists the vectors `m i`, `i ∈ s`, in increasing order of `i`. Grouping
the subsets by cardinality gives the binomial form `Σ_i (j choose i) D^i ψ ⊗ D^{j-i} f` after
symmetrization. The subset form needs no symmetry, so it holds verbatim for weak derivatives
(which are only a.e. symmetric). This file is pure multilinear algebra.

## Main definitions

* `PDEResLib.leibniz j P Q : E [×j]→L[ℝ] F`: for families `P i : E [×i]→L[ℝ] ℝ` and
  `Q i : E [×i]→L[ℝ] F`, the sum over `s : Finset (Fin j)` of the products
  `m ↦ P |s| (m|_s) • Q |sᶜ| (m|_{sᶜ})`, built with Mathlib's `curryFinFinset`.

## Main results

* `PDEResLib.leibniz_apply`: the explicit formula above.
* `PDEResLib.norm_leibniz_le`: `‖leibniz j P Q‖ ≤ Σ_s ‖P |s|‖ ‖Q |sᶜ|‖`, and
  `PDEResLib.norm_leibniz_le_of_le`: `≤ M Σ_s ‖Q |sᶜ|‖` when `‖P i‖ ≤ M` for `i ≤ j`.
* `PDEResLib.leibniz_zero_apply`: `leibniz 0 P Q () = P 0 () • Q 0 ()`.
* `PDEResLib.leibniz_succ_apply_cons`: the **recursion** behind the Leibniz rule:
  `leibniz (j+1) P Q (v, m)` is the sum over `s ⊆ Fin j` of
  `P (|s|+1) (v, m|_s) • Q |sᶜ| (m|_{sᶜ}) + P |s| (m|_s) • Q (|sᶜ|+1) (v, m|_{sᶜ})`, i.e. the first
  vector is given to either factor.
* `PDEResLib.sum_finset_fin_succ`: a sum over the subsets of `Fin (j + 1)` splits according to
  whether they contain `0`.
-/

open Finset

noncomputable section

namespace PDEResLib

/-! ### Subsets of `Fin (j + 1)` -/

section Subsets

/-- The subsets of `Fin (j + 1)` are the images `s.map succ` and `insert 0 (s.map succ)` of the
subsets `s` of `Fin j`. -/
private def finsetFinSucc (j : ℕ) : Finset (Fin j) ⊕ Finset (Fin j) → Finset (Fin (j + 1))
  | Sum.inl s => s.map (Fin.succEmb j)
  | Sum.inr s => insert 0 (s.map (Fin.succEmb j))

/-- `(0 : Fin (j + 1))` lies outside `s.map (Fin.succEmb j)`. -/
private theorem zero_notMem_map_succ {j : ℕ} (s : Finset (Fin j)) :
    (0 : Fin (j + 1)) ∉ s.map (Fin.succEmb j) := by
  simp [Fin.succ_ne_zero]

/-- `univ.filter (fun i : Fin j => i.succ ∈ s.map (Fin.succEmb j))` equals `s`. -/
private theorem preimage_succ_map {j : ℕ} (s : Finset (Fin j)) :
    univ.filter (fun i : Fin j => i.succ ∈ s.map (Fin.succEmb j)) = s := by
  ext i
  simp

/-- `univ.filter (fun i : Fin j => i.succ ∈ insert 0 (s.map (Fin.succEmb j)))` equals `s`. -/
private theorem preimage_succ_insert {j : ℕ} (s : Finset (Fin j)) :
    univ.filter (fun i : Fin j => i.succ ∈ insert 0 (s.map (Fin.succEmb j))) = s := by
  ext i
  simp [Fin.succ_ne_zero]

/-- `finsetFinSucc j` is bijective. -/
private theorem finsetFinSucc_bijective (j : ℕ) : Function.Bijective (finsetFinSucc j) := by
  refine ⟨fun a b hab => ?_, fun t => ?_⟩
  · rcases a with s | s <;> rcases b with s' | s' <;> simp only [finsetFinSucc] at hab
    · rw [← preimage_succ_map s, hab, preimage_succ_map]
    · exact absurd (hab ▸ mem_insert_self 0 _) (zero_notMem_map_succ s)
    · exact absurd (hab ▸ mem_insert_self 0 _) (zero_notMem_map_succ s')
    · rw [← preimage_succ_insert s, hab, preimage_succ_insert]
  · set s := univ.filter (fun i : Fin j => i.succ ∈ t)
    have hs : ∀ i : Fin j, i.succ ∈ s.map (Fin.succEmb j) ↔ i.succ ∈ t := fun i => by simp [s]
    by_cases h0 : (0 : Fin (j + 1)) ∈ t
    · refine ⟨Sum.inr s, ?_⟩
      ext i
      cases i using Fin.cases with
      | zero => simp [finsetFinSucc, h0]
      | succ i => simp only [finsetFinSucc, mem_insert, Fin.succ_ne_zero, false_or, hs]
    · refine ⟨Sum.inl s, ?_⟩
      ext i
      cases i using Fin.cases with
      | zero => simp [finsetFinSucc, h0]
      | succ i => simp only [finsetFinSucc, hs]

/-- A sum over the subsets of `Fin (j + 1)` splits into the sums over the subsets not containing
`0` (`s.map succ`) and containing `0` (`insert 0 (s.map succ)`), `s ⊆ Fin j`. -/
theorem sum_finset_fin_succ {M : Type*} [AddCommMonoid M] (j : ℕ)
    (G : Finset (Fin (j + 1)) → M) :
    ∑ t, G t = ∑ s : Finset (Fin j), G (s.map (Fin.succEmb j)) +
      ∑ s : Finset (Fin j), G (insert 0 (s.map (Fin.succEmb j))) := by
  rw [← Fintype.sum_bijective _ (finsetFinSucc_bijective j) (G ∘ finsetFinSucc j) G
    (fun _ => rfl), Fintype.sum_sum_type]
  rfl

end Subsets

/-! ### Reindexing along increasing maps -/

section Reindex

/-- The map `Fin (a + 1) → Fin (j + 1)` sending `0` to `0` and `i + 1` to `e i + 1`. -/
private def consZeroSucc {a j : ℕ} (e : Fin a → Fin j) : Fin (a + 1) → Fin (j + 1) :=
  Fin.cons 0 fun i => (e i).succ

/-- If `e` is strictly increasing, then `consZeroSucc e` is strictly increasing. -/
private theorem strictMono_consZeroSucc {a j : ℕ} {e : Fin a → Fin j} (he : StrictMono e) :
    StrictMono (consZeroSucc e) := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  rcases a with _ | a
  · exact i.elim0
  cases i using Fin.cases with
  | zero => simp [consZeroSucc, Fin.succ_pos]
  | succ i =>
    simp only [consZeroSucc, ← Fin.succ_castSucc, Fin.cons_succ, Fin.succ_lt_succ_iff]
    exact he Fin.castSucc_lt_succ

/-- `(Fin.cons v m : Fin (j + 1) → X) (consZeroSucc e i)` equals `(Fin.cons v (fun l => m (e l)) :
Fin (a + 1) → X) i`. -/
private theorem cons_comp_consZeroSucc {X : Type*} {a j : ℕ} (e : Fin a → Fin j) (v : X)
    (m : Fin j → X) (i : Fin (a + 1)) :
    (Fin.cons v m : Fin (j + 1) → X) (consZeroSucc e i) =
      (Fin.cons v (fun l => m (e l)) : Fin (a + 1) → X) i := by
  cases i using Fin.cases with
  | zero => simp [consZeroSucc]
  | succ i => simp [consZeroSucc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Evaluating a family of multilinear maps on the vectors indexed by a finite set `t`, listed in
increasing order, along any increasing enumeration `g` of `t`. -/
private theorem apply_orderEmbOfFin_eq (R : (i : ℕ) → E [×i]→L[ℝ] G) {n a : ℕ}
    (t : Finset (Fin n)) (h : #t = a) (w : Fin n → E) {g : Fin a → Fin n} (hg : StrictMono g)
    (hgt : ∀ i, g i ∈ t) :
    R #t (fun i => w (t.orderEmbOfFin rfl i)) = R a (fun i => w (g i)) := by
  rw [orderEmbOfFin_unique h hgt hg]
  subst h
  rfl

end Reindex

/-! ### The Leibniz multilinear map -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **Leibniz multilinear map**: for families `P i : E [×i]→L[ℝ] ℝ` and
`Q i : E [×i]→L[ℝ] F`, the `j`-multilinear map
`m ↦ Σ_{s ⊆ Fin j} P |s| (m|_s) • Q |sᶜ| (m|_{sᶜ})` (`leibniz_apply`). With `P i = D^i ψ x` and
`Q i = D^i f x` it is `D^j (ψ • f) x`. -/
def leibniz (j : ℕ) (P : (i : ℕ) → E [×i]→L[ℝ] ℝ) (Q : (i : ℕ) → E [×i]→L[ℝ] F) :
    E [×j]→L[ℝ] F :=
  ∑ s : Finset (Fin j),
    (ContinuousMultilinearMap.curryFinFinset ℝ E F (s := s) rfl rfl).symm
      ((P #s).smulRight (Q #sᶜ))

/-- The **Leibniz formula**: `leibniz j P Q m = Σ_{s ⊆ Fin j} P |s| (m|_s) • Q |sᶜ| (m|_{sᶜ})`. -/
theorem leibniz_apply (j : ℕ) (P : (i : ℕ) → E [×i]→L[ℝ] ℝ) (Q : (i : ℕ) → E [×i]→L[ℝ] F)
    (m : Fin j → E) :
    leibniz j P Q m = ∑ s : Finset (Fin j),
      P #s (fun i => m (s.orderEmbOfFin rfl i)) • Q #sᶜ (fun i => m (sᶜ.orderEmbOfFin rfl i)) := by
  simp only [leibniz, _root_.sum_apply,
    ContinuousMultilinearMap.curryFinFinset_symm_apply, finSumEquivOfFinset_inl,
    finSumEquivOfFinset_inr, ContinuousMultilinearMap.smulRight_apply,
    smul_apply]

/-- The Leibniz multilinear map of order `0`: `P 0 () • Q 0 ()`. -/
theorem leibniz_zero_apply (P : (i : ℕ) → E [×i]→L[ℝ] ℝ) (Q : (i : ℕ) → E [×i]→L[ℝ] F)
    (m : Fin 0 → E) : leibniz 0 P Q m = P 0 m • Q 0 m := by
  rw [leibniz_apply, Fintype.sum_unique]
  have h1 : #(default : Finset (Fin 0)) = 0 := Finset.card_eq_zero.2 (Subsingleton.elim _ _)
  have h2 : #(default : Finset (Fin 0))ᶜ = 0 := Finset.card_eq_zero.2 (Subsingleton.elim _ _)
  rw [apply_orderEmbOfFin_eq P _ h1 m (g := Fin.elim0) (fun i => i.elim0) (fun i => i.elim0),
    apply_orderEmbOfFin_eq Q _ h2 m (g := Fin.elim0) (fun i => i.elim0) (fun i => i.elim0)]
  congr 2 <;> exact Subsingleton.elim _ _

/-- The Leibniz multilinear map is bounded by `Σ_s ‖P |s|‖ ‖Q |sᶜ|‖`. -/
theorem norm_leibniz_le (j : ℕ) (P : (i : ℕ) → E [×i]→L[ℝ] ℝ) (Q : (i : ℕ) → E [×i]→L[ℝ] F) :
    ‖leibniz j P Q‖ ≤ ∑ s : Finset (Fin j), ‖P #s‖ * ‖Q #sᶜ‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [LinearIsometryEquiv.norm_map, ContinuousMultilinearMap.norm_smulRight]

/-- The Leibniz multilinear map is bounded by `M Σ_s ‖Q |sᶜ|‖` if `‖P i‖ ≤ M` for `i ≤ j`. -/
theorem norm_leibniz_le_of_le (j : ℕ) {P : (i : ℕ) → E [×i]→L[ℝ] ℝ}
    (Q : (i : ℕ) → E [×i]→L[ℝ] F) {M : ℝ} (hP : ∀ i ≤ j, ‖P i‖ ≤ M) :
    ‖leibniz j P Q‖ ≤ M * ∑ s : Finset (Fin j), ‖Q #sᶜ‖ := by
  refine (norm_leibniz_le j P Q).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right
    (hP _ ((card_le_univ s).trans_eq (Fintype.card_fin j))) (norm_nonneg _)

/-- **The recursion behind the Leibniz rule**: in `leibniz (j + 1) P Q (v, m)` the first vector
`v` goes either to the factor `P` or to the factor `Q`:
`leibniz (j+1) P Q (v, m) = Σ_{s ⊆ Fin j} (P (|s|+1) (v, m|_s) • Q |sᶜ| (m|_{sᶜ}) +
P |s| (m|_s) • Q (|sᶜ|+1) (v, m|_{sᶜ}))`. -/
theorem leibniz_succ_apply_cons (j : ℕ) (P : (i : ℕ) → E [×i]→L[ℝ] ℝ)
    (Q : (i : ℕ) → E [×i]→L[ℝ] F) (v : E) (m : Fin j → E) :
    leibniz (j + 1) P Q (Fin.cons v m) = ∑ s : Finset (Fin j),
      (P (#s + 1) (Fin.cons v fun i => m (s.orderEmbOfFin rfl i)) •
          Q #sᶜ (fun i => m (sᶜ.orderEmbOfFin rfl i)) +
        P #s (fun i => m (s.orderEmbOfFin rfl i)) •
          Q (#sᶜ + 1) (Fin.cons v fun i => m (sᶜ.orderEmbOfFin rfl i))) := by
  rw [leibniz_apply, sum_finset_fin_succ, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  set e := s.orderEmbOfFin rfl
  set e' := sᶜ.orderEmbOfFin rfl
  have hs : #s ≤ j := (card_le_univ s).trans_eq (Fintype.card_fin j)
  have hsc : #sᶜ = j - #s := by rw [card_compl, Fintype.card_fin]
  have he' : ∀ i, e' i ∉ s := fun i => mem_compl.1 (sᶜ.orderEmbOfFin_mem rfl i)
  set w : Fin (j + 1) → E := Fin.cons v m
  congr 1
  · -- the subset `insert 0 (s.map succ)`: the vector `v` goes to `P`
    set t := insert (0 : Fin (j + 1)) (s.map (Fin.succEmb j))
    have ht : #t = #s + 1 := by rw [card_insert_of_notMem (zero_notMem_map_succ s), card_map]
    have htc : #tᶜ = #sᶜ := by
      rw [card_compl, Fintype.card_fin, ht, hsc]
      omega
    have h1 : ∀ i, consZeroSucc e i ∈ t := fun i => by
      cases i using Fin.cases with
      | zero => exact mem_insert_self _ _
      | succ i => simp [t, consZeroSucc, e]
    have h2 : ∀ i, (e' i).succ ∈ tᶜ := fun i => by simp [t, Fin.succ_ne_zero, he' i]
    rw [apply_orderEmbOfFin_eq P t ht w (strictMono_consZeroSucc e.strictMono) h1,
      apply_orderEmbOfFin_eq Q tᶜ htc w ((Fin.strictMono_succ).comp e'.strictMono) h2]
    simp only [w, cons_comp_consZeroSucc, Function.comp_apply, Fin.cons_succ]
  · -- the subset `s.map succ`: the vector `v` goes to `Q`
    set t := s.map (Fin.succEmb j)
    have ht : #t = #s := card_map _
    have htc : #tᶜ = #sᶜ + 1 := by
      rw [card_compl, Fintype.card_fin, ht, hsc]
      omega
    have h1 : ∀ i, (e i).succ ∈ t := fun i => by simp [t, e]
    have h2 : ∀ i, consZeroSucc e' i ∈ tᶜ := fun i => by
      cases i using Fin.cases with
      | zero => exact mem_compl.2 (zero_notMem_map_succ s)
      | succ i => simp [t, consZeroSucc, he' i]
    rw [apply_orderEmbOfFin_eq P t ht w ((Fin.strictMono_succ).comp e.strictMono) h1,
      apply_orderEmbOfFin_eq Q tᶜ htc w (strictMono_consZeroSucc e'.strictMono) h2]
    simp only [w, cons_comp_consZeroSucc, Function.comp_apply, Fin.cons_succ]

end PDEResLib
