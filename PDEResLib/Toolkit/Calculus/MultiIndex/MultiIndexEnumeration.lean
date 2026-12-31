import PDEResLib.Toolkit.Calculus.MultiIndex.MultiIndexBasic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card

/-!
# Enumeration of multi-indices

Multi-indices `α : Fin n → ℕ` of order `|α| = ∑ᵢ αᵢ` (Evans, Appendix A).

* `MultiIndex.ofOrderLE n k` : the finset of all multi-indices with `|α| ≤ k`
  (`mem_ofOrderLE`);
* `MultiIndex.card_ofOrder` : stars and bars, `#{α : |α| = m} = C(n + m - 1, m)`
  (via Mathlib's `Sym.equivNatSumOfFintype` and `Sym.card_sym_eq_choose`);
* `MultiIndex.card_ofOrderLE` : `#{α : |α| ≤ k} = C(n + k, k)` (hockey stick, by induction on `k`);
* `MultiIndex.toList α` / `MultiIndex.toTuple α : Fin |α| → Fin n` : the canonical ordered tuple of
  coordinate directions of `D^α = ∂₀^{α₀} ∂₁^{α₁} ⋯ ∂_{n-1}^{α_{n-1}}`, namely
  `(0, …, 0, 1, …, 1, …)` with `αᵢ` copies of `i` in increasing order of `i`;
  `MultiIndex.count_toList` records that `i` occurs exactly `αᵢ` times.
  This is the bridge between multi-indices and the ordered-tuple encoding `s : Fin m → Fin n` of
  higher derivatives used by the weak-derivative / Sobolev modules.
-/

namespace MultiIndex

open Finset

variable {n : ℕ}

/-! ### Multi-indices of order `≤ k` -/

/-- The finset of all multi-indices `α : Fin n → ℕ` with `|α| ≤ k`. -/
def ofOrderLE (n k : ℕ) : Finset (Fin n → ℕ) :=
  (range (k + 1)).biUnion fun m ↦ (ofOrder m : Finset (Fin n → ℕ))

/-- `α ∈ ofOrderLE n k ↔ |α| ≤ k`. -/
theorem mem_ofOrderLE {k : ℕ} {α : Fin n → ℕ} : α ∈ ofOrderLE n k ↔ order α ≤ k := by
  simp only [ofOrderLE, mem_biUnion, mem_range, mem_ofOrder]
  constructor
  · rintro ⟨m, hm, rfl⟩; omega
  · intro h; exact ⟨order α, by omega, rfl⟩

/-- The only multi-indices of order at most `0` are those of order `0`. -/
theorem ofOrderLE_zero : ofOrderLE n 0 = (ofOrder 0 : Finset (Fin n → ℕ)) := by
  simp [ofOrderLE]

/-- The multi-indices of order at most `k + 1` have order at most `k` or order `k + 1`. -/
theorem ofOrderLE_succ (k : ℕ) :
    ofOrderLE n (k + 1) = ofOrderLE n k ∪ (ofOrder (k + 1) : Finset (Fin n → ℕ)) := by
  ext α
  simp only [mem_union, mem_ofOrderLE, mem_ofOrder]
  omega

/-- No multi-index of order at most `k` has order `k + 1`. -/
theorem disjoint_ofOrderLE_ofOrder_succ (k : ℕ) :
    Disjoint (ofOrderLE n k) (ofOrder (k + 1) : Finset (Fin n → ℕ)) := by
  rw [disjoint_left]
  intro α h1 h2
  rw [mem_ofOrderLE] at h1
  rw [mem_ofOrder] at h2
  omega

/-! ### Counting multi-indices -/

/-- **Stars and bars**: the number of multi-indices of order `m` in `n` variables is
`C(n + m - 1, m)`. -/
theorem card_ofOrder (m : ℕ) : #(ofOrder m : Finset (Fin n → ℕ)) = (n + m - 1).choose m := by
  classical
  have e : {α // α ∈ (ofOrder m : Finset (Fin n → ℕ))} ≃ Sym (Fin n) m :=
    (Equiv.subtypeEquivRight fun α ↦ by simp [mem_ofOrder, order]).trans
      (Sym.equivNatSumOfFintype (Fin n) m).symm
  rw [card_eq_of_equiv_fintype e, Sym.card_sym_eq_choose, Fintype.card_fin]

/-- The number of multi-indices of order `≤ k` in `n` variables is `C(n + k, k)`. -/
theorem card_ofOrderLE (n k : ℕ) : #(ofOrderLE n k) = (n + k).choose k := by
  induction k with
  | zero => simp [ofOrderLE_zero, card_ofOrder]
  | succ k ih =>
    rw [ofOrderLE_succ, card_union_of_disjoint (disjoint_ofOrderLE_ofOrder_succ k), ih,
      card_ofOrder, show n + (k + 1) - 1 = n + k by omega, ← Nat.add_assoc,
      Nat.choose_succ_succ']

/-! ### The canonical ordered tuple of a multi-index -/

/-- The canonical list of coordinate directions of `D^α = ∂₀^{α₀} ⋯ ∂_{n-1}^{α_{n-1}}`:
`αᵢ` copies of `i`, in increasing order of `i`. -/
def toList (α : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun i ↦ List.replicate (α i) i

/-- `(toList α).length` equals `order α`. -/
@[simp] theorem length_toList (α : Fin n → ℕ) : (toList α).length = order α := by
  simp [toList, List.length_flatMap, order, Fin.sum_univ_def]

/-- `i` occurs exactly `αᵢ` times in `toList α`. -/
theorem count_toList (α : Fin n → ℕ) (i : Fin n) : (toList α).count i = α i := by
  simp only [toList, List.count_flatMap, Function.comp_def, List.count_replicate, beq_iff_eq]
  rw [← Fin.sum_univ_def]
  simp

/-- The canonical ordered tuple of coordinate directions of `D^α`, as a function
`Fin |α| → Fin n`: `toTuple α = (0, …, 0, 1, …, 1, …)` with `αᵢ` copies of `i`. -/
def toTuple (α : Fin n → ℕ) : Fin (order α) → Fin n :=
  fun j ↦ (toList α).get (Fin.cast (length_toList α).symm j)

/-- The entries of `toTuple α` are those of the list `toList α`. -/
theorem toTuple_apply (α : Fin n → ℕ) (j : Fin (order α)) :
    toTuple α j = (toList α).get (Fin.cast (length_toList α).symm j) := rfl

end MultiIndex
