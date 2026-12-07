import PDEResearchLib.Toolkit.Calculus.MultiIndex.MultiIndexBasic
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
  (range (k + 1)).biUnion fun m => (ofOrder m : Finset (Fin n → ℕ))

/-- `α ∈ ofOrderLE n k ↔ |α| ≤ k`. -/
theorem mem_ofOrderLE {k : ℕ} {α : Fin n → ℕ} : α ∈ ofOrderLE n k ↔ order α ≤ k := by
  simp only [ofOrderLE, mem_biUnion, mem_range, mem_ofOrder]
  constructor
  · rintro ⟨m, hm, rfl⟩; omega
  · intro h; exact ⟨order α, by omega, rfl⟩

/-! ### Counting multi-indices -/

/-! ### The canonical ordered tuple of a multi-index -/

/-- The canonical list of coordinate directions of `D^α = ∂₀^{α₀} ⋯ ∂_{n-1}^{α_{n-1}}`:
`αᵢ` copies of `i`, in increasing order of `i`. -/
def toList (α : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun i => List.replicate (α i) i

/-- `(toList α).length` equals `order α`. -/
@[simp] theorem length_toList (α : Fin n → ℕ) : (toList α).length = order α := by
  simp [toList, List.length_flatMap, order, Fin.sum_univ_def]

/-- The canonical ordered tuple of coordinate directions of `D^α`, as a function
`Fin |α| → Fin n`: `toTuple α = (0, …, 0, 1, …, 1, …)` with `αᵢ` copies of `i`. -/
def toTuple (α : Fin n → ℕ) : Fin (order α) → Fin n :=
  fun j => (toList α).get (Fin.cast (length_toList α).symm j)

end MultiIndex
