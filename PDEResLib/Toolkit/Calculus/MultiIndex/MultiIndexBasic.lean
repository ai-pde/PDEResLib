import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Antidiag.Pi

/-!
# Multi-indices: basic notation

A multi-index on `ℝⁿ` is `α : Fin n → ℕ`; its order is `|α| = Σᵢ αᵢ` (`MultiIndex.order`), and
`MultiIndex.ofOrder k` is the finset of all multi-indices with `|α| = k`. This tiny file is shared by
the multinomial theorem (`MultinomialTheorem`), the multi-index Leibniz formula (`MultiIndexLeibniz`)
and the enumeration of multi-indices (`MultiIndexEnumeration`).
-/

namespace MultiIndex

variable {n : ℕ}

/-- The order `|α| = Σᵢ αᵢ` of a multi-index. -/
def order (α : Fin n → ℕ) : ℕ := ∑ i, α i

/-- The finset of all multi-indices `α` with `|α| = k`. -/
def ofOrder (k : ℕ) : Finset (Fin n → ℕ) := Finset.piAntidiag Finset.univ k

/-- `α ∈ ofOrder k ↔ |α| = k`. -/
theorem mem_ofOrder {k : ℕ} {α : Fin n → ℕ} : α ∈ ofOrder k ↔ order α = k := by
  simp [ofOrder, Finset.mem_piAntidiag, order]

end MultiIndex
