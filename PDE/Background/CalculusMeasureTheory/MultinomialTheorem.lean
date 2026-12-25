import PDE.Background.CalculusMeasureTheory.MultiIndexBasic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Real.Basic

/-!
# Multi-indices and the multinomial theorem

Multi-index notation on `ℝⁿ` (Evans, Appendix A): for `α : Fin n → ℕ`,
`|α| = Σ αᵢ` (`MultiIndex.order`), `α! = α₁! ⋯ αₙ!` (`MultiIndex.multiFactorial`),
`xᵅ = x₁^{α₁} ⋯ xₙ^{αₙ}` (`MultiIndex.monomial`), and the multinomial coefficient
`(|α| choose α) = |α|!/α!` (`MultiIndex.multinomialCoeff`, Mathlib's `Nat.multinomial`, an exact
natural-number quotient: `multinomialCoeff_mul_factorial`).

The **multinomial theorem** (Evans, Ch. 1, Problem 3)

  `(x₁ + ⋯ + xₙ)^k = Σ_{|α| = k} (|α| choose α) xᵅ`

is `MultiIndex.multinomial_theorem` (and `multinomial_theorem_div` with the coefficient written as
the real quotient `|α|!/α!`); the sum runs over the finset `MultiIndex.ofOrder k` of all
multi-indices with `|α| = k` (`mem_ofOrder`, defined in `MultiIndexBasic`). It is a repackaging of Mathlib's
`Finset.sum_pow_eq_sum_piAntidiag`.
-/

open Finset
open scoped Nat

namespace MultiIndex

variable {n : ℕ}

/-- `α! = α₁! α₂! ⋯ αₙ!`. -/
def multiFactorial (α : Fin n → ℕ) : ℕ := ∏ i, (α i)!

/-- The multinomial coefficient `(|α| choose α) = |α|!/α!` (Mathlib's `Nat.multinomial`). -/
def multinomialCoeff (α : Fin n → ℕ) : ℕ := Nat.multinomial Finset.univ α

/-- `(|α| choose α) · α! = |α|!`. -/
theorem multinomialCoeff_mul_factorial (α : Fin n → ℕ) :
    multinomialCoeff α * multiFactorial α = (order α)! := by
  rw [mul_comm]
  exact Nat.multinomial_spec _ _

/-- `α! > 0`. -/
theorem multiFactorial_pos (α : Fin n → ℕ) : 0 < multiFactorial α :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

/-- `(|α| choose α) = |α|!/α!` (exact division in `ℕ`). -/
theorem multinomialCoeff_eq_div (α : Fin n → ℕ) : multinomialCoeff α = (order α)! / multiFactorial α := by
  rw [← multinomialCoeff_mul_factorial, Nat.mul_div_cancel _ (multiFactorial_pos α)]

/-- `(|α| choose α) = |α|!/α!` as real numbers. -/
theorem multinomialCoeff_cast (α : Fin n → ℕ) :
    (multinomialCoeff α : ℝ) = ((order α)! : ℝ) / (multiFactorial α : ℝ) := by
  rw [eq_div_iff (by exact_mod_cast (multiFactorial_pos α).ne'), ← Nat.cast_mul,
    multinomialCoeff_mul_factorial]

/-- The monomial `xᵅ = x₁^{α₁} ⋯ xₙ^{αₙ}`. -/
def monomial (x : Fin n → ℝ) (α : Fin n → ℕ) : ℝ := ∏ i, x i ^ α i

/-- **Multinomial theorem**: `(x₁ + ⋯ + xₙ)^k = Σ_{|α| = k} (|α| choose α) xᵅ`. -/
theorem multinomial_theorem (x : Fin n → ℝ) (k : ℕ) :
    (∑ i, x i) ^ k = ∑ α ∈ ofOrder k, (multinomialCoeff α : ℝ) * monomial x α :=
  Finset.sum_pow_eq_sum_piAntidiag Finset.univ x k

/-- **Multinomial theorem** with the coefficient written as `|α|!/α!`:
`(x₁ + ⋯ + xₙ)^k = Σ_{|α| = k} (|α|!/α!) xᵅ`. -/
theorem multinomial_theorem_div (x : Fin n → ℝ) (k : ℕ) :
    (∑ i, x i) ^ k =
      ∑ α ∈ ofOrder k, (((order α)! : ℝ) / (multiFactorial α : ℝ)) * monomial x α := by
  rw [multinomial_theorem]
  exact Finset.sum_congr rfl fun α _ => by rw [multinomialCoeff_cast]

/-! ### The counting formula for the multinomial coefficient

Evans' proof of the multinomial theorem (Ch. 1, Problem 3) counts the ways of choosing `xᵢ` from
exactly `αᵢ` of the `k = |α|` factors of `(x₁ + ⋯ + xₙ)^k`:

  `(k choose α₁) (k − α₁ choose α₂) ⋯ (k − α₁ − ⋯ − α_{n−1} choose αₙ) = k!/(α₁! ⋯ αₙ!)`.

`nat_multinomial_eq_prod_choose` is the general finset version (indices in a linear order, the
`i`-th binomial coefficient chooses `αᵢ` slots among the `Σ_{j ≥ i} αⱼ` slots not yet used by the
smaller indices), `multinomialCoeff_eq_prod_choose` the `Fin n` version with the source's
`k − α₁ − ⋯ − α_{i−1}`, and `prod_choose_cast` its real-valued form `= |α|!/α!`. -/

/-- Counting formula for `Nat.multinomial`: with the indices processed in increasing order, the
`i`-th factor chooses the `f i` slots of `i` among the `Σ_{j ∈ s, j ≥ i} f j` remaining slots. -/
theorem nat_multinomial_eq_prod_choose {ι : Type*} [LinearOrder ι] (s : Finset ι) (f : ι → ℕ) :
    Nat.multinomial s f = ∏ i ∈ s, (∑ j ∈ s.filter (fun j => i ≤ j), f j).choose (f i) := by
  classical
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Nat.multinomial_insert has, Finset.prod_insert has, ih]
    have hfa : (insert a s).filter (fun j => a ≤ j) = insert a s := by
      rw [Finset.filter_insert, if_pos le_rfl, Finset.filter_true_of_mem fun j hj => (ha j hj).le]
    rw [hfa, Finset.sum_insert has]
    refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
    rw [Finset.filter_insert, if_neg (not_le.mpr (ha i hi))]

/-- The partial sums of a multi-index: `|α| − (α₁ + ⋯ + α_{i−1}) = Σ_{j ≥ i} αⱼ`. -/
theorem order_sub_sum_lt (α : Fin n → ℕ) (i : Fin n) :
    order α - ∑ j ∈ Finset.univ.filter (fun j => j < i), α j =
      ∑ j ∈ Finset.univ.filter (fun j => i ≤ j), α j := by
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => i ≤ j) α
  simp only [not_le] at h
  unfold order
  omega

/-- **Counting formula** (Evans, Ch. 1, Problem 3): the multinomial coefficient is the number of
ways of choosing `xᵢ` from exactly `αᵢ` of the `|α|` factors,
`(|α| choose α) = (k choose α₁) (k − α₁ choose α₂) ⋯ (k − α₁ − ⋯ − α_{n−1} choose αₙ)`,
`k = |α|`. -/
theorem multinomialCoeff_eq_prod_choose (α : Fin n → ℕ) :
    multinomialCoeff α =
      ∏ i, (order α - ∑ j ∈ Finset.univ.filter (fun j => j < i), α j).choose (α i) := by
  rw [multinomialCoeff, nat_multinomial_eq_prod_choose]
  exact Finset.prod_congr rfl fun i _ => by rw [order_sub_sum_lt]

/-- The counting product of binomial coefficients equals `|α|!/α!` as real numbers. -/
theorem prod_choose_cast (α : Fin n → ℕ) :
    ((∏ i, (order α - ∑ j ∈ Finset.univ.filter (fun j => j < i), α j).choose (α i) : ℕ) : ℝ) =
      ((order α)! : ℝ) / (multiFactorial α : ℝ) := by
  rw [← multinomialCoeff_eq_prod_choose, multinomialCoeff_cast]

end MultiIndex
