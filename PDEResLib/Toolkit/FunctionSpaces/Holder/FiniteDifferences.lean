import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Finite differences of higher order

The iterated differences `Δ_[h]^[m] u` with the steps `h` and `2 h` are related by
`Δ_{2h}^m = (2 + Δ_h)^m Δ_h^m`, so that `Δ_{2h}^m − 2^m Δ_h^m` is a combination of differences of
order `m + 1`. Hence bounds by `‖h‖^γ` for differences of order `m + 1` give the same bounds for
differences of order `m > γ`.

## Main results

* `two_pow_mul_abs_fwdDiff_iter_le`: the comparison of the steps `h` and `2 h`.
* `abs_fwdDiff_iter_succ_le_of_holder`: differences of Hölder functions.
-/

open Function Finset
open scoped fwdDiff

noncomputable section

namespace PDEResLib

section Algebra

variable {M : Type*} [AddCommGroup M]

/-- The difference with the step `2 h` in terms of differences with the step `h`. -/
theorem fwdDiff_add_self (h : M) (f : M → ℝ) (x : M) :
    Δ_[h + h] f x = Δ_[h] f x + Δ_[h] f (x + h) := by
  simp only [fwdDiff, add_assoc]
  ring

/-- Differences commute with each other. -/
theorem fwdDiff_iter_comm (h k : M) (m n : ℕ) (f : M → ℝ) :
    Δ_[h]^[m] (Δ_[k]^[n] f) = Δ_[k]^[n] (Δ_[h]^[m] f) := by
  have h1 : Function.Commute (fwdDiff h : (M → ℝ) → M → ℝ) (fwdDiff k) := fun f ↦ by
    funext x
    simp only [fwdDiff, add_right_comm]
    ring
  exact (h1.iterate_iterate m n) f

/-- One more difference of an iterated difference. -/
theorem fwdDiff_iter_succ_apply (h : M) (m : ℕ) (f : M → ℝ) (x : M) :
    Δ_[h]^[m + 1] f x = Δ_[h]^[m] f (x + h) - Δ_[h]^[m] f x := by
  rw [iterate_succ_apply']
  rfl

/-- **The difference with the double step**: `Δ_{2h}^m f(x) − 2^m Δ_h^m f(x)` is bounded by
`m 2^m B / 2`, if `B` bounds the differences of order `m + 1` at the points `x + j h`, `j < m`. -/
theorem abs_fwdDiff_iter_add_self_sub_le (h : M) (m : ℕ) (f : M → ℝ) (x : M) {B : ℝ}
    (hB : ∀ j < m, |Δ_[h]^[m + 1] f (x + j • h)| ≤ B) :
    |Δ_[h + h]^[m] f x - 2 ^ m * Δ_[h]^[m] f x| ≤ m * 2 ^ m * B / 2 := by
  revert f x hB
  induction m with
  | zero => intro g x _; simp
  | succ m ih =>
    intro g x hg
    have e1 : Δ_[h + h] g = Δ_[h] g + fun y ↦ Δ_[h] g (y + h) := funext (fwdDiff_add_self h g)
    have a1 := ih (Δ_[h] g) x fun j hj ↦ hg j (hj.trans m.lt_succ_self)
    have a2 := ih (fun y ↦ Δ_[h] g (y + h)) x fun j hj ↦ by
      rw [fwdDiff_iter_comp_add, add_assoc, ← succ_nsmul]
      exact hg (j + 1) (Nat.succ_lt_succ hj)
    have a3 := hg 0 m.succ_pos
    rw [zero_nsmul, add_zero, fwdDiff_iter_succ_apply] at a3
    rw [fwdDiff_iter_comp_add h] at a2
    simp only [← iterate_succ_apply] at a1 a2
    rw [iterate_succ_apply (fwdDiff (h + h)), e1, fwdDiff_iter_add, Pi.add_apply]
    have a4 : |2 ^ m * (Δ_[h]^[m + 1] g (x + h) - Δ_[h]^[m + 1] g x)| ≤ 2 ^ m * B := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m)]
      gcongr
    rw [abs_le] at a1 a2 a4 ⊢
    push_cast
    rw [pow_succ]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a4.1, a4.2]

/-- **Differences of order `m` are bounded by differences of order `m + 1` and by differences with
the double step**. -/
theorem two_pow_mul_abs_fwdDiff_iter_le (h : M) (m : ℕ) (f : M → ℝ) (x : M) {B : ℝ}
    (hB : ∀ j < m, |Δ_[h]^[m + 1] f (x + j • h)| ≤ B) :
    2 ^ m * |Δ_[h]^[m] f x| ≤ |Δ_[h + h]^[m] f x| + m * 2 ^ m * B / 2 := by
  have h1 := abs_fwdDiff_iter_add_self_sub_le h m f x hB
  have h2 : 2 ^ m * |Δ_[h]^[m] f x| = |2 ^ m * Δ_[h]^[m] f x| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m)]
  rw [h2]
  have h3 := abs_sub_abs_le_abs_sub (2 ^ m * Δ_[h]^[m] f x) (Δ_[h + h]^[m] f x)
  rw [abs_sub_comm] at h3
  linarith

/-- An iterated difference is bounded by the values of the function. -/
theorem abs_fwdDiff_iter_le (h : M) (m : ℕ) {f : M → ℝ} {x : M} {B : ℝ}
    (hB : ∀ j ≤ m, |f (x + j • h)| ≤ B) : |Δ_[h]^[m] f x| ≤ 2 ^ m * B := by
  induction m generalizing x with
  | zero => simpa using hB 0 le_rfl
  | succ m ih =>
    rw [fwdDiff_iter_succ_apply]
    have a1 := ih fun j hj ↦ hB j (hj.trans m.le_succ)
    have a2 := ih (x := x + h) fun j hj ↦ by
      rw [add_assoc, ← succ_nsmul']
      exact hB (j + 1) (Nat.succ_le_succ hj)
    calc _ ≤ _ := abs_sub _ _
      _ ≤ 2 ^ m * B + 2 ^ m * B := add_le_add a2 a1
      _ = _ := by ring

end Algebra

section Norm

variable {E : Type*} [NormedAddCommGroup E]

/-- **Differences of Hölder functions**: `|Δ_h^{m+1} f| ≤ 2^m A ‖h‖^α`. -/
theorem abs_fwdDiff_iter_succ_le_of_holder {α A : ℝ} {f : E → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ A * ‖x - y‖ ^ α) (h : E) (m : ℕ) (x : E) :
    |Δ_[h]^[m + 1] f x| ≤ 2 ^ m * (A * ‖h‖ ^ α) := by
  rw [iterate_succ_apply]
  refine abs_fwdDiff_iter_le h m fun j _ ↦ ?_
  simpa [fwdDiff] using hf (x + j • h + h) (x + j • h)

end Norm

end PDEResLib
