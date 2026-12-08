import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Absorbing a triangular hierarchy of dissipation terms

Energy methods for systems of derivatives (spatial and velocity derivatives in kinetic theory,
mixed derivatives in hyperbolic–parabolic systems) produce one inequality per component `i`,

  `Eᵢ + c Dᵢ ≤ E₀ᵢ + F + Σ_{rank j < rank i} A i j Dⱼ`,

in which the dissipation of lower-rank components appears on the right with arbitrary
coefficients `A i j ≥ 0`. A positive combination with geometric weights `η i = r ^ rank i`
absorbs all these terms: their weighted sum is at most any prescribed fraction `θ > 0` of the
weighted diagonal dissipation (`exists_pos_weights_triangular_le`), so the combined energy
satisfies `Σ ηᵢ Eᵢ + (c − θ) Σ ηᵢ Dᵢ ≤ Σ ηᵢ E₀ᵢ + (Σ ηᵢ) F`
(`exists_pos_weights_energy_combination`). The weights depend only on the ranks, the
coefficients and `θ`, not on the energies.

## Main results

* `PDEResLib.exists_pos_weights_triangular_le`
* `PDEResLib.exists_pos_weights_energy_combination`

## Implementation notes

With `n` the number of components and `M = Σᵢ Σⱼ A i j`, the ratio is `r = θ / (n M + θ)`.

## References

* R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, J. Funct. Anal. 262 (2012), proof of
  Proposition 6.7 (the combination of the estimates (6.16)).
-/

open Finset

namespace PDEResLib

variable {ι : Type*} [Fintype ι]

/-- **Triangular absorption.** For ranks `rank : ι → ℕ`, nonnegative coefficients `A i j` (used
only when `rank j < rank i`) and `θ > 0`, there are positive weights `η` such that for every
nonnegative `D`, `Σᵢ ηᵢ Σ_{rank j < rank i} A i j Dⱼ ≤ θ Σᵢ ηᵢ Dᵢ`. -/
theorem exists_pos_weights_triangular_le (rank : ι → ℕ) (A : ι → ι → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) {θ : ℝ} (hθ : 0 < θ) :
    ∃ η : ι → ℝ, (∀ i, 0 < η i) ∧ ∀ D : ι → ℝ, (∀ i, 0 ≤ D i) →
      ∑ i, η i * ∑ j, (if rank j < rank i then A i j * D j else 0) ≤
        θ * ∑ i, η i * D i := by
  set n : ℝ := (Fintype.card ι : ℝ)
  set M : ℝ := ∑ i, ∑ j, A i j
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hrow (i : ι) : 0 ≤ ∑ j, A i j := sum_nonneg fun j _ => hA i j
  have hM : 0 ≤ M := sum_nonneg fun i _ => hrow i
  have hAM (i j : ι) : A i j ≤ M :=
    (single_le_sum (fun j _ => hA i j) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, A i j) (fun i _ => hrow i) (mem_univ i))
  have hden : 0 < n * M + θ := by positivity
  set r : ℝ := θ / (n * M + θ)
  have hr : 0 < r := div_pos hθ hden
  have hr₁ : r ≤ 1 := (div_le_one hden).2 (by nlinarith [mul_nonneg hn hM])
  have hnMr : n * M * r ≤ θ := by
    rw [show n * M * r = n * M * θ / (n * M + θ) from (mul_div_assoc _ _ _).symm,
      div_le_iff₀ hden]
    nlinarith [mul_nonneg hn hM]
  refine ⟨fun i => r ^ rank i, fun i => pow_pos hr _, fun D hD => ?_⟩
  have hpair (i j : ι) : r ^ rank i * (if rank j < rank i then A i j * D j else 0) ≤
      M * r * (r ^ rank j * D j) := by
    split_ifs with hij
    · have hη : r ^ rank i ≤ r * r ^ rank j := by
        rw [← pow_succ']
        exact pow_le_pow_of_le_one hr.le hr₁ hij
      calc r ^ rank i * (A i j * D j) ≤ (r * r ^ rank j) * (M * D j) :=
            mul_le_mul hη (mul_le_mul_of_nonneg_right (hAM i j) (hD j))
              (mul_nonneg (hA i j) (hD j)) (by positivity)
        _ = M * r * (r ^ rank j * D j) := by ring
    · rw [mul_zero]
      exact mul_nonneg (mul_nonneg hM hr.le) (mul_nonneg (pow_pos hr _).le (hD j))
  have hS : 0 ≤ ∑ j, r ^ rank j * D j := sum_nonneg fun j _ => mul_nonneg (pow_pos hr _).le (hD j)
  calc ∑ i, r ^ rank i * ∑ j, (if rank j < rank i then A i j * D j else 0)
      = ∑ i, ∑ j, r ^ rank i * (if rank j < rank i then A i j * D j else 0) := by
        simp only [mul_sum]
    _ ≤ ∑ _i : ι, ∑ j, M * r * (r ^ rank j * D j) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hpair i j
    _ = n * M * r * ∑ j, r ^ rank j * D j := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
        ring
    _ ≤ θ * ∑ j, r ^ rank j * D j := mul_le_mul_of_nonneg_right hnMr hS

/-- **Combination of a triangular system of energy inequalities.** For every `θ > 0` there are
positive weights `η` such that the component inequalities
`Eᵢ + c Dᵢ ≤ E₀ᵢ + F + Σ_{rank j < rank i} A i j Dⱼ` (with `Dᵢ ≥ 0`) combine into
`Σ ηᵢ Eᵢ + (c − θ) Σ ηᵢ Dᵢ ≤ Σ ηᵢ E₀ᵢ + (Σ ηᵢ) F`. -/
theorem exists_pos_weights_energy_combination (rank : ι → ℕ) (A : ι → ι → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) {θ : ℝ} (hθ : 0 < θ) :
    ∃ η : ι → ℝ, (∀ i, 0 < η i) ∧ ∀ (E E₀ D : ι → ℝ) (F c : ℝ), (∀ i, 0 ≤ D i) →
      (∀ i, E i + c * D i ≤
        E₀ i + F + ∑ j, (if rank j < rank i then A i j * D j else 0)) →
      ∑ i, η i * E i + (c - θ) * ∑ i, η i * D i ≤ ∑ i, η i * E₀ i + (∑ i, η i) * F := by
  obtain ⟨η, hη, habs⟩ := exists_pos_weights_triangular_le rank A hA hθ
  refine ⟨η, hη, fun E E₀ D F c hD hE => ?_⟩
  have hs := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hE i) (hη i).le
  simp only [mul_add, sum_add_distrib, mul_left_comm (η _) c, ← mul_sum] at hs
  rw [← sum_mul] at hs
  linarith [habs D hD]

end PDEResLib
