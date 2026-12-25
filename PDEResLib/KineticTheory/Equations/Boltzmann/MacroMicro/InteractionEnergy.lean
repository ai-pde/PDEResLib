import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The three estimates in the macroscopic interaction argument -/

open scoped RealInnerProductSpace

namespace KineticTheory.Boltzmann

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Young's inequality for the real spatial inner product. -/
theorem inner_le_young {ε : ℝ} (hε : 0 < ε) (u v : H) :
    ⟪u, v⟫ ≤ (4 * ε)⁻¹ * ‖u‖ ^ 2 + ε * ‖v‖ ^ 2 := by
  have h₁ := real_inner_le_norm u v
  have hp : 0 < 4 * ε := by positivity
  have hs := sq_nonneg (‖u‖ - 2 * ε * ‖v‖)
  rw [inv_mul_eq_div, ← sub_le_iff_le_add]
  apply (le_div_iff₀ hp).mpr
  rw [sub_mul]
  nlinarith [mul_le_mul_of_nonneg_right h₁ hp.le]

/-- The algebra common to the density, momentum and energy parts of
the interaction estimate. The stress pairing may be the identity
or the coercive momentum stress pairing. -/
theorem macroInteraction_row_energy {I : Type*} [Fintype I] {ε : ℝ} (hε : 0 < ε)
    (gradient stress forcing timeMoment spaceMoment timeMacro : I → H)
    (heq : ∀ i, stress i = forcing i - timeMoment i)
    (hcoer : (∑ i, ‖gradient i‖ ^ 2) ≤ ∑ i, ⟪stress i, gradient i⟫) :
    (∑ i, (⟪timeMoment i, gradient i⟫ - ⟪spaceMoment i, timeMacro i⟫)) +
      (1 / 2 : ℝ) * ∑ i, ‖gradient i‖ ^ 2 ≤
      (1 / 2 : ℝ) * (∑ i, ‖forcing i‖ ^ 2) +
        (4 * ε)⁻¹ * (∑ i, ‖spaceMoment i‖ ^ 2) + ε * ∑ i, ‖timeMacro i‖ ^ 2 := by
  have hstress (i : I) : ⟪stress i, gradient i⟫ =
      ⟪forcing i, gradient i⟫ - ⟪timeMoment i, gradient i⟫ := by rw [heq i, inner_sub_left]
  simp only [hstress, Finset.sum_sub_distrib] at hcoer
  have hf (i : I) : ⟪forcing i, gradient i⟫ ≤
      (1 / 2 : ℝ) * ‖forcing i‖ ^ 2 + (1 / 2 : ℝ) * ‖gradient i‖ ^ 2 := by
    simpa only [show (4 * (1 / 2 : ℝ))⁻¹ = 1 / 2 by norm_num] using
      inner_le_young (ε := 1 / 2) (by norm_num) (forcing i) (gradient i)
  have hm (i : I) : -⟪spaceMoment i, timeMacro i⟫ ≤
      (4 * ε)⁻¹ * ‖spaceMoment i‖ ^ 2 + ε * ‖timeMacro i‖ ^ 2 := by
    simpa only [inner_neg_left, norm_neg] using inner_le_young hε (-spaceMoment i) (timeMacro i)
  have hf' := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hf i
  have hm' := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hm i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hf' hm'
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_neg_distrib] at hm'
  linarith only [hcoer, hf', hm']

end KineticTheory.Boltzmann
