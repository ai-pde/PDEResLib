import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Balance.DissipationHierarchy

/-! # Absorption of the lower velocity weight in the component energy

This file collects scalar inequalities used to combine the linearized estimates for one component.
The order in which the small constants are chosen matters. First the coercivity of `L₁` fixes the
diagonal constant `c`. Then the Gaussian bound for `L₂` (Lemma 6.6) fixes how small the absorption
coefficient `δ` in (6.15) must be.

## Main results

* `component_young`: `x y ≤ ε y² + (4ε)⁻¹ x²`.
* `component_linearized_young`: from `c d² ≤ F + C v² + R l d`, `|G| ≤ B (v + l) v` and
  `v² ≤ δ d² + r`, conclude `(c/2) d² ≤ F + G + A (l² + r)` for a suitable `δ`.
* `sq_sum_lowerComponents_le`: Cauchy–Schwarz for the sum of lower component norms.
-/

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Young's inequality `x y ≤ ε y² + (4ε)⁻¹ x²`, with the coefficient of the diagonal chosen before
the coefficient of the error. -/
theorem component_young {x y ε : ℝ} (hε : 0 < ε) :
    x * y ≤ ε * y ^ 2 + (4 * ε)⁻¹ * x ^ 2 := by
  have h := sq_nonneg (x - 2 * ε * y)
  have h' : x * y - ε * y ^ 2 ≤ x ^ 2 / (4 * ε) :=
    (le_div_iff₀ (by positivity : 0 < 4 * ε)).mpr (by nlinarith only [h])
  rw [div_eq_mul_inv, mul_comm (x ^ 2)] at h'
  linarith only [h']

/-- First combine the particle coercive term with the Gaussian linearized term. This fixes how small
the lower-weight absorption coefficient `δ` in (6.15) must be taken. It is elementary. Young's
inequality bounds `R l d` and `B (v + l) v`, and a small `δ` absorbs the resulting multiple of
`v² ≤ δ d² + r` into `(c/2) d²`. -/
theorem component_linearized_young {c C R B : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hB : 0 ≤ B) :
    ∃ δ A : ℝ, 0 < δ ∧ 0 ≤ A ∧
      ∀ {F G d l v r : ℝ}, 0 ≤ r →
        c * d ^ 2 ≤ F + C * v ^ 2 + R * l * d →
        ‖G‖ ≤ B * (v + l) * v →
        v ^ 2 ≤ δ * d ^ 2 + r →
        (c / 2) * d ^ 2 ≤ F + G + A * (l ^ 2 + r) := by
  let M := C + 3 * B / 2 + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  let δ := c / (4 * M)
  let A := (4 * (c / 4))⁻¹ * R ^ 2 + B / 2 + M
  have hδ : 0 < δ := div_pos hc (by positivity)
  have hA₁ : 0 ≤ (4 * (c / 4))⁻¹ * R ^ 2 + B / 2 := by positivity
  refine ⟨δ, A, hδ, by dsimp only [A]; positivity, ?_⟩
  intro F G d l v r hr hF hG hv
  have hG' : -G ≤ B * (v + l) * v := (neg_le_abs _).trans hG
  have hMix := mul_le_mul_of_nonneg_left
    (show l * v ≤ (l ^ 2 + v ^ 2) / 2 by nlinarith only [sq_nonneg (l - v)]) hB
  have hLower := component_young (x := R * l) (y := d) (ε := c / 4) (by positivity)
  have hSmall := mul_le_mul_of_nonneg_left hv hM.le
  have hCoeff : M * δ = c / 4 := by
    dsimp only [δ]
    field_simp
  rw [mul_add, ← mul_assoc, hCoeff] at hSmall
  have hV : (C + 3 * B / 2) * v ^ 2 ≤ M * v ^ 2 := by
    exact mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (sq_nonneg _)
  have hR : ((4 * (c / 4))⁻¹ * R ^ 2 + B / 2) * l ^ 2 + M * r ≤ A * (l ^ 2 + r) := by
    dsimp only [A]
    nlinarith only [mul_nonneg hA₁ hr, mul_nonneg hM.le (sq_nonneg l)]
  nlinarith only [hF, hG', hMix, hLower, hSmall, hV, hR]

/-- The square of the finite sum of lower component norms is at most the number of components times
the sum of their squares. -/
theorem sq_sum_lowerComponents_le {ι : Type*} [Fintype ι] (rank : ι → ℕ) (k : ℕ)
    (d : ι → ℝ) :
    (∑ i, if rank i < k then d i else 0) ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ i, if rank i < k then d i ^ 2 else 0 := by
  let f (i : ι) := if rank i < k then d i else 0
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (f := fun _ : ι => (1 : ℝ)) (g := f)
  simpa [f, apply_ite (fun x : ℝ => x ^ 2)] using h

end KineticTheory.Boltzmann.AMUXY.JFA
