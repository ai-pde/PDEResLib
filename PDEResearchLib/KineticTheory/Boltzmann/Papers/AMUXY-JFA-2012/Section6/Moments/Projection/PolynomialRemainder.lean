import PDEResearchLib.KineticTheory.Boltzmann.MacroMicro.PolynomialBasis

/-!
# The Taylor terms of the thirteen velocity polynomials in (6.7)

The proof of (6.7) (p. 992) expands each polynomial `q` of the basis (6.2) to second order:
`q(v + z) − q(v) = ∇q(v)·z + R(v, z)`. This file defines the linear part, proves that it grows at
most quadratically in `v`, and that the remainder is quadratic in `z` with a coefficient growing at
most linearly in `|v|` and `|z|`.

## Main results

* `macroMomentLinearPart`, `abs_macroMomentLinearPart_le`: the linear term.
* `abs_macroMomentPolynomial_sub_linearPart_le`: the remainder bound.
-/

open PDEResLib
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "coord" => EuclideanSpace.proj (𝕜 := ℝ)

/-- A coordinate is bounded by the norm. -/
private theorem abs_coord_le (x : V) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- The linear part of the velocity increment of a moment polynomial. -/
def macroMomentLinearPart : MacroMomentIdx → V → V →L[ℝ] ℝ
  | .inl i, v => (2 * v i) • innerSL ℝ v + ‖v‖ ^ 2 • coord i
  | .inr (.inl i), v => (2 * v i) • coord i
  | .inr (.inr (.inl i)), v => v (i + 1) • coord i + v i • coord (i + 1)
  | .inr (.inr (.inr (.inl i))), _ => coord i
  | .inr (.inr (.inr (.inr ()))), _ => 0

/-- `|2 vᵢ ⟨v, z⟩| ≤ 2 |v|² |z|`. -/
private theorem abs_coord_mul_inner_le (v z : V) (i : Fin 3) :
    |2 * v i * ⟪v, z⟫| ≤ 2 * ‖v‖ * (‖v‖ * ‖z‖) := by
  simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_coord_le v i) (by norm_num))
    (abs_real_inner_le_norm v z) (abs_nonneg _) (by positivity)

/-- The linear Taylor term has at most quadratic growth in the base velocity. -/
theorem abs_macroMomentLinearPart_le (i : MacroMomentIdx) (v z : V) :
    |macroMomentLinearPart i v z| ≤ 3 * (1 + ‖v‖) ^ 2 * ‖z‖ := by
  have hv := norm_nonneg v
  have hz := norm_nonneg z
  rcases i with i | i | i | i | ⟨⟩
  · change |2 * v i * ⟪v, z⟫ + ‖v‖ ^ 2 * z i| ≤ _
    have hZ : |‖v‖ ^ 2 * z i| ≤ ‖v‖ ^ 2 * ‖z‖ := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
      exact mul_le_mul_of_nonneg_left (abs_coord_le z i) (sq_nonneg _)
    have h := (abs_add_le _ _).trans (add_le_add (abs_coord_mul_inner_le v z i) hZ)
    exact h.trans (by nlinarith [mul_nonneg hv hz])
  · change |2 * v i * z i| ≤ _
    have h : |2 * v i * z i| ≤ 2 * ‖v‖ * ‖z‖ := by
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_coord_le v i) (by norm_num))
        (abs_coord_le z i) (abs_nonneg _) (by positivity)
    exact h.trans (by nlinarith [mul_nonneg hv hz, mul_nonneg (sq_nonneg ‖v‖) hz])
  · change |v (i + 1) * z i + v i * z (i + 1)| ≤ _
    have h (a b : Fin 3) : |v a * z b| ≤ ‖v‖ * ‖z‖ := by
      rw [abs_mul]
      exact mul_le_mul (abs_coord_le v a) (abs_coord_le z b) (abs_nonneg _) hv
    exact (abs_add_le _ _).trans ((add_le_add (h _ _) (h _ _)).trans
      (by nlinarith [mul_nonneg hv hz, mul_nonneg (sq_nonneg ‖v‖) hz]))
  · change |z i| ≤ _
    exact (abs_coord_le z i).trans
      (by nlinarith [mul_nonneg hv hz, mul_nonneg (sq_nonneg ‖v‖) hz])
  · simp only [macroMomentLinearPart, zero_apply, abs_zero]
    positivity

/-- Exact remainder for the cubic polynomial `vᵢ |v|²`. -/
private theorem macroMoment_cubic_remainder (i : Fin 3) (v z : V) :
    macroMomentPolynomial (.inl i) (v + z) - macroMomentPolynomial (.inl i) v -
        macroMomentLinearPart (.inl i) v z =
      v i * ‖z‖ ^ 2 + 2 * z i * ⟪v, z⟫ + z i * ‖z‖ ^ 2 := by
  change (v i + z i) * ‖v + z‖ ^ 2 - v i * ‖v‖ ^ 2 -
    (2 * v i * ⟪v, z⟫ + ‖v‖ ^ 2 * z i) = _
  rw [norm_add_sq_real]
  ring

/-- Every basis polynomial has a quadratic Taylor remainder. Its coefficient
grows at most linearly with the two velocities. -/
theorem abs_macroMomentPolynomial_sub_linearPart_le (i : MacroMomentIdx) (v z : V) :
    |macroMomentPolynomial i (v + z) - macroMomentPolynomial i v - macroMomentLinearPart i v z| ≤
      (1 + 3 * ‖v‖ + ‖z‖) * ‖z‖ ^ 2 := by
  have hv := norm_nonneg v
  have hz := norm_nonneg z
  have hd (a b : Fin 3) : |z a * z b| ≤ ‖z‖ ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (abs_coord_le z a) (abs_coord_le z b) (abs_nonneg _) hz
  have h₀ : ‖z‖ ^ 2 ≤ (1 + 3 * ‖v‖ + ‖z‖) * ‖z‖ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hv, hz])
  rcases i with i | i | i | i | ⟨⟩
  · rw [macroMoment_cubic_remainder]
    have h₁ : |v i * ‖z‖ ^ 2| ≤ ‖v‖ * ‖z‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖z‖)]
      exact mul_le_mul_of_nonneg_right (abs_coord_le v i) (sq_nonneg _)
    have h₂ : |2 * z i * ⟪v, z⟫| ≤ 2 * ‖z‖ * (‖v‖ * ‖z‖) := by
      rw [real_inner_comm z v]
      exact abs_coord_mul_inner_le z v i |>.trans_eq (by ring)
    have h₃ : |z i * ‖z‖ ^ 2| ≤ ‖z‖ * ‖z‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖z‖)]
      exact mul_le_mul_of_nonneg_right (abs_coord_le z i) (sq_nonneg _)
    exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans
      (by nlinarith [sq_nonneg ‖z‖]))
  · change |(v i + z i) ^ 2 - v i ^ 2 - (2 * v i * z i)| ≤ _
    rw [show (v i + z i) ^ 2 - v i ^ 2 - (2 * v i * z i) = z i * z i by ring]
    exact (hd _ _).trans h₀
  · change |(v i + z i) * (v (i + 1) + z (i + 1)) - v i * v (i + 1) -
      (v (i + 1) * z i + v i * z (i + 1))| ≤ _
    rw [show (v i + z i) * (v (i + 1) + z (i + 1)) - v i * v (i + 1) -
      (v (i + 1) * z i + v i * z (i + 1)) = z i * z (i + 1) by ring]
    exact (hd _ _).trans h₀
  · change |v i + z i - v i - z i| ≤ _
    rw [show v i + z i - v i - z i = 0 by ring, abs_zero]
    exact (sq_nonneg _).trans h₀
  · simp only [macroMomentPolynomial, macroMomentLinearPart, zero_apply,
      sub_self, abs_zero]
    exact (sq_nonneg _).trans h₀

end KineticTheory.Boltzmann.AMUXY.JFA
