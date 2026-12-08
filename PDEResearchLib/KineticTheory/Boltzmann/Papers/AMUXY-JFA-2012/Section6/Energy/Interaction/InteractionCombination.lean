import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Combining the three rows of the interaction estimate

The proof of Lemma 6.3 (pp. 994–996) estimates `∇_x ∂^α a` (a), `∇_x ∂^α b` (b) and `∇_x ∂^α c` (c)
separately, each with errors `η ‖∂_t ∂^α A‖²` that are absorbed using step (d),
`‖∂_t ∂^α A‖ ≲ ‖∇_x ∂^α A‖ + ‖∇_x ∂^α g₂‖_{L²_{s+γ/2}}`, by taking `η` small. In the formalization
the density row also spends part of the momentum gradient. This file is the real-number algebra that
weights the density row first and then chooses the Young constants, so that all these terms are
absorbed.

## Main results

* `exists_macroInteraction_row_combination`: the choice of weights and constants.
-/

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- The density row spends part of the momentum gradient. Weighting
the density row before choosing the other Young constants absorbs it
and the time derivatives of all three macroscopic coefficients. -/
theorem exists_macroInteraction_row_combination {K : ℝ} (hK : 0 ≤ K) :
    ∃ δ εa εb c C : ℝ, 0 < δ ∧ 0 < εa ∧ 0 < εb ∧ 0 < c ∧ 0 ≤ C ∧
      ∀ (Ia Ib Ic Ga Gb Gc D F : ℝ), 0 ≤ Ga → 0 ≤ Gb → 0 ≤ Gc → 0 ≤ D → 0 ≤ F →
        Ia + (1 / 2 : ℝ) * Ga ≤ F + (4 * εa)⁻¹ * (2 * Gb + K * D) +
          εa * (K * (D + (Ga + Gb + Gc))) →
        Ib + (1 / 2 : ℝ) * Gb ≤ F + (4 * εb)⁻¹ * (K * D) +
          εb * (K * (D + (Ga + Gb + Gc))) →
        Ic + (1 / 2 : ℝ) * Gc ≤ F + (4 * εb)⁻¹ * (K * D) +
          εb * (K * (D + (Ga + Gb + Gc))) →
        δ * Ia + Ib + Ic + c * (Ga + Gb + Gc) ≤ C * (D + F) := by
  let εa := 1 / (16 * (K + 1))
  let δ := εa / 4
  let εb := δ / (32 * (K + 1))
  have hεa : 0 < εa := by positivity
  have hδ : 0 < δ := by positivity
  have hl : δ ≤ 1 := by
    unfold δ εa
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2
    apply (div_le_iff₀ (by positivity : 0 < 16 * (K + 1))).2
    nlinarith
  have hεb : 0 < εb := by positivity
  have hKa : εa * K ≤ 1 / 16 := by
    unfold εa
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hKb : εb * K ≤ δ / 32 := by
    unfold εb
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have hYoung : δ * (4 * εa)⁻¹ * 2 = 1 / 8 := by
    unfold δ
    field_simp
    norm_num
  let C := (δ + 2) + K * (δ * ((4 * εa)⁻¹ + εa) + 2 * ((4 * εb)⁻¹ + εb))
  refine ⟨δ, εa, εb, δ / 4, C, hδ, hεa, hεb, by positivity, by positivity,
    fun Ia Ib Ic Ga Gb Gc D F hGa hGb hGc hD hF ha hb hc => ?_⟩
  have hG : 0 ≤ Ga + Gb + Gc := by positivity
  have hA := mul_le_mul_of_nonneg_left ha hδ.le
  have hS : δ * εa * K + 2 * εb * K ≤ δ / 8 := by
    nlinarith [mul_le_mul_of_nonneg_left hKa hδ.le]
  have hSG := mul_le_mul_of_nonneg_right hS hG
  have hX : δ / 4 * (Ga + Gb + Gc) + δ / 8 * (Ga + Gb + Gc) + Gb / 8 ≤
      δ * ((1 / 2 : ℝ) * Ga) + (1 / 2 : ℝ) * Gb + (1 / 2 : ℝ) * Gc := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) hGb, mul_nonneg (sub_nonneg.mpr hl) hGc,
      mul_nonneg hδ.le hGa]
  have hC : (δ + 2) * F + (K * (δ * ((4 * εa)⁻¹ + εa) + 2 * ((4 * εb)⁻¹ + εb))) * D ≤
      C * (D + F) := by
    unfold C
    nlinarith [mul_nonneg (show 0 ≤ δ + 2 by positivity) hD,
      mul_nonneg (show 0 ≤ K * (δ * ((4 * εa)⁻¹ + εa) + 2 * ((4 * εb)⁻¹ + εb)) by positivity) hF]
  have hY := congrArg (· * Gb) hYoung
  nlinarith only [hA, hb, hc, hSG, hX, hC, hY]

end KineticTheory.Boltzmann.AMUXY.JFA
