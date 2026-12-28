import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combining the microscopic and macroscopic energy inequalities -/

noncomputable section

namespace KineticTheory.Boltzmann

/-- The signs of the two parts of the interaction functional are those of
(6.8). A small positive multiple of this functional yields an energy
equivalent to the spatial Sobolev energy. -/
theorem macroMicro_modifiedEnergy_comparable {K δ E I : ℝ}
    (hδ : 0 ≤ δ) (hI : |I| ≤ K * E) (hsmall : δ * K * E ≤ E / 2) :
    E / 2 ≤ E + δ * I ∧ E + δ * I ≤ 3 * E / 2 := by
  have h := (mul_le_mul_of_nonneg_left hI hδ).trans_eq (by ring : δ * (K * E) = δ * K * E)
  have hUp := mul_le_mul_of_nonneg_left (le_abs_self I) hδ
  have hDown := mul_le_mul_of_nonneg_left (neg_abs_le I) hδ
  rw [mul_neg] at hDown
  constructor <;> linarith

/-- Combine two energy inequalities with complementary dissipation.
This includes AMUXY JFA 2012 (6.8)–(6.9).
The microscopic energy inequality controls the microscopic dissipation,
and the interaction inequality controls the spatial derivative of the
macroscopic fields. At small energy the sum controls both. -/
theorem exists_macroMicro_energy_combination {κ η A B K : ℝ}
    (hκ : 0 < κ) (hη : 0 < η) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ∃ δ r c : ℝ, 0 < δ ∧ 0 < r ∧ 0 < c ∧
      (∀ E I : ℝ, 0 ≤ E → |I| ≤ K * E → E / 2 ≤ E + δ * I ∧ E + δ * I ≤ 3 * E / 2) ∧
      ∀ E eDot iDot microscopic macroscopic : ℝ,
        0 ≤ E → Real.sqrt E ≤ r → 0 ≤ microscopic → 0 ≤ macroscopic →
        eDot + κ * microscopic ≤ A * Real.sqrt E * (microscopic + macroscopic) →
        iDot + η * macroscopic ≤ B * (microscopic + E * (microscopic + macroscopic)) →
        eDot + δ * iDot + c * (microscopic + macroscopic) ≤ 0 := by
  let δ := min (1 / (2 * (K + 1))) (κ / (2 * (B + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδK : δ * K ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (K + 1))).mp
      (min_le_left (1 / (2 * (K + 1))) (κ / (2 * (B + 1))))
    nlinarith only [h, hδ.le]
  have hδB : δ * B ≤ κ / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (B + 1))).mp
      (min_le_right (1 / (2 * (K + 1))) (κ / (2 * (B + 1))))
    nlinarith only [h, hδ.le]
  let d := min (κ / 2) (δ * η)
  let r := min 1 (d / (2 * (A + δ * B + 1)))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hr : 0 < r := lt_min zero_lt_one (by positivity)
  refine ⟨δ, r, d / 2, hδ, hr, by positivity, ?_, ?_⟩
  · intro E I hE hI
    exact macroMicro_modifiedEnergy_comparable hδ.le hI
      ((mul_le_mul_of_nonneg_right hδK hE).trans_eq (by ring))
  · intro E eDot iDot microscopic macroscopic hE hEr hMic hMac hMicro hMacro
    have hs : Real.sqrt E ≤ 1 := hEr.trans (min_le_left _ _)
    have hSE : E ≤ Real.sqrt E := by
      nlinarith only [Real.sq_sqrt hE, mul_nonneg (Real.sqrt_nonneg E) (sub_nonneg.mpr hs)]
    have hErr : A * Real.sqrt E + δ * B * E ≤ d / 2 := by
      calc
        _ ≤ (A + δ * B) * Real.sqrt E := by
          rw [add_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hSE (by positivity))
        _ ≤ (A + δ * B + 1) * r := by
          exact mul_le_mul (le_add_of_nonneg_right zero_le_one) hEr (Real.sqrt_nonneg _)
            (by positivity)
        _ ≤ d / 2 := by
          have h := (le_div_iff₀ (by positivity : 0 < 2 * (A + δ * B + 1))).mp
            (min_le_right (1 : ℝ) (d / (2 * (A + δ * B + 1))))
          linarith only [h]
    have h₁ := mul_le_mul_of_nonneg_right hδB hMic
    have h₂ := mul_le_mul_of_nonneg_left hMacro hδ.le
    have h₃ := mul_le_mul_of_nonneg_right hErr (add_nonneg hMic hMac)
    have h₄ := mul_le_mul_of_nonneg_right (min_le_left (κ / 2) (δ * η)) hMic
    have h₅ := mul_le_mul_of_nonneg_right (min_le_right (κ / 2) (δ * η)) hMac
    linarith only [hMicro, h₁, h₂, h₃, h₄, h₅]

end KineticTheory.Boltzmann
