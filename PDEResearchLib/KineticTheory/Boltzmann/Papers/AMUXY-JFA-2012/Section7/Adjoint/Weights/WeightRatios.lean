import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Modulation

/-! # Relative bracket weight bounds for small translations

Peetre-type bounds for the bracket `⟨x⟩ = (1 + |x|²)^{1/2}` under a short displacement `|d| ≤ 1/2`.
They are used to translate weighted phase fields (`EnergyTranslation.lean`) and to bound translation
defects (`TranslationForm.lean`).

## Main results

* `bracketRpow_shift_ratio_le`: `⟨x + d⟩^r / ⟨x⟩^r ≤ 2^{|r|}`.
* `exists_bracketRpow_shift_sub_le`: `|⟨x + d⟩^r - ⟨x⟩^r| ≤ C ⟨x⟩^r |d|`.
-/

open Metric PDEResLib Set
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The ratio `⟨x + d⟩^r / ⟨x⟩^r` of the weights at the two ends of a short displacement is at most
`2^{|r|}`. It follows from `bracket_rpow_le_of_near`, since `|d| ≤ 1/2 ≤ ⟨x + d⟩`. -/
theorem bracketRpow_shift_ratio_le (r : ℝ) (x d : E) (hd : ‖d‖ ≤ 1 / 2) :
    bracket (x + d) ^ r / bracket x ^ r ≤ 2 ^ |r| := by
  apply (div_le_iff₀ (bracket_rpow_pos _ _)).2
  apply bracket_rpow_le_of_near
  have h : ‖x - (x + d)‖ = ‖d‖ := by rw [sub_add_cancel_left, norm_neg]
  rw [h]
  linarith [one_le_bracket (x + d)]

/-- The difference of translated bracket weights is first order in the displacement, with the
original weight as a factor: `|⟨x + d⟩^r - ⟨x⟩^r| ≤ C ⟨x⟩^r |d|`. It follows from the mean value
inequality on the segment `[x, x + d]`, on which `⟨·⟩^r` is comparable to `⟨x⟩^r`. -/
theorem exists_bracketRpow_shift_sub_le (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x d : E), ‖d‖ ≤ 1 / 2 →
      ‖bracket (x + d) ^ r - bracket x ^ r‖ ≤ C * bracket x ^ r * ‖d‖ := by
  obtain ⟨A, hA⟩ := exists_norm_iteratedFDeriv_bracket_rpow_le (E := E) 1 r
  let C := max A 0 * 2 ^ |r|
  refine ⟨C, by positivity, fun x d hd => ?_⟩
  let S := closedBall x (1 / 2)
  have hD (y : E) (hy : y ∈ S) :
      ‖fderiv ℝ (fun v : E => bracket v ^ r) y‖ ≤ C * bracket x ^ r := by
    have hNear : ‖y - x‖ ≤ 1 / 2 := by exact mem_closedBall_iff_norm.mp hy
    have hW : bracket y ^ r ≤ 2 ^ |r| * bracket x ^ r := by
      have hx : ‖x - y‖ ≤ bracket y / 2 := by
        rw [norm_sub_rev]
        linarith [one_le_bracket y]
      exact bracket_rpow_le_of_near hx r
    have hi := hA 1 le_rfl y
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at hi
    exact hi.trans ((mul_le_mul_of_nonneg_right (le_max_left A 0) (bracket_rpow_pos _ _).le).trans
      ((mul_le_mul_of_nonneg_left hW (le_max_right _ _)).trans_eq (by simp only [C]; ring)))
  have hx : x ∈ S := mem_closedBall_self (by norm_num)
  have hy : x + d ∈ S := by
    exact mem_closedBall_iff_norm.mpr (by simpa only [add_sub_cancel_left] using hd)
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun y _ => (hasFDerivAt_bracket_rpow r y).differentiableAt) hD
    (convex_closedBall x (1 / 2)) hx hy
  simpa only [add_sub_cancel_left] using h

end KineticTheory.Boltzmann.AMUXY.JFA
