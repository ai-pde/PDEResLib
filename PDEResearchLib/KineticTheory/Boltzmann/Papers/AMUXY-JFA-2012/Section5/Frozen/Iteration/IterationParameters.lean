import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Iteration.FrozenIterationStep

/-!
# A common interval and contraction factor for the frozen iterates

This file chooses the parameters of the iteration as in the proof of Proposition 5.1 (p. 987), where
`C e^{CT} ε₀ ≤ η₀/4` and `C e^{CT} ε₀² ≤ 1/2`: the radius of the ball, the size of the data and the
length of the time interval are taken small enough that the initial linear solution lies in half the
ball and each correction contracts by at most `1/2`.

## Main results

* `exists_frozenIterationParameters_below`: the choice below a prescribed radius.
* `exists_frozenIterationParameters`: the choice without an upper bound on the radius.
-/

open MeasureTheory PDEResLib Set
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- The size of the data and the length of the interval can be chosen so
that the initial linear solution occupies half the energy ball, and the
difference correction contracts by a factor at most one half. -/
theorem exists_frozenIterationParameters_below {a C₂ C₃ c : ℝ}
    (ha : 0 ≤ a) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hc : 0 < c) {cap : ℝ} (hcap : 0 < cap) :
    ∃ r T δ : ℝ, 0 < r ∧ r ≤ cap ∧ r ≤ c / (C₂ + 1) ∧ r ≤ 1 ∧ 0 < T ∧ T ≤ 1 ∧ 0 < δ ∧
      let R := a + C₂ ^ 2 / c
      let B := √(Real.exp (2 * R) / (c * min 1 c))
      (a * T + C₂ ^ 2 / c * r ^ 2 ≤ R) ∧
      (B * (2 * C₂ * r + C₃ * √T) ≤ 1 / 2) ∧
      (δ ^ 2 * Real.exp (2 * R) / min 1 c ≤ (r / 2) ^ 2) := by
  let k := min 1 c
  let R := a + C₂ ^ 2 / c
  let B := √(Real.exp (2 * R) / (c * k))
  have hk : 0 < k := lt_min zero_lt_one hc
  have hB : 0 < B := Real.sqrt_pos.2 (by positivity)
  let r := min (min cap (min (c / (C₂ + 1)) 1)) (1 / (8 * B * (C₂ + 1)))
  let τ := min 1 (1 / (4 * B * (C₃ + 1)))
  let T := τ ^ 2
  let δ := r / (2 * (√(Real.exp (2 * R) / k) + 1))
  have hr : 0 < r := lt_min (lt_min hcap (lt_min (by positivity) zero_lt_one)) (by positivity)
  have hτ : 0 < τ := lt_min zero_lt_one (by positivity)
  have hr₁ : r ≤ 1 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτ₁ : τ ≤ 1 := min_le_left _ _
  have hT₁ : T ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hτ.le hτ₁ 2
  refine ⟨r, T, δ, hr, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), hr₁,
    by positivity, hT₁, by positivity, ?_, ?_, ?_⟩
  · refine add_le_add (mul_le_of_le_one_right ha hT₁) ?_
    refine mul_le_of_le_one_right (by positivity) ?_
    simpa only [one_pow] using pow_le_pow_left₀ hr.le hr₁ 2
  · have hr' := (le_div_iff₀ (by positivity : 0 < 8 * B * (C₂ + 1))).mp
      (show r ≤ 1 / (8 * B * (C₂ + 1)) from min_le_right _ _)
    have hτ' := (le_div_iff₀ (by positivity : 0 < 4 * B * (C₃ + 1))).mp
      (show τ ≤ 1 / (4 * B * (C₃ + 1)) from min_le_right _ _)
    change B * (2 * C₂ * r + C₃ * √(τ ^ 2)) ≤ 1 / 2
    rw [Real.sqrt_sq hτ.le]
    nlinarith only [hr', hτ', mul_nonneg hB.le hr.le, mul_nonneg hB.le hτ.le]
  · let S := √(Real.exp (2 * R) / k)
    have hS : 0 ≤ S := Real.sqrt_nonneg _
    have hδ : δ * S ≤ r / 2 := by
      change r / (2 * (S + 1)) * S ≤ _
      have hden : 0 < 2 * (S + 1) := by positivity
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hden).mpr
      nlinarith only [hr.le]
    have hδsq := pow_le_pow_left₀ (show 0 ≤ δ * S by positivity) hδ 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hδsq
    simpa only [mul_div_assoc] using hδsq

/-- The common interval and contraction factor without a prescribed upper bound on the radius. -/
theorem exists_frozenIterationParameters {a C₂ C₃ c : ℝ}
    (ha : 0 ≤ a) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hc : 0 < c) :
    ∃ r T δ : ℝ, 0 < r ∧ r ≤ c / (C₂ + 1) ∧ r ≤ 1 ∧ 0 < T ∧ T ≤ 1 ∧ 0 < δ ∧
      let R := a + C₂ ^ 2 / c
      let B := √(Real.exp (2 * R) / (c * min 1 c))
      (a * T + C₂ ^ 2 / c * r ^ 2 ≤ R) ∧
      (B * (2 * C₂ * r + C₃ * √T) ≤ 1 / 2) ∧
      (δ ^ 2 * Real.exp (2 * R) / min 1 c ≤ (r / 2) ^ 2) := by
  obtain ⟨r, T, δ, hr, _, hrc, hr₁, hT, hT₁, hδ, hRate, hDiff, hData⟩ :=
    exists_frozenIterationParameters_below ha hC₂ hC₃ hc zero_lt_one
  exact ⟨r, T, δ, hr, hrc, hr₁, hT, hT₁, hδ, hRate, hDiff, hData⟩

end KineticTheory.Boltzmann.AMUXY.JFA
