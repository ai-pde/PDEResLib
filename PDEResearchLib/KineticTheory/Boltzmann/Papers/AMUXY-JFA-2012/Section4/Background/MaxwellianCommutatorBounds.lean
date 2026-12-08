import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.MaxwellianDerivatives

/-! # Gaussian bounds for the background in the weight commutator

The far-velocity part of the weight commutator in Corollary 3.15 of [AMUXY12] uses two properties
of the background `μ^{1/2}`: a pointwise bound by `μ^{1/4}` and a clipped increment bound
`(m(v) - m(w))² ≲ min(|v - w|², 1) (μ(v)^{1/2} + μ(w)^{1/2})`. This file verifies both for every
derivative `m = ∂^{β₃} μ^{1/2}` appearing in (4.4), so that the commutator estimates also apply to
the differentiated backgrounds in Proposition 4.6.

## Main results

* `exists_maxwellianDerivative_commutator_bounds`: both bounds for `maxwellianDerivative`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open PDEResLib
open scoped SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "M" => stdMaxwellian 3
local notation "G" => backgroundGaussian

/-- Every Gaussian `G_a` with `a ≥ 1/8` is bounded by a fixed multiple of `μ^{1/4}`. -/
private theorem exists_backgroundGaussian_le_maxwellian_quarter :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 1 / 8 ≤ a → ∀ v : V,
      G a v ≤ C * M v ^ (1 / 4 : ℝ) := by
  let c := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨(c ^ (1 / 4 : ℝ))⁻¹, by positivity, fun a ha v => ?_⟩
  have he : M v ^ (1 / 4 : ℝ) = c ^ (1 / 4 : ℝ) * G (1 / 8) v := by
    rw [stdMaxwellian_def, Nat.cast_ofNat, Real.mul_rpow (by positivity) (Real.exp_nonneg _),
      ← Real.exp_mul]
    unfold c backgroundGaussian
    congr 2
    ring
  rw [he, ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hc _).ne', one_mul]
  unfold backgroundGaussian
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ha (sq_nonneg _)))

/-- A Maxwellian derivative and its clipped increment have the widths
needed in the far weight-commutator estimates: `|m(v)| ≤ A μ(v)^{1/4}` and
`(m(v) - m(w))² ≤ B min(|v - w|², 1) (μ(v)^{1/2} + μ(w)^{1/2})`. -/
theorem exists_maxwellianDerivative_commutator_bounds (directions : List V) :
    let m := maxwellianDerivative directions
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ (∀ v : V, |m v| ≤ A * M v ^ (1 / 4 : ℝ)) ∧
      (∀ v w : V, (m v - m w) ^ 2 ≤
        B * min (‖v - w‖ ^ 2) 1 * (M v ^ (1 / 2 : ℝ) + M w ^ (1 / 2 : ℝ))) := by
  intro m
  obtain ⟨D, hD, hm, hd⟩ := exists_maxwellianDerivative_bounds directions
  obtain ⟨C, hC, hG⟩ := exists_backgroundGaussian_le_maxwellian_quarter
  let A := D * C
  let B := D * Real.exp 1 * C
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨A, 2 * B ^ 2, mul_nonneg hD hC, by positivity, ?_, ?_⟩
  · intro v
    rw [← Real.norm_eq_abs]
    exact (hm v).trans ((mul_le_mul_of_nonneg_left (hG _ (by norm_num) v) hD).trans_eq
      (by unfold A; ring))
  · intro v w
    let δ := min ‖v - w‖ 1
    let q (v : V) := M v ^ (1 / 4 : ℝ)
    have hδ : 0 ≤ δ := le_min (norm_nonneg _) zero_le_one
    have hAmp : ‖m v - m w‖ ≤ B * δ * (q v + q w) := by
      refine (gaussianProfile_sub_le_min hD hm hd w v).trans ?_
      have hsum := add_le_add (hG (5 / 32) (by norm_num) w) (hG (5 / 32) (by norm_num) v)
      refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ D * Real.exp 1 * δ)).trans_eq ?_
      unfold B q
      ring
    have hδ₂ : δ ^ 2 = min (‖v - w‖ ^ 2) 1 := by
      rcases le_total ‖v - w‖ 1 with h | h
      · rw [show δ = _ from min_eq_left h,
          min_eq_left (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2)]
      · rw [show δ = 1 from min_eq_right h, one_pow,
          min_eq_right (by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one h 2)]
    have hq₂ (u : V) : q u ^ 2 = M u ^ (1 / 2 : ℝ) := by
      unfold q
      rw [← Real.rpow_natCast, ← Real.rpow_mul (stdMaxwellian_pos u).le]
      norm_num
    have hs := pow_le_pow_left₀ (norm_nonneg _) hAmp 2
    rw [Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, hδ₂] at hs
    refine hs.trans ?_
    rw [show 2 * B ^ 2 * min (‖v - w‖ ^ 2) 1 * (M v ^ (1 / 2 : ℝ) + M w ^ (1 / 2 : ℝ)) =
      (B ^ 2 * min (‖v - w‖ ^ 2) 1) * (2 * (q v ^ 2 + q w ^ 2)) by rw [hq₂, hq₂]; ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (q v - q w)])
      (mul_nonneg (sq_nonneg _) (le_min (sq_nonneg _) zero_le_one))

end KineticTheory.Boltzmann.AMUXY.JFA
