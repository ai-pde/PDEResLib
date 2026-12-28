import PDEResLib.Toolkit.Calculus.Series.DyadicGeometricSums
import PDEResLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.Dyadic

/-!
# Partial sums of dyadic weights

Increasing, constant, and decreasing powers give three different bounds for
a partial sum with its upper limit tied to a dyadic scale.
-/

open scoped ENNReal

namespace Besov.Cutoff

/-- A partial sum of dyadic weights grows like the largest weight for positive
order, is bounded for negative order, and is bounded by any positive power
of the upper scale at order zero. -/
theorem exists_sum_range_weight_le (β δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j : ℕ,
      ∑ k ∈ Finset.range (j + 1), weight β k ≤
        C * weight (if 0 < β then β else if β = 0 then δ else 0) j := by
  have hpos (a : ℝ) (ha : 0 < a) :
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j : ℕ,
        ∑ k ∈ Finset.range (j + 1), weight a k ≤ C * weight a j := by
    let R := (2 : ℝ) ^ a
    have hR : 1 < R := Real.one_lt_rpow (by norm_num) ha
    have hcoeff : 0 ≤ R / (R - 1) := by positivity
    refine ⟨ENNReal.ofReal (R / (R - 1)), ENNReal.ofReal_ne_top, fun j ↦ ?_⟩
    have hpow (k : ℕ) : (2 : ℝ) ^ (a * k) = ((2 : ℝ) ^ k) ^ a := by
      rw [mul_comm a, Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast]
    simp only [weight]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
      ← ENNReal.ofReal_mul hcoeff]
    simp_rw [hpow]
    apply ENNReal.ofReal_le_ofReal
    refine (DyadicSums.sum_range_pow_rpow_le ha (j + 1)).trans_eq ?_
    rw [pow_succ, Real.mul_rpow (by positivity) (by positivity)]
    dsimp [R]
    ring
  by_cases hβ : 0 < β
  · simpa only [ite_eq_left hβ] using hpos β hβ
  by_cases hz : β = 0
  · obtain ⟨C, hC, hbound⟩ := hpos δ hδ
    refine ⟨C, hC, fun j ↦ ?_⟩
    simp only [ite_eq_right hβ, ite_eq_left hz]
    exact (Finset.sum_le_sum fun k _ ↦
      weight_mono (show β ≤ δ from hz ▸ hδ.le) k).trans (hbound j)
  · have hneg : β < 0 := lt_of_le_of_ne (le_of_not_gt hβ) hz
    let r := ENNReal.ofReal ((2 : ℝ) ^ β)
    have hr : r < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg)
    refine ⟨(1 - r)⁻¹, ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr).ne', fun j ↦ ?_⟩
    simp only [ite_eq_right hβ, ite_eq_right hz, weight_zero, mul_one]
    have he (k : ℕ) : weight β k = r ^ k := by
      rw [weight, Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast,
        ENNReal.ofReal_pow (by positivity)]
    simp only [he]
    rw [← ENNReal.tsum_geometric]
    exact sum_le_tsum _

end Besov.Cutoff
