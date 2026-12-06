import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Frequency-gap bounds for the block rates in He, §2.3

The low and high frequency weights can be split between the two Sobolev
norms, leaving a geometric factor in the ratio of the two frequencies.
-/

namespace KineticTheory.Boltzmann.NonCutoff

/-- Assign the two frequency weights to their respective blocks and retain
the requested gap exponent. The Sobolev orders can have either sign. -/
theorem rpow_mul_rpow_neg_le_sobolev_weights_mul_gap {L N u v a b δ : ℝ}
    (hL : 1 ≤ L) (hLN : L ≤ N) (hδ : δ ≤ v + b) (hord : u - v ≤ a + b) :
    L ^ u * N ^ (-v) ≤ L ^ a * N ^ b * (L / N) ^ δ := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hNp : 0 < N := hLp.trans_le hLN
  let t := v + b
  let e := u - v - (a + b)
  have hgap := Real.rpow_le_rpow_of_exponent_ge (div_pos hLp hNp)
    ((div_le_one hNp).2 hLN) hδ
  have hexp : L ^ u * N ^ (-v) =
      L ^ e * (L ^ a * N ^ b) * (L / N) ^ t := by
    rw [Real.div_rpow hLp.le hNp.le, div_eq_mul_inv, ← Real.rpow_neg hNp.le]
    calc
      _ = L ^ (e + a + t) * N ^ (b + -t) := by
        rw [show e + a + t = u by dsimp [e, t]; ring,
          show b + -t = -v by dsimp [t]; ring]
      _ = _ := by rw [Real.rpow_add hLp, Real.rpow_add hLp, Real.rpow_add hNp]; ring
  have he : L ^ e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (sub_nonpos.mpr hord)
  rw [hexp]
  calc
    _ ≤ 1 * (L ^ a * N ^ b) * (L / N) ^ t := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left hgap (by positivity)

/-- At dyadic frequency scales, the ratio left by the block estimates is
a geometric weight in the integer gap. -/
theorem dyadic_ratio_rpow_eq_pow_gap (j k : ℕ) (δ : ℝ) :
    (((2 : ℝ) ^ j) / ((2 : ℝ) ^ (j + k))) ^ δ = ((2 : ℝ) ^ (-δ)) ^ k := by
  rw [pow_add (2 : ℝ), div_mul_eq_div_div, div_self (by positivity), one_div]
  rw [Real.inv_rpow (by positivity), Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), inv_pow]
  congr 1
  rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast ((2 : ℝ) ^ δ) k,
    ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
    ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_comm]


end KineticTheory.Boltzmann.NonCutoff
