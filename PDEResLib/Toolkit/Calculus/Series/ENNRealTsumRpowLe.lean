import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# `ℓ¹ ⊂ ℓ^r` for nonnegative sequences, in `ℝ≥0∞`

For any family `a : ι → ℝ≥0∞` and any real exponent `r ≥ 1`,

* `ENNRealSequence.tsum_rpow_le_rpow_tsum` : `∑ aᵢ^r ≤ (∑ aᵢ)^r`;
* `ENNRealSequence.rpow_inv_tsum_rpow_le_tsum` : `(∑ aᵢ^r)^{1/r} ≤ ∑ aᵢ`, i.e. `‖a‖_{ℓ^r} ≤ ‖a‖_{ℓ¹}`.

No summability hypothesis is needed in `ℝ≥0∞`. The finite-family step is the superadditivity
`a^r + b^r ≤ (a + b)^r` (`ENNReal.add_rpow_le_rpow_add`); the infinite sum is the supremum of the
finite partial sums (`ENNReal.tsum_eq_iSup_sum`). The square case `r = 2` is
`ENNRealSequence.tsum_sq_le_sq_tsum` (module `ENNRealTsumSqLe`).

Typical use: the `L^q`-norm of a function with countably many disjointly supported pieces is
controlled by the sum of the `L^q`-norms of the pieces (`∫ |∑ gᵢ|^q = ∑ ∫ |gᵢ|^q ≤ (∑ ‖gᵢ‖_q)^q`).
-/

open scoped ENNReal

namespace ENNRealSequence

/-- Finite-sum superadditivity of `x ↦ x^r` (`r ≥ 1`) in `ℝ≥0∞`: `∑_{i∈s} aᵢ^r ≤ (∑_{i∈s} aᵢ)^r`. -/
theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) {r : ℝ} (hr : 1 ≤ r) :
    ∑ i ∈ s, a i ^ r ≤ (∑ i ∈ s, a i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    calc a i ^ r + ∑ j ∈ s, a j ^ r
        ≤ a i ^ r + (∑ j ∈ s, a j) ^ r := by gcongr
      _ ≤ (a i + ∑ j ∈ s, a j) ^ r := ENNReal.add_rpow_le_rpow_add _ _ hr

/-- `∑ aᵢ^r ≤ (∑ aᵢ)^r` in `ℝ≥0∞` for `r ≥ 1`. -/
theorem tsum_rpow_le_rpow_tsum {ι : Type*} (a : ι → ℝ≥0∞) {r : ℝ} (hr : 1 ≤ r) :
    ∑' i, a i ^ r ≤ (∑' i, a i) ^ r := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => (sum_rpow_le_rpow_sum s a hr).trans ?_
  exact ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum s) (zero_le_one.trans hr)

/-- `(∑ aᵢ^r)^{1/r} ≤ ∑ aᵢ` in `ℝ≥0∞` for `r ≥ 1` (`ℓ¹ ⊂ ℓ^r`). -/
theorem rpow_inv_tsum_rpow_le_tsum {ι : Type*} (a : ι → ℝ≥0∞) {r : ℝ} (hr : 1 ≤ r) :
    (∑' i, a i ^ r) ^ (1 / r) ≤ ∑' i, a i := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  calc (∑' i, a i ^ r) ^ (1 / r) ≤ ((∑' i, a i) ^ r) ^ (1 / r) :=
        ENNReal.rpow_le_rpow (tsum_rpow_le_rpow_tsum a hr) (by positivity)
    _ = ∑' i, a i := by rw [one_div, ENNReal.rpow_rpow_inv hr0]

end ENNRealSequence
