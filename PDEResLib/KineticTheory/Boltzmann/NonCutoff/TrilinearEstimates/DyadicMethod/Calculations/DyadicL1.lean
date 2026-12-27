import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.DyadicPartition

/-!
# The weighted \(L^1\) dyadic profile

Bounded overlap in the velocity partition lets the dyadic \(L^1\) norms
sum directly to a weighted moment.
-/

open MeasureTheory Besov.Cutoff
open scoped ENNReal

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The dyadic \(L^1\) sum is bounded by the inhomogeneous weighted \(L^1\)
norm. This uses bounded overlap and allows cutoffs of either sign. -/
theorem exists_tsum_weight_mul_eLpNorm_block_smul_one_le
    (χ : Besov.Cutoff E) (w : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : E → ℝ, Measurable f →
      ∑' j, weight w j * eLpNorm (fun x => χ.block j x * f x) 1 volume ≤
        C * eLpNorm (fun x => bracket x ^ w * f x) 1 volume := by
  let B := ENNReal.ofReal (4 ^ |w|) * ENNReal.ofReal (2 * χ.supNorm)
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ⟨3 * B, ENNReal.mul_ne_top (by norm_num) hB, ?_⟩
  intro f hf
  have hmBlock (j : ℕ) : AEStronglyMeasurable (fun x => χ.block j x * f x) volume :=
    ((χ.contDiff_block j).continuous.measurable.mul hf).aestronglyMeasurable
  have hmWeight : AEStronglyMeasurable (fun x => bracket x ^ w * f x) volume :=
    ((continuous_bracket_rpow w).measurable.mul hf).aestronglyMeasurable
  simp_rw [fun j => eLpNorm_one_eq_lintegral_eNorm (hmBlock j), eLpNorm_one_eq_lintegral_eNorm hmWeight]
  have hfinite (j : ℕ) : weight w j ≠ ⊤ := ENNReal.ofReal_ne_top
  simp_rw [← lintegral_const_mul' _ _ (hfinite _)]
  have hm (j : ℕ) : AEMeasurable (fun x => weight w j * ‖χ.block j x * f x‖ₑ)
      (volume : Measure E) :=
    (measurable_const.mul (((χ.contDiff_block j).continuous.measurable.mul hf).enorm)).aemeasurable
  rw [← lintegral_tsum hm, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) hB)]
  refine lintegral_mono fun x => ?_
  obtain ⟨k, hk, -⟩ := χ.exists_window x
  rw [tsum_eq_sum (s := window k) fun j hj => by
    have hz : χ.block j x = 0 := by
      by_contra h
      exact hj (hk j h)
    simp [hz]]
  calc
    _ ≤ ∑ j ∈ window k, B * ‖bracket x ^ w * f x‖ₑ := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hz : χ.block j x = 0
      · simp [hz]
      have hweight : weight w j ≤
          ENNReal.ofReal (4 ^ |w|) * ENNReal.ofReal (bracket x ^ w) := by
        rw [weight, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (two_rpow_le_of_block_ne_zero χ w hz)
      have hcut : ‖χ.block j x‖ₑ ≤ ENNReal.ofReal (2 * χ.supNorm) := by
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (χ.abs_block_le j x)
      simp only [enorm_mul, Real.enorm_eq_ofReal (bracket_rpow_pos x w).le]
      refine (mul_le_mul' hweight (mul_le_mul' hcut le_rfl)).trans_eq ?_
      dsimp only [B]
      ac_rfl
    _ = ((window k).card : ℝ≥0∞) * (B * ‖bracket x ^ w * f x‖ₑ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * B * ‖bracket x ^ w * f x‖ₑ := by
      rw [mul_assoc (3 : ℝ≥0∞)]
      exact mul_le_mul_left (by exact_mod_cast card_window_le k) _

end PDEResLib
