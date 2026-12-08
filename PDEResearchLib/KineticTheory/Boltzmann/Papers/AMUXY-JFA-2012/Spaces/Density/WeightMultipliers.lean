import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.WeakDerivatives
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Bounded velocity multipliers for cutoff and convolution

The weights `⟨v⟩^p` of the energy spaces of [AMUXY12] are used as multipliers in the density
argument. For `p ≤ 0` the weight is bounded and globally Lipschitz; for `p > 0` it agrees on every
ball with a bounded Lipschitz function. Both facts feed the multiplier estimates of
`ComponentNorm`.

## Main results

* `lipschitzWith_bracket_rpow_nonpos`: `v ↦ ⟨v⟩^p` is `|p|`-Lipschitz for `p ≤ 0`.
* `exists_bounded_lipschitz_eq_bracket_rpow`: on `|v| ≤ R`, `⟨v⟩^p` equals a bounded Lipschitz
  function.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib TopologicalSpace
open scoped ContDiff NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Bracket powers with nonpositive exponent are globally Lipschitz, with constant `|p|`. -/
theorem lipschitzWith_bracket_rpow_nonpos {p : ℝ} (hp : p ≤ 0) :
    LipschitzWith ‖p‖₊ (fun v : Vel 3 => bracket v ^ p) := by
  refine lipschitzWith_of_nnnorm_fderiv_le
    ((contDiff_bracket_rpow p).differentiable (by simp)) fun v => ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm, Real.norm_eq_abs,
    ContinuousLinearMap.opNorm_le_iff (abs_nonneg p)]
  intro w
  rw [fderiv_bracket_rpow, Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
    abs_of_pos (bracket_rpow_pos _ _), abs_of_pos (bracket_pos _)]
  have h₁ : bracket v ^ (p - 1) ≤ 1 := by
    simpa only [Real.rpow_zero] using (bracket_rpow_mono (ξ := v) (b := 0) (by linarith))
  have h₂ : |inner ℝ v w| / bracket v ≤ ‖w‖ :=
    (div_le_iff₀ (bracket_pos _)).mpr ((abs_real_inner_le_norm _ _).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (norm_le_bracket _) (norm_nonneg _)))
  calc
    _ ≤ (|p| * 1) * (|inner ℝ v w| / bracket v) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
        (div_nonneg (abs_nonneg _) (bracket_pos _).le)
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)

/-- On a fixed closed ball, a real bracket power agrees with a bounded Lipschitz multiplier. -/
theorem exists_bounded_lipschitz_eq_bracket_rpow (p R : ℝ) (hR : 0 ≤ R) :
    ∃ q : Vel 3 → ℝ, ∃ A L : ℝ≥0, (∀ v, |q v| ≤ A) ∧ LipschitzWith L q ∧
      ∀ v, ‖v‖ ≤ R → q v = bracket v ^ p := by
  let χ : ContDiffBump (0 : Vel 3) :=
    ⟨R + 1, R + 2, by linarith, by linarith⟩
  let q (v : Vel 3) := χ v * bracket v ^ p
  have hq : ContDiff ℝ ∞ q := χ.contDiff.mul (contDiff_bracket_rpow _)
  have hqc : HasCompactSupport q := χ.hasCompactSupport.mul_right
  obtain ⟨A, hA⟩ := hq.continuous.bounded_above_of_compact_support hqc
  obtain ⟨L, hL⟩ := (hq.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hqc.fderiv (𝕜 := ℝ))
  refine ⟨q, A.toNNReal, L.toNNReal, fun v => ?_, ?_, fun v hv => ?_⟩
  · rw [Real.coe_toNNReal', ← Real.norm_eq_abs]
    exact (hA v).trans (le_max_left _ _)
  · refine lipschitzWith_of_nnnorm_fderiv_le (hq.differentiable (by simp)) fun v => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    exact (hL v).trans (le_max_left _ _)
  · have h : v ∈ closedBall (0 : Vel 3) χ.rIn :=
      mem_closedBall_zero_iff.mpr (hv.trans (by change R ≤ R + 1; linarith))
    simp only [q, χ.one_of_mem_closedBall h, one_mul]

end KineticTheory.Boltzmann.AMUXY.JFA
