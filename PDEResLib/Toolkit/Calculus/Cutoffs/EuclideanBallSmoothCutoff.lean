import PDEResLib.Toolkit.Calculus.Cutoffs.SmoothStepDerivatives
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth radial cutoffs on Euclidean balls with the gradient bound `|Dη| ≤ C/R`

For `x₀ ∈ ℝⁿ = EuclideanSpace ℝ (Fin n)` and `R > 0` the cutoff

  `η(x) = H((9 − 4‖x − x₀‖²/R²)/5)`,   `H = Real.smoothTransition`,

is `C^∞`, takes values in `[0,1]`, equals `1` on `B_R(x₀)`, vanishes outside
`closedBall x₀ (3R/2) ⊆ B_{2R}(x₀)`, and its partial derivatives satisfy
`|∂ᵢη(x)| ≤ C / R` with a constant `C` depending only on `H` (not on `n`, `x₀`, `R`):
`EuclideanBallCutoff.exists_deriv_bound`. This is the standard cutoff `η ≡ 1` on `B_R`,
`supp η ⊆ B_{2R}`, `|Dη| ≤ C/R` of Caccioppoli-type estimates.
-/

open Set Filter Topology Function
open scoped ContDiff

namespace EuclideanBallCutoff

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "H" => Real.smoothTransition

/-- The argument `g(x) = (9 − 4‖x − x₀‖²/R²)/5` of the cutoff. -/
noncomputable def arg (x₀ : E) (R : ℝ) (x : E) : ℝ := (9 - 4 * ‖x - x₀‖ ^ 2 / R ^ 2) / 5

/-- The smooth cutoff `η = H ∘ g`: `1` on `B_R(x₀)`, `0` outside `closedBall x₀ (3R/2)`. -/
noncomputable def cutoff (x₀ : E) (R : ℝ) (x : E) : ℝ := H (arg x₀ R x)

/-- The argument `arg x₀ R` of the smooth step in the cutoff is smooth. -/
theorem contDiff_arg (x₀ : E) (R : ℝ) : ContDiff ℝ ∞ (arg x₀ R) := by
  unfold arg
  have h1 : ContDiff ℝ ∞ (fun x : E ↦ ‖x - x₀‖ ^ 2) :=
    ContDiff.norm_sq ℝ (contDiff_id.sub contDiff_const)
  exact (contDiff_const.sub ((contDiff_const.mul h1).div_const _)).div_const _

/-- `cutoff x₀ R` is smooth. -/
theorem contDiff_cutoff (x₀ : E) (R : ℝ) : ContDiff ℝ ∞ (cutoff x₀ R) :=
  Real.smoothTransition.contDiff.comp (contDiff_arg x₀ R)

/-- `cutoff x₀ R x` is nonnegative. -/
theorem cutoff_nonneg (x₀ : E) (R : ℝ) (x : E) : 0 ≤ cutoff x₀ R x :=
  Real.smoothTransition.nonneg _

/-- `cutoff x₀ R x` is bounded above by `1`. -/
theorem cutoff_le_one (x₀ : E) (R : ℝ) (x : E) : cutoff x₀ R x ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The cutoff takes values in `[0, 1]`. -/
theorem cutoff_mem_Icc (x₀ : E) (R : ℝ) (x : E) : cutoff x₀ R x ∈ Icc (0 : ℝ) 1 :=
  ⟨cutoff_nonneg x₀ R x, cutoff_le_one x₀ R x⟩

/-- `η = 1` on the ball `B_R(x₀)`. -/
theorem cutoff_eq_one {x₀ : E} {R : ℝ} (hR : 0 < R) {x : E} (hx : x ∈ Metric.ball x₀ R) :
    cutoff x₀ R x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have h1 : ‖x - x₀‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
  have hR2 : 0 < R ^ 2 := by positivity
  unfold arg
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5), le_sub_comm, div_le_iff₀ hR2]
  nlinarith

/-- `η = 0` outside `closedBall x₀ (3R/2)`. -/
theorem cutoff_eq_zero {x₀ : E} {R : ℝ} (hR : 0 < R) {x : E} (hx : 3 * R / 2 ≤ ‖x - x₀‖) :
    cutoff x₀ R x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h1 : (3 * R / 2) ^ 2 ≤ ‖x - x₀‖ ^ 2 := by
    have : 0 ≤ 3 * R / 2 := by positivity
    nlinarith
  have hR2 : 0 < R ^ 2 := by positivity
  unfold arg
  rw [div_nonpos_iff]
  right
  refine ⟨?_, by norm_num⟩
  rw [sub_nonpos, le_div_iff₀ hR2]
  nlinarith

/-- If `0 < R`, then the support of `cutoff x₀ R` is contained in `Metric.closedBall x₀ (3 * R /
2)`. -/
theorem support_cutoff_subset {x₀ : E} {R : ℝ} (hR : 0 < R) :
    support (cutoff x₀ R) ⊆ Metric.closedBall x₀ (3 * R / 2) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra h
  exact hx (cutoff_eq_zero hR (le_of_lt (not_le.mp h)))

/-- If `0 < R`, then the topological support of `cutoff x₀ R` is contained in `Metric.closedBall
x₀ (3 * R / 2)`. -/
theorem tsupport_cutoff_subset {x₀ : E} {R : ℝ} (hR : 0 < R) :
    tsupport (cutoff x₀ R) ⊆ Metric.closedBall x₀ (3 * R / 2) :=
  closure_minimal (support_cutoff_subset hR) Metric.isClosed_closedBall

/-- The cutoff `cutoff x₀ R` is supported in the open ball `B(x₀, 2R)`. -/
theorem tsupport_cutoff_subset_ball {x₀ : E} {R : ℝ} (hR : 0 < R) :
    tsupport (cutoff x₀ R) ⊆ Metric.ball x₀ (2 * R) :=
  (tsupport_cutoff_subset hR).trans (Metric.closedBall_subset_ball (by linarith))

/-- If `0 < R`, then `cutoff x₀ R` has compact support. -/
theorem hasCompactSupport_cutoff {x₀ : E} {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (cutoff x₀ R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ _)
    (support_cutoff_subset hR)

/-- The derivative of the argument `g`. -/
theorem hasFDerivAt_arg (x₀ : E) {R : ℝ} (hR : R ≠ 0) (x : E) :
    HasFDerivAt (arg x₀ R)
      ((-(4 / R ^ 2) / 5) • ((2 : ℝ) • (innerSL ℝ (x - x₀)))) x := by
  have h1 := ((hasFDerivAt_id x).sub_const x₀).norm_sq
  have h2 := (h1.const_mul (4 / (5 * R ^ 2) : ℝ)).const_sub (9 / 5 : ℝ)
  have heq : arg x₀ R = fun y ↦ 9 / 5 - 4 / (5 * R ^ 2) * ‖y - x₀‖ ^ 2 := by
    funext y; unfold arg; field_simp
  rw [heq]
  refine HasFDerivAt.congr_fderiv h2 ?_
  ext v
  simp only [div_eq_mul_inv, mul_inv_rev, id_eq, map_sub, ContinuousLinearMap.comp_id, neg_apply,
    smul_apply, sub_apply, coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, neg_mul,
    neg_smul, neg_inj, mul_eq_mul_right_iff, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
  left; ring

/-- Chain rule for the cutoff. -/
theorem hasFDerivAt_cutoff (x₀ : E) {R : ℝ} (hR : R ≠ 0) (x : E) :
    HasFDerivAt (cutoff x₀ R)
      (deriv H (arg x₀ R x) • ((-(4 / R ^ 2) / 5) • ((2 : ℝ) • (innerSL ℝ (x - x₀))))) x :=
  (SmoothStep.hasDerivAt (arg x₀ R x)).comp_hasFDerivAt x (hasFDerivAt_arg x₀ hR x)

/-- **Gradient bound**: `|∂ᵢη(x)| ≤ C / R` with `C = 12 M / 5`, `M` a bound for `|H'|`. -/
theorem abs_fderiv_cutoff_le {M : ℝ} (hM : ∀ t, |deriv H t| ≤ M) (x₀ : E) {R : ℝ} (hR : 0 < R)
    (x : E) (i : Fin n) :
    |fderiv ℝ (cutoff x₀ R) x (EuclideanSpace.single i (1 : ℝ))| ≤ (12 * M / 5) / R := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [(hasFDerivAt_cutoff x₀ hR.ne' x).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  rw [abs_mul, abs_mul, abs_mul]
  by_cases hx : ‖x - x₀‖ ≤ 3 * R / 2
  · have hin : |inner ℝ (x - x₀) (EuclideanSpace.single i (1 : ℝ))| ≤ ‖x - x₀‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
      rw [this, mul_one]
    have hR2 : 0 < R ^ 2 := by positivity
    have h4 : |(-(4 / R ^ 2) / 5 : ℝ)| = 4 / R ^ 2 / 5 := by
      rw [abs_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by norm_num))]
      ring
    rw [h4, abs_two]
    have hc : 0 ≤ 4 / R ^ 2 / 5 * 2 := by positivity
    calc |deriv H (arg x₀ R x)| *
      (4 / R ^ 2 / 5 * (2 * |inner ℝ (x - x₀) (EuclideanSpace.single i (1 : ℝ))|))
        ≤ M * (4 / R ^ 2 / 5 * (2 * (3 * R / 2))) := by
          apply mul_le_mul (hM _) _ (by positivity) hM0
          rw [← mul_assoc, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (hin.trans hx) hc
      _ = (12 * M / 5) / R := by field_simp; ring
  · rw [not_le] at hx
    have h0 : deriv H (arg x₀ R x) = 0 := by
      apply SmoothStep.deriv_eq_zero_of_neg
      have h1 : (3 * R / 2) ^ 2 < ‖x - x₀‖ ^ 2 := by
        have : 0 ≤ 3 * R / 2 := by positivity
        nlinarith
      have hR2 : 0 < R ^ 2 := by positivity
      unfold arg
      rw [div_neg_iff]
      right
      refine ⟨?_, by norm_num⟩
      rw [sub_neg, lt_div_iff₀ hR2]
      nlinarith
    rw [h0, abs_zero, zero_mul]
    exact div_nonneg (by linarith) hR.le

/-- **Existence of a universal gradient constant**: there is `C ≥ 0` (depending only on the smooth
step `H`) such that `|∂ᵢ (cutoff x₀ R) x| ≤ C / R` for all `x₀`, `R > 0`, `x`, `i`. -/
theorem exists_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x₀ : E) (R : ℝ), 0 < R → ∀ (x : E) (i : Fin n),
      |fderiv ℝ (cutoff x₀ R) x (EuclideanSpace.single i (1 : ℝ))| ≤ C / R := by
  obtain ⟨M, hM0, hM⟩ := SmoothStep.exists_bound_deriv
  exact ⟨12 * M / 5, by positivity, fun x₀ R hR x i ↦ abs_fderiv_cutoff_le hM x₀ hR x i⟩

end EuclideanBallCutoff
