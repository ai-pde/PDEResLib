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

/-- The argument of the cutoff in the form `a - b ‖x - x₀‖²`. -/
private theorem arg_eq (x₀ : E) (R : ℝ) :
    arg x₀ R = fun x ↦ 9 / 5 - 4 / (5 * R ^ 2) * ‖x - x₀‖ ^ 2 := by
  funext x
  rw [arg]
  ring

/-- The smooth cutoff `η = H ∘ g`: `1` on `B_R(x₀)`, `0` outside `closedBall x₀ (3R/2)`. -/
noncomputable def cutoff (x₀ : E) (R : ℝ) (x : E) : ℝ := H (arg x₀ R x)

/-- The argument `arg x₀ R` of the smooth step in the cutoff is smooth. -/
theorem contDiff_arg (x₀ : E) (R : ℝ) : ContDiff ℝ ∞ (arg x₀ R) :=
  (contDiff_const.sub ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const
    _)).div_const _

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
  have h := (((hasFDerivAt_id x).sub_const x₀).norm_sq.const_mul (4 / (5 * R ^ 2))).const_sub
    (9 / 5 : ℝ)
  have _ := hR
  rw [arg_eq]
  refine h.congr_fderiv ?_
  ext v
  simp
  ring

/-- Chain rule for the cutoff. -/
theorem hasFDerivAt_cutoff (x₀ : E) {R : ℝ} (hR : R ≠ 0) (x : E) :
    HasFDerivAt (cutoff x₀ R)
      (deriv H (arg x₀ R x) • ((-(4 / R ^ 2) / 5) • ((2 : ℝ) • (innerSL ℝ (x - x₀))))) x :=
  (SmoothStep.hasDerivAt (arg x₀ R x)).comp_hasFDerivAt x (hasFDerivAt_arg x₀ hR x)

/-- **Gradient bound**: `|∂ᵢη(x)| ≤ C / R` with `C = 12 M / 5`, `M` a bound for `|H'|`. -/
theorem abs_fderiv_cutoff_le {M : ℝ} (hM : ∀ t, |deriv H t| ≤ M) (x₀ : E) {R : ℝ} (hR : 0 < R)
    (x : E) (i : Fin n) :
    |fderiv ℝ (cutoff x₀ R) x (EuclideanSpace.single i (1 : ℝ))| ≤ (12 * M / 5) / R := by
  have h := SmoothStep.norm_fderiv_comp_sub_mul_norm_sq_le (a := 9 / 5) (b := 4 / (5 * R ^ 2))
    (r := 3 * R / 2) hM (by positivity) (by positivity) (by field_simp; norm_num) x₀ x
  rw [← show cutoff x₀ R = fun y ↦ H (9 / 5 - 4 / (5 * R ^ 2) * ‖y - x₀‖ ^ 2) from
    funext fun y ↦ congrArg H (congrFun (arg_eq x₀ R) y)] at h
  calc _ ≤ ‖fderiv ℝ (cutoff x₀ R) x‖ := by
        simpa using (fderiv ℝ (cutoff x₀ R) x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
    _ ≤ _ := h.trans_eq (by field_simp; ring)

/-- **Existence of a universal gradient constant**: there is `C ≥ 0` (depending only on the smooth
step `H`) such that `|∂ᵢ (cutoff x₀ R) x| ≤ C / R` for all `x₀`, `R > 0`, `x`, `i`. -/
theorem exists_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x₀ : E) (R : ℝ), 0 < R → ∀ (x : E) (i : Fin n),
      |fderiv ℝ (cutoff x₀ R) x (EuclideanSpace.single i (1 : ℝ))| ≤ C / R := by
  obtain ⟨M, hM0, hM⟩ := SmoothStep.exists_bound_deriv
  exact ⟨12 * M / 5, by positivity, fun x₀ R hR x i ↦ abs_fderiv_cutoff_le hM x₀ hR x i⟩

end EuclideanBallCutoff
