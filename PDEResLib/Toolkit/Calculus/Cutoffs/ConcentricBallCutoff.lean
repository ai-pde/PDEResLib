import PDEResLib.Toolkit.Calculus.Cutoffs.SmoothStepDerivatives
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Cutoff functions between concentric balls with a gradient bound

On a finite-dimensional real inner-product space `E`, for `0 ≤ ρ < r` and every center `x₀` there
is a smooth function `ζ` with compact support in `B(x₀, r)`, `ζ = 1` on `B(x₀, ρ)`, `0 ≤ ζ ≤ 1` and
`‖Dζ‖ ≤ C₀ / (r - ρ)`, with a universal constant `C₀` (independent of `E`, `x₀`, `ρ`, `r`). These
are the cutoffs of Caccioppoli inequalities and De Giorgi–Nash–Moser iterations.

## Main results

* `PDEResLib.exists_cutoff_ball`: the cutoffs, `ζ(x) = σ((r₁² - ‖x - x₀‖²) / (r₁² - ρ²))` with
  `r₁ = (ρ + r)/2` and Mathlib's smooth transition `σ = Real.smoothTransition`.
* `PDEResLib.exists_cutoff_half_ball`: in any finite-dimensional normed space, cutoffs between
  `B(x₀, r/2)` and `B(x₀, r)` with `‖Dζ‖ ≤ M / r`.
* `PDEResLib.exists_bound_deriv_smoothTransition`: `σ'` is bounded.
-/

open Set Metric
open scoped ContDiff

namespace PDEResLib

/-- The derivative of Mathlib's smooth transition function is bounded. -/
theorem exists_bound_deriv_smoothTransition :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv Real.smoothTransition t| ≤ M :=
  SmoothStep.exists_bound_deriv

/-- **Cutoffs on balls of a normed space**: there is `M ≥ 0` such that for all `x₀ ∈ E`, `r > 0`
there is `ζ ∈ C^∞(E)` with `0 ≤ ζ ≤ 1`, `ζ = 1` on `B(x₀, r/2)`, `ζ = 0` outside `B(x₀, r)` and
`‖Dζ‖ ≤ M / r`. -/
theorem exists_cutoff_half_ball (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ M : ℝ, 0 ≤ M ∧ ∀ (x₀ : E) {r : ℝ}, 0 < r →
      ∃ ζ : E → ℝ, ContDiff ℝ ∞ ζ ∧ (∀ x, ζ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ ball x₀ (r / 2), ζ x = 1) ∧
        (∀ x ∉ ball x₀ r, ζ x = 0) ∧ ∀ x, ‖fderiv ℝ ζ x‖ ≤ M / r := by
  let η : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨M, hM⟩ := (η.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((η.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  refine ⟨M, (norm_nonneg _).trans (hM 0), fun x₀ r hr ↦ ⟨fun x ↦ η (r⁻¹ • (x - x₀)),
    η.contDiff.comp (contDiff_const.smul (contDiff_id.sub contDiff_const)),
    fun x ↦ ⟨η.nonneg, η.le_one⟩, fun x hx ↦ η.one_of_mem_closedBall ?_, fun x hx ↦
      η.zero_of_le_dist ?_, fun x ↦ ?_⟩⟩
  · rw [mem_ball_iff_norm] at hx
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]
    exact hx.le.trans_eq (by ring)
  · rw [mem_ball_iff_norm, not_lt] at hx
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, le_inv_mul_iff₀ hr]
    exact (mul_one r).trans_le hx
  · rw [fderiv_comp_sub (f := fun y ↦ η (r⁻¹ • y)), fderiv_comp_smul, norm_smul, norm_inv,
      Real.norm_of_nonneg hr.le, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hM _) hr.le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Cutoffs between concentric balls**: there is a universal `C₀ ≥ 0` such that for every
`x₀ ∈ E` and `0 ≤ ρ < r` there is `ζ ∈ C_c^∞(B(x₀, r))` with `ζ = 1` on `B(x₀, ρ)`, `0 ≤ ζ ≤ 1` and
`‖Dζ(x)‖ ≤ C₀ / (r - ρ)` for all `x`. -/
theorem exists_cutoff_ball :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (x₀ : E) {ρ r : ℝ}, 0 ≤ ρ → ρ < r →
      ∃ ζ : E → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ ball x₀ r ∧
        (∀ x ∈ ball x₀ ρ, ζ x = 1) ∧ (∀ x, ζ x ∈ Icc (0 : ℝ) 1) ∧
        ∀ x, ‖fderiv ℝ ζ x‖ ≤ C₀ / (r - ρ) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_smoothTransition
  refine ⟨4 * M, by positivity, fun x₀ ρ r hρ hρr ↦ ?_⟩
  obtain ⟨r₁, hr₁⟩ : ∃ r₁, r₁ = (ρ + r) / 2 := ⟨_, rfl⟩
  have hden : 0 < r₁ ^ 2 - ρ ^ 2 := by nlinarith
  set c := (r₁ ^ 2 - ρ ^ 2)⁻¹ with hc_def
  have hc : 0 < c := inv_pos.2 hden
  set ζ : E → ℝ := fun x ↦ Real.smoothTransition (c * r₁ ^ 2 - c * ‖x - x₀‖ ^ 2)
  have hts : tsupport ζ ⊆ closedBall x₀ r₁ := closure_minimal (fun x hx ↦ by
    contrapose hx
    rw [mem_closedBall_iff_norm, not_le] at hx
    refine Function.notMem_support.2 (Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ?_))
    gcongr
    linarith) isClosed_closedBall
  refine ⟨ζ, Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))),
    (isCompact_closedBall x₀ r₁).of_isClosed_subset (isClosed_tsupport ζ) hts,
    hts.trans (closedBall_subset_ball (by linarith)),
    fun x hx ↦ Real.smoothTransition.one_of_one_le ?_,
    fun x ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun x ↦
      (SmoothStep.norm_fderiv_comp_sub_mul_norm_sq_le hM hc.le (by linarith) le_rfl x₀ x).trans ?_⟩
  · rw [mem_ball_iff_norm] at hx
    calc (1 : ℝ) = c * (r₁ ^ 2 - ρ ^ 2) := (inv_mul_cancel₀ hden.ne').symm
      _ ≤ c * (r₁ ^ 2 - ‖x - x₀‖ ^ 2) := by gcongr
      _ = _ := mul_sub _ _ _
  · rw [mul_right_comm, hc_def, ← div_eq_mul_inv, div_le_div_iff₀ hden (by linarith)]
    have h : 0 ≤ M * (ρ * (r - ρ)) := by have := sub_pos.2 hρr; positivity
    subst hr₁
    linarith

end PDEResLib
