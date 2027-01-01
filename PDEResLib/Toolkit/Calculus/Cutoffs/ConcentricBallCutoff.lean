import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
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
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv Real.smoothTransition t| ≤ M := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hs : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht ↦ ?_
    rcases not_and_or.1 ht with ht | ht
    · have hev : Real.smoothTransition =ᶠ[nhds t] fun _ ↦ 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds (lt_of_not_ge ht)) fun s hs ↦
          Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const]
    · have hev : Real.smoothTransition =ᶠ[nhds t] fun _ ↦ 1 :=
        Filter.eventually_of_mem (Ioi_mem_nhds (lt_of_not_ge ht)) fun s hs ↦
          Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const]
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max C 0, le_max_right _ _, fun t ↦ (hC t).trans (le_max_left _ _)⟩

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
  set r₁ := (ρ + r) / 2
  have hr₁ : ρ < r₁ := by simp only [r₁]; linarith
  have hr₁r : r₁ < r := by simp only [r₁]; linarith
  have hden : 0 < r₁ ^ 2 - ρ ^ 2 := by nlinarith
  set c := (r₁ ^ 2 - ρ ^ 2)⁻¹
  have hc : 0 < c := inv_pos.2 hden
  set t : E → ℝ := fun x ↦ (r₁ ^ 2 - ‖x - x₀‖ ^ 2) * c
  set ζ : E → ℝ := fun x ↦ Real.smoothTransition (t x)
  have ht : ContDiff ℝ ∞ t :=
    (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).mul contDiff_const
  have hsupp : ∀ x, ζ x ≠ 0 → ‖x - x₀‖ < r₁ := fun x hx ↦ by
    by_contra h
    refine hx (Real.smoothTransition.zero_of_nonpos ?_)
    have : r₁ ^ 2 ≤ ‖x - x₀‖ ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
  have hts : tsupport ζ ⊆ closedBall x₀ r₁ :=
    closure_minimal (fun x hx ↦ by
      rw [mem_closedBall, dist_eq_norm]; exact (hsupp x hx).le) isClosed_closedBall
  have hσ : ∀ τ, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition τ) τ := fun τ ↦
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero τ).hasDerivAt
  refine ⟨ζ, Real.smoothTransition.contDiff.comp ht,
    (isCompact_closedBall x₀ r₁).of_isClosed_subset (isClosed_tsupport ζ) hts,
    hts.trans (closedBall_subset_ball hr₁r), fun x hx ↦ ?_,
    fun x ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun x ↦ ?_⟩
  · refine Real.smoothTransition.one_of_one_le ?_
    rw [mem_ball, dist_eq_norm] at hx
    have h1 : ‖x - x₀‖ ^ 2 ≤ ρ ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
    calc (1 : ℝ) = (r₁ ^ 2 - ρ ^ 2) * c := (mul_inv_cancel₀ hden.ne').symm
      _ ≤ (r₁ ^ 2 - ‖x - x₀‖ ^ 2) * c := by gcongr
  · have h1 := ((hasFDerivAt_id x).sub_const x₀).norm_sq
    have h2 := (h1.const_sub (r₁ ^ 2)).mul_const c
    set t' := c • -(2 • (innerSL ℝ (id x - x₀)).comp (ContinuousLinearMap.id ℝ E))
    have h2' : HasFDerivAt t t' x := by
      simpa [t, t', mul_comm] using h2
    have hζ : HasFDerivAt ζ (deriv Real.smoothTransition (t x) • t') x :=
      (hσ (t x)).comp_hasFDerivAt x h2'
    have ht' : ‖t'‖ ≤ c * (2 * ‖x - x₀‖) := by
      simp only [t', norm_smul, norm_neg, Real.norm_of_nonneg hc.le, ContinuousLinearMap.comp_id,
        id]
      refine mul_le_mul_of_nonneg_left (norm_nsmul_le.trans (le_of_eq ?_)) hc.le
      rw [innerSL_apply_norm]; norm_num
    rw [hζ.fderiv, norm_smul, Real.norm_eq_abs]
    rcases le_or_gt ‖x - x₀‖ r₁ with hx | hx
    · have hkey : c * (2 * ‖x - x₀‖) ≤ 4 / (r - ρ) := by
        have hrρ : 0 < r - ρ := by linarith
        rw [show c * (2 * ‖x - x₀‖) = 2 * ‖x - x₀‖ / (r₁ ^ 2 - ρ ^ 2) by simp [c, div_eq_mul_inv,
          mul_comm], div_le_div_iff₀ hden hrρ]
        have : r₁ - ρ = (r - ρ) / 2 := by simp only [r₁]; ring
        nlinarith [norm_nonneg (x - x₀)]
      calc |deriv Real.smoothTransition (t x)| * ‖t'‖ ≤ M * (4 / (r - ρ)) :=
            mul_le_mul (hM _) (ht'.trans hkey) (norm_nonneg _) hM0
        _ = 4 * M / (r - ρ) := by ring
    · have htx : t x < 0 := by
        have : r₁ ^ 2 < ‖x - x₀‖ ^ 2 := by nlinarith
        exact mul_neg_of_neg_of_pos (by linarith) hc
      have hev : Real.smoothTransition =ᶠ[nhds (t x)] fun _ ↦ 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds htx) fun s hs ↦
          Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const, abs_zero, zero_mul]
      positivity

end PDEResLib
