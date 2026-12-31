import PDEResLib.Toolkit.Calculus.Differentiation.HolderLimits
import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderBound
import PDEResLib.Toolkit.FunctionSpaces.Holder.LocalHolder

/-!
# Regularity from uniform bounds of difference quotients

If the differentials of the difference quotients of `u` in the direction `v` have a Hölder bound
which does not depend on the step, then the directional derivative `∂_v u` is in `C^{1,α}`. This is
the last step of the method of difference quotients for functions which are already `C¹`.

## Main results

* `contDiffHolderOn_fderiv_apply_of_diffQuot`: the passage to the limit.
-/

open Metric Set Filter
open scoped Topology

namespace PDEResLib

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

/-- **Regularity from uniform bounds of difference quotients.** Let `u` be `C¹` with a Hölder
continuous differential on `B_R(x₀)`. If the differentials of the difference quotients in the
direction `v`, for all steps whose segments from `B_{R/2}(x₀)` stay in `B_R(x₀)`, have the same
bound in `C^γ(B_{R/4}(x₀))`, then `∂_v u` is in `C^{1,γ}` on `B_{R/8}(x₀)`. -/
theorem contDiffHolderOn_fderiv_apply_of_diffQuot {u : E → F} {v x₀ : E} {R α γ N K : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hγ : 0 < γ) (hu : ContDiffOn ℝ 1 u (ball x₀ R))
    (hDu : HolderBound α N (fderiv ℝ u) (ball x₀ R))
    (h : ∀ t : ℝ, t ≠ 0 →
      (∀ x ∈ ball x₀ (R / 2), ∀ s ∈ Icc (0 : ℝ) 1, x + s • t • v ∈ ball x₀ R) →
        HolderBound γ K (fderiv ℝ (diffQuot t v u)) (ball x₀ (R / 4))) :
    ContDiffHolderOn 1 γ (fun x ↦ fderiv ℝ u x v) (ball x₀ (R / 8)) := by
  have hdiff : ∀ x ∈ ball x₀ R, DifferentiableAt ℝ u x := fun x hx ↦
    (hu.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero
  -- the steps of the difference quotients
  set δ := R / (2 * (‖v‖ + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδv : δ * ‖v‖ ≤ R / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg v]
  set a : ℕ → ℝ := fun n ↦ δ * (1 / ((n : ℝ) + 1)) with ha
  have ha1 : ∀ n, a n ≠ 0 := fun n ↦ by positivity
  have haδ : ∀ n, |a n| ≤ δ := fun n ↦ by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right hδ0.le (div_le_one_of_le₀ (by simp) (by positivity))
  have ha0 : Tendsto a atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
  have hseg : ∀ n, ∀ x ∈ ball x₀ (R / 2), ∀ t ∈ Icc (0 : ℝ) 1, x + t • a n • v ∈ ball x₀ R := by
    intro n x hx t ht
    have h1 : ‖t • a n • v‖ ≤ δ * ‖v‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * (|a n| * ‖v‖) ≤ 1 * (δ * ‖v‖) := by
            gcongr
            exacts [ht.2, haδ n]
        _ = _ := one_mul _
    rw [mem_ball, dist_eq_norm] at hx ⊢
    calc ‖x + t • a n • v - x₀‖ = ‖(x - x₀) + t • a n • v‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖t • a n • v‖ := norm_add_le _ _
      _ < R := by linarith
  have hest := fun n ↦ h (a n) (ha1 n) (hseg n)
  -- the limit
  obtain ⟨h1, h2, -⟩ := contDiffOn_one_of_tendstoUniformlyOn hγ (hest 0).nonneg
    (by positivity : 0 < R / 8) isOpen_ball isOpen_ball
    (fun x hx ↦ closedBall_subset_ball' (by linarith [mem_ball.1 hx]) :
      ∀ x ∈ ball x₀ (R / 8), closedBall x (R / 8) ⊆ ball x₀ (R / 4))
    (fun n ↦ (contDiffOn_diffQuot hu (ball_subset_ball (half_le_self hR.le)) fun x hx ↦ by
      have h3 := hseg n x hx 1 (by simp)
      rwa [one_smul] at h3).mono (ball_subset_ball (by linarith)))
    (fun n y hy z hz ↦ by
      rw [← dist_eq_norm y z]
      exact (hest n).norm_sub_le y hy z hz)
    ((tendstoUniformlyOn_diffQuot hα hdiff hDu ha1 ha0 hseg).mono
      (ball_subset_ball (by linarith)))
  exact (contDiffHolderOn_one_iff isOpen_ball hγ).2 ⟨h1, fun x hx ↦ ⟨_, (hest 0).nonneg, _,
    isOpen_ball.mem_nhds hx, fun y hy z hz ↦ by
      rw [dist_eq_norm]
      exact h2 y hy z hz⟩⟩

end PDEResLib
