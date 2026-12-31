import PDEResLib.EllipticRegularity.Nonlocal.Schauder.LinearEstimate
import PDEResLib.Toolkit.FunctionSpaces.Holder.HigherDifferences

/-!
# Classical regularity of solutions of linear nonlocal equations

The Schauder estimate in terms of third differences gives `u ∈ C^{1,σ+α−1}` if `1 < σ + α < 2`, and
`u ∈ C^{2,σ+α−2}` if `2 < σ + α < 3`, with estimates of the derivatives.

## Main results

* `IsPointwiseNonlocalSol.exists_fderiv_holder`: the case `1 < σ + α < 2`.
* `IsPointwiseNonlocalSol.exists_contDiffHolderOn_two`: the case `2 < σ + α < 3`.
-/

open MeasureTheory Metric Set PDEResLib
open scoped fwdDiff

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ lam Lam H α : ℝ}

/-- The constant of `exists_schauder_linear` on balls `B_{1/4}(x₀)`, `x₀ ∈ B_{1/4}`. -/
private theorem ball_quarter_subset {x₀ : E} (hx₀ : x₀ ∈ ball (0 : E) (1 / 4)) :
    ball x₀ (1 / 4) ⊆ ball 0 (1 / 2) := fun y hy ↦ by
  rw [mem_ball_zero_iff] at hx₀ ⊢
  rw [mem_ball, dist_eq_norm] at hy
  linarith [norm_sub_norm_le y x₀]

/-- **`C^{1,σ+α−1}` regularity for linear nonlocal equations**, `1 < σ + α < 2`, with kernels which
are Hölder continuous in `x` and rough in the jump: the differential is bounded by `C (A + F)` in
`B_{1/4}`, and Hölder continuous with this constant on balls of radius `1/256`. -/
theorem IsPointwiseNonlocalSol.exists_fderiv_holder (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ0 : 0 < σ) (hσ : σ < 2) (hα : 0 < α) (hα1 : α < 1) (hH : 0 ≤ H) (hσα : 1 < σ + α)
    (hσα2 : σ + α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A F : ℝ) (K : E → E → ℝ) (f u : E → ℝ),
      0 ≤ F → IsHolderKernel σ lam Lam H α (ball 0 1) K →
      IsPointwiseNonlocalSol σ K f (ball 0 1) u → (∀ x, |u x| ≤ A) →
      (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
      (∀ x ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1, |f x - f y| ≤ F * ‖x - y‖ ^ α) →
      (∃ S₀, ∀ x ∈ ball (0 : E) (3 / 4), secondDiffSize σ u x ≤ S₀) →
      ∀ x₀ ∈ ball (0 : E) (1 / 4),
        (∀ x ∈ ball x₀ (1 / 256), DifferentiableAt ℝ u x ∧ ‖fderiv ℝ u x‖ ≤ C * (A + F)) ∧
          ∀ x ∈ ball x₀ (1 / 256), ∀ y ∈ ball x₀ (1 / 256),
            ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ C * (A + F) * ‖x - y‖ ^ (σ + α - 1) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_schauder_linear (d := d) hd hl hlL hσ0 hα hα1 hH
  obtain ⟨C₂, hC₂, h2⟩ := @exists_hasFDerivAt_of_fwdDiff_three E _ _ _ (σ + α) (1 / 4) hσα hσα2
    (by norm_num) (by norm_num)
  refine ⟨C₂ * (1 + C₁), by positivity, fun A F K f u hF hK hu huA huh hf hS x₀ hx₀ ↦ ?_⟩
  have hA : 0 ≤ A := (abs_nonneg _).trans (huA 0)
  have h3 := h1 σ le_rfl hσ A F K f u hF hK hu huA huh hf hS
  obtain ⟨e1, e2⟩ := h2 u x₀ A (C₁ * (A + F)) hA (by positivity) (fun y _ ↦ huA y)
    fun h _ y hy ↦ (h3 y (ball_quarter_subset hx₀ hy)).2 h
  have hle : C₂ * (A + C₁ * (A + F)) ≤ C₂ * (1 + C₁) * (A + F) := by
    have : 0 ≤ C₂ * F := by positivity
    linarith
  rw [div_div, show (4 : ℝ) * 64 = 256 by norm_num] at e1 e2
  exact ⟨fun x hx ↦ ⟨(e1 x hx).1, (e1 x hx).2.trans hle⟩, fun x hx y hy ↦
    (e2 x hx y hy).trans (mul_le_mul_of_nonneg_right hle (by positivity))⟩

/-- **`C^{2,σ+α−2}` regularity for linear nonlocal equations**, `2 < σ + α < 3`, with kernels which
are Hölder continuous in `x` and rough in the jump, and estimates of the first and second
differentials in `B_{1/4}`. -/
theorem IsPointwiseNonlocalSol.exists_contDiffHolderOn_two (hd : 0 < d) (hl : 0 < lam)
    (hlL : lam ≤ Lam) (hσ0 : 0 < σ) (hσ : σ < 2) (hα : 0 < α) (hα1 : α < 1) (hH : 0 ≤ H)
    (hσα : 2 < σ + α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A F : ℝ) (K : E → E → ℝ) (f u : E → ℝ),
      0 ≤ F → IsHolderKernel σ lam Lam H α (ball 0 1) K →
      IsPointwiseNonlocalSol σ K f (ball 0 1) u → (∀ x, |u x| ≤ A) →
      (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
      (∀ x ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1, |f x - f y| ≤ F * ‖x - y‖ ^ α) →
      (∃ S₀, ∀ x ∈ ball (0 : E) (3 / 4), secondDiffSize σ u x ≤ S₀) →
      ContDiffHolderOn 2 (σ + α - 2) u (ball 0 (1 / 4)) ∧
        ∀ x ∈ ball (0 : E) (1 / 4), ‖fderiv ℝ u x‖ ≤ C * (A + F) ∧
          ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * (A + F) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_schauder_linear (d := d) hd hl hlL hσ0 hα hα1 hH
  obtain ⟨C₂, hC₂, h2⟩ := @contDiffHolderOn_two_of_fwdDiff_three E _ _ _ (σ + α) (1 / 4) hσα
    (by linarith) (by norm_num) (by norm_num)
  refine ⟨C₂ * (1 + C₁), by positivity, fun A F K f u hF hK hu huA huh hf hS ↦ ?_⟩
  have hA : 0 ≤ A := (abs_nonneg _).trans (huA 0)
  have h3 := h1 σ le_rfl hσ A F K f u hF hK hu huA huh hf hS
  have hle : C₂ * (A + C₁ * (A + F)) ≤ C₂ * (1 + C₁) * (A + F) := by
    have : 0 ≤ C₂ * F := by positivity
    linarith
  have key := fun x₀ (hx₀ : x₀ ∈ ball (0 : E) (1 / 4)) ↦ h2 u x₀ A (C₁ * (A + F)) hA
    (by positivity) (fun y _ ↦ huA y) fun h _ y hy ↦ (h3 y (ball_quarter_subset hx₀ hy)).2 h
  refine ⟨ContDiffHolderOn.of_locally fun x hx ↦ ⟨_, isOpen_ball, mem_ball_self (by norm_num),
    (key x hx).1⟩, fun x hx ↦ ?_⟩
  obtain ⟨b1, b2⟩ := (key x hx).2.1 x (mem_ball_self (by norm_num))
  exact ⟨b1.trans hle, b2.trans hle⟩

end EllipticRegularity
