import PDEResLib.EllipticRegularity.Elliptic.FullyNonlinear.HolderOperators

/-!
# Interior `C^{2,α}` regularity with a Hölder right-hand side

Viscosity solutions of `F(D²u) = f`, where `F` is uniformly elliptic and concave and `f` is Hölder
continuous, are of class `C^{2,α}` in the interior. This is the case `G(M, x) = F(M) − f(x)` of the
estimate for operators depending on the point.

## Main results

* `isHolderOperator_of_holderBound`: the operator `F(M) − f(x)`.
* `exists_holderBound_fderiv_fderiv_of_holder`: the interior `C^{2,α}` estimate.
* `exists_holderBound_fderiv_fderiv_ball`: the estimate in `B_r(z)`.

## References

* L. A. Caffarelli, *Interior a priori estimates for solutions of fully nonlinear equations*,
  Ann. of Math. 130 (1989), 189–213.
* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Chapter 8.
-/

open Matrix Metric PDEResLib Set

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {lam Lam : ℝ} {F : Matrix (Fin d) (Fin d) ℝ → ℝ}
  {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- For a Hölder continuous right-hand side the operator `F(M) − f(x)` is Hölder continuous in `x`,
uniformly in the matrix. -/
theorem isHolderOperator_of_holderBound {α N : ℝ} (hf : HolderBound α N f Ω)
    (hF : IsUniformlyElliptic lam Lam F)
    (hconc : ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F) (hF0 : |F 0| ≤ N) :
    IsHolderOperator lam Lam α (2 * N) 0 (fun M x ↦ F M - f x) Ω where
  elliptic := fun x _ P Q hP hQ ↦ by
    have h1 := hF P Q hP hQ
    dsimp only
    linarith
  concave := fun x _ ↦ hconc.add_const (-f x)
  nonneg := by linarith [hf.nonneg]
  slope_nonneg := le_rfl
  abs_le := fun x hx ↦ by
    have h1 := hf.norm_le x hx
    rw [Real.norm_eq_abs] at h1
    exact (abs_sub _ _).trans (by linarith)
  abs_sub_le := fun x hx y hy Q ↦ by
    have h1 := hf.norm_sub_le y hy x hx
    rw [Real.norm_eq_abs, dist_comm, dist_eq_norm] at h1
    have h2 : 0 ≤ N * ‖x - y‖ ^ α := mul_nonneg hf.nonneg (by positivity)
    rw [sub_sub_sub_cancel_left, zero_mul, add_zero]
    linarith

/-- **The interior `C^{2,α}` estimate with a Hölder right-hand side.** Let `u` be a viscosity
solution of `F(D²u) = f` in `B_1` with `|u| ≤ M`, where `F` is uniformly elliptic and concave with
`|F(0)| ≤ N`, and the bound and the `α`-Hölder constant of `f` are at most `N`. If `α` is below an
exponent `α₀(d, λ, Λ)`, then `u` is of class `C²` in `B_{1/2}`, and the bound and the `α`-Hölder
constant of its second derivatives there are at most `C (M + N)`. -/
theorem exists_holderBound_fderiv_fderiv_of_holder (d : ℕ) (hd : 0 < d) {lam Lam : ℝ}
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ < 1 ∧ ∀ α, 0 < α → α < α₀ → ∃ C : ℝ, 0 < C ∧
      ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ) (f u : EuclideanSpace ℝ (Fin d) → ℝ) (M N : ℝ),
        IsUniformlyElliptic lam Lam F →
        ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F → 0 < M → |F 0| ≤ N →
        IsViscositySolution F f (ball 0 1) u → HolderBound α N f (ball 0 1) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, |u x| ≤ M) →
        ContDiffOn ℝ 2 u (ball 0 (1 / 2)) ∧
          HolderBound α (C * (M + N)) (fderiv ℝ (fderiv ℝ u)) (ball 0 (1 / 2)) := by
  obtain ⟨α₀, hα₀, hα₀1, h⟩ := exists_holderBound_fderiv_fderiv_of_isHolderOperator d hd hl hlL
  refine ⟨α₀, hα₀, hα₀1, fun α hα hαα ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := h α hα hαα 0 le_rfl
  refine ⟨2 * C, by positivity, fun F f u M N hF hconc hM hF0 hu hf huM ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h _ u M (2 * N) (isHolderOperator_of_holderBound hf hF hconc hF0) hM
    (isViscositySolution_iff_isOperatorSolution.1 hu) huM
  exact ⟨h1, h2.mono subset_rfl (by linarith [mul_pos hC hM])⟩

/-- **The interior `C^{2,α}` estimate in `B_r(z)`**, with a constant which depends on `r`. -/
theorem exists_holderBound_fderiv_fderiv_ball (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ < 1 ∧ ∀ α, 0 < α → α < α₀ → ∀ r, 0 < r → r ≤ 1 → ∃ C : ℝ, 0 < C ∧
      ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ) (f u : EuclideanSpace ℝ (Fin d) → ℝ) (M N : ℝ)
        (z : EuclideanSpace ℝ (Fin d)), IsUniformlyElliptic lam Lam F →
        ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F → 0 < M → |F 0| ≤ N →
        IsViscositySolution F f (ball z r) u → HolderBound α N f (ball z r) →
        (∀ x ∈ ball z r, |u x| ≤ M) →
        ContDiffOn ℝ 2 u (ball z (r / 2)) ∧
          HolderBound α (C * (M + N)) (fderiv ℝ (fderiv ℝ u)) (ball z (r / 2)) := by
  obtain ⟨α₀, hα₀, hα₀1, h⟩ := exists_holderBound_fderiv_fderiv_of_isHolderOperator_ball d hd hl hlL
  refine ⟨α₀, hα₀, hα₀1, fun α hα hαα r hr hr1 ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := h α hα hαα 0 le_rfl r hr hr1
  refine ⟨2 * C, by positivity, fun F f u M N z hF hconc hM hF0 hu hf huM ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h _ u M (2 * N) z (isHolderOperator_of_holderBound hf hF hconc hF0) hM
    (isViscositySolution_iff_isOperatorSolution.1 hu) huM
  exact ⟨h1, h2.mono subset_rfl (by linarith [mul_pos hC hM])⟩

end EllipticRegularity
