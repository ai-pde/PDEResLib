import Mathlib.Analysis.Calculus.MeanValue

/-!
# The affine ODE field

The vector field of the Galerkin system, `v t y = F t − A(t)·y`, together with the one
estimate its solvability theory needs: the affine growth bound `‖v t y‖ ≤ ‖F t‖ + m·κ·‖y‖`.

This file used to carry a full Picard–Lindelöf development (`affine_ode_exists_global`,
`affine_ode_unique`, Lipschitz bounds, local steps, a-priori bounds and continuation).  It
produced `C¹` solutions, but required `A` and `F` **continuous in `t`** - a hypothesis that
is simply not available in Evans §7.1.2, where the coefficients only live in `L^∞(U_T)`, so
the classical route could never be invoked at the point it was needed.  It has been removed
in favour of Carathéodory existence (`CaratheodoryFull.lean` →
`parabolic_operator_caratheodory.lean`), which solves the same system under merely
measurable-in-`t` data and yields the absolutely continuous solutions that Evans's Theorem 1
actually asserts.
-/

section AffineODE

variable {m : ℕ}

/-- The affine (Galerkin-type) vector field `v t y = F t − (A t)·y`. -/
def affineField (A : ℝ → Fin m → Fin m → ℝ) (F : ℝ → Fin m → ℝ) :
    ℝ → (Fin m → ℝ) → (Fin m → ℝ) :=
  fun t y k => F t k - ∑ j, A t k j * y j

/-- Affine growth of the field: `‖v t y‖ ≤ ‖F t‖ + m·κ·‖y‖`. -/
lemma affineField_norm_le {A : ℝ → Fin m → Fin m → ℝ} {F : ℝ → Fin m → ℝ} {κ : ℝ}
    (hκ : 0 ≤ κ) (hA : ∀ t k j, |A t k j| ≤ κ) (t : ℝ) (y : Fin m → ℝ) :
    ‖affineField A F t y‖ ≤ ‖F t‖ + (m : ℝ) * κ * ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hκ) (norm_nonneg _)))).2 (fun k => ?_)
  have h1 : ‖affineField A F t y k‖ ≤ ‖F t k‖ + ‖∑ j, A t k j * y j‖ := norm_sub_le _ _
  refine h1.trans (add_le_add (norm_le_pi_norm (F t) k) ?_)
  rw [Real.norm_eq_abs]
  calc |∑ j, A t k j * y j|
      ≤ ∑ j, |A t k j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin m, κ * ‖y‖ := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [abs_mul]
        refine mul_le_mul (hA t k j) ?_ (abs_nonneg _) hκ
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm y j
    _ = (m : ℝ) * κ * ‖y‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end AffineODE

