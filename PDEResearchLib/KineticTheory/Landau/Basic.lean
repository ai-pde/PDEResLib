import PDEResearchLib.KineticTheory.Foundations.MaxwellianMoments
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# The Landau collision operator

For `γ ∈ ℝ` the **Landau kernel** is the matrix `Φ(z) = |z|^{γ+2} (I − ẑ ⊗ ẑ)`, `ẑ = z/|z|`
(with `Φ(0) = 0` when `γ + 2 > 0`). The collision operator is

  `Q(f, g) = ∇ · (A[f] ∇g − b[f] g)`,   `A[f] = Φ * f`,   `b[f] = (∇ · Φ) * f`,

with `(∇ · Φ)(z) = −(d − 1) |z|^γ z`. The value `γ = −3` (with `d = 3`) is the Landau–Coulomb case.

## Main definitions

* `perpProj z`: the projection `w ↦ w − ⟪z, w⟫/|z|² z` orthogonal to `z`;
* `kernel γ z`: the Landau kernel `Φ(z)`, acting on vectors;
* `kernelDiv γ z`: `(∇ · Φ)(z) = −(d − 1)|z|^γ z`;
* `diffMatrix γ f v`: `A[f](v)`, acting on vectors; `drift γ f v`: `b[f](v)`;
* `collision γ f g`: the Landau operator `Q(f, g)`.

## Main statements

* `perpProj_self`, `inner_perpProj_comm`, `inner_perpProj_self_nonneg`;
* `kernel_apply_self`: `Φ(z) z = 0`; `inner_kernel_self_nonneg`: `Φ(z)` is positive
  semidefinite.
-/

open MeasureTheory Real

open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Landau

variable {d : ℕ}

/-- The projection orthogonal to `z`: `w ↦ w − ⟪z, w⟫/|z|² z` (the identity when `z = 0`). -/
def perpProj (z w : Vel d) : Vel d := w - (⟪z, w⟫ / ‖z‖ ^ 2) • z

/-- The Landau kernel `Φ(z) w = |z|^{γ+2} (I − ẑ ⊗ ẑ) w`. -/
def kernel (γ : ℝ) (z w : Vel d) : Vel d := ‖z‖ ^ (γ + 2) • perpProj z w

/-- The divergence of the Landau kernel, `(∇ · Φ)(z) = −(d − 1) |z|^γ z`. -/
def kernelDiv (γ : ℝ) (z : Vel d) : Vel d := (-((d : ℝ) - 1) * ‖z‖ ^ γ) • z

/-- The diffusion matrix `A[f](v) = ∫ Φ(v − v⋆) f(v⋆) dv⋆`, acting on `w`. -/
def diffMatrix (γ : ℝ) (f : Vel d → ℝ) (v w : Vel d) : Vel d :=
  ∫ vs, f vs • kernel γ (v - vs) w

/-- The drift `b[f](v) = ∫ (∇ · Φ)(v − v⋆) f(v⋆) dv⋆`. -/
def drift (γ : ℝ) (f : Vel d → ℝ) (v : Vel d) : Vel d :=
  ∫ vs, f vs • kernelDiv γ (v - vs)

/-- The Landau collision operator `Q(f, g) = ∇ · (A[f] ∇g − b[f] g)`. -/
def collision (γ : ℝ) (f g : Vel d → ℝ) (v : Vel d) : ℝ :=
  divergence (fun v => diffMatrix γ f v (gradient g v) - g v • drift γ f v) v

variable {z w w' : Vel d}

/-- `perpProj z z` vanishes. -/
theorem perpProj_self (z : Vel d) : perpProj z z = 0 := by
  by_cases hz : z = 0
  · subst hz; simp [perpProj]
  · have h : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
    simp [perpProj, div_self h]

/-- `⟪perpProj z w, w'⟫` equals `⟪w, perpProj z w'⟫`. -/
theorem inner_perpProj_comm (z w w' : Vel d) : ⟪perpProj z w, w'⟫ = ⟪w, perpProj z w'⟫ := by
  simp only [perpProj, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm w z]
  ring

/-- `⟪perpProj z w, w⟫` is nonnegative. -/
theorem inner_perpProj_self_nonneg (z w : Vel d) : 0 ≤ ⟪perpProj z w, w⟫ := by
  simp only [perpProj, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  by_cases hz : z = 0
  · subst hz; simp
  · have hpos : 0 < ‖z‖ ^ 2 := by positivity
    have hcs : ⟪z, w⟫ * ⟪z, w⟫ ≤ ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
      have := abs_real_inner_le_norm z w
      nlinarith [abs_nonneg ⟪z, w⟫, sq_abs ⟪z, w⟫, norm_nonneg z, norm_nonneg w,
        mul_nonneg (norm_nonneg z) (norm_nonneg w)]
    rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith

/-- `kernel γ z z` vanishes. -/
theorem kernel_apply_self (γ : ℝ) (z : Vel d) : kernel γ z z = 0 := by
  simp [kernel, perpProj_self]

/-- `⟪kernel γ z w, w⟫` is nonnegative. -/
theorem inner_kernel_self_nonneg (γ : ℝ) (z w : Vel d) : 0 ≤ ⟪kernel γ z w, w⟫ := by
  rw [kernel, real_inner_smul_left]
  exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (inner_perpProj_self_nonneg z w)

end KineticTheory.Landau
