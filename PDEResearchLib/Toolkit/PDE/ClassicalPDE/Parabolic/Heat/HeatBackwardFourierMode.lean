import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Operator.Basic
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.MaximumPrinciple.Weak
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Time reversal of the heat equation and the Fourier modes of the backward equation

Switching `t ↦ −t` in `uₜ = Δu` produces the **backward heat equation** `vₜ = −Δv`
(`hasDerivAt_time_reversal`). Its separated Fourier modes

    v(x,t) = e^{‖ξ‖² t} cos⟪ξ, x⟫

(`backwardHeatMode`) solve `vₜ = −Δv` exactly and grow like `e^{‖ξ‖² t}` in time
(`hasDerivAt_backwardHeatMode`, `backwardHeatMode_zero_left`): high frequencies are amplified
exponentially, which is the standard explanation of the ill-posedness of the backward problem.

Auxiliary fact: `laplacian_cos_inner` (`Δ cos⟪ξ,·⟫ = −‖ξ‖² cos⟪ξ,·⟫`, via
`PDEResLib.Laplace.gradient_inner_left`). Everything is stated on a finite-dimensional real inner
product space `V`, with Mathlib's Laplacian `Δ`.
-/

open InnerProductSpace
open scoped Laplacian

namespace Heat

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- `C²` regularity of `cos⟪ξ, ·⟫`. -/
theorem contDiff_cos_inner (ξ : V) : ContDiff ℝ 2 (fun y : V => Real.cos (inner ℝ ξ y)) := by
  have hu : ContDiff ℝ 2 (fun y : V => inner ℝ ξ y) := ContDiff.inner ℝ contDiff_const contDiff_id
  exact Real.contDiff_cos.comp hu

/-- `Δ cos⟪ξ, ·⟫ = −‖ξ‖² cos⟪ξ, ·⟫`. -/
theorem laplacian_cos_inner (ξ x : V) :
    Δ (fun y : V => Real.cos (inner ℝ ξ y)) x = -(‖ξ‖ ^ 2 * Real.cos (inner ℝ ξ x)) := by
  have hu : ContDiffAt ℝ 2 (fun y : V => inner ℝ ξ y) x :=
    (ContDiff.inner ℝ contDiff_const contDiff_id).contDiffAt
  have hlin : Δ (fun y : V => inner ℝ ξ y) x = 0 := by
    simpa only [real_inner_comm] using PDEResLib.Laplace.laplacian_inner_left ξ x
  rw [PDEResLib.Laplace.laplacian_comp Real.contDiff_cos.contDiffAt hu,
    PDEResLib.Laplace.gradient_inner_left, hlin]
  have h2 : deriv (deriv Real.cos) = fun s => -Real.cos s := by
    rw [Real.deriv_cos']
    funext s
    simp
  rw [h2]
  ring

/-- The Fourier mode `e^{‖ξ‖² t} cos⟪ξ, x⟫` of the backward heat equation. -/
noncomputable def backwardHeatMode (ξ : V) (x : V) (t : ℝ) : ℝ :=
  Real.exp (‖ξ‖ ^ 2 * t) * Real.cos (inner ℝ ξ x)

/-- **The mode solves the backward heat equation** `vₜ = −Δv` at every `(x,t)`. -/
theorem hasDerivAt_backwardHeatMode (ξ x : V) (t : ℝ) :
    HasDerivAt (backwardHeatMode ξ x) (-(Δ (fun y => backwardHeatMode ξ y t) x)) t := by
  have hslice : (fun y => backwardHeatMode ξ y t)
      = Real.exp (‖ξ‖ ^ 2 * t) • fun y : V => Real.cos (inner ℝ ξ y) := by
    funext y; simp [backwardHeatMode]
  have h := (((hasDerivAt_id t).const_mul (‖ξ‖ ^ 2)).exp).mul_const (Real.cos (inner ℝ ξ x))
  have heq : backwardHeatMode ξ x = fun s => Real.exp (‖ξ‖ ^ 2 * id s) * Real.cos (inner ℝ ξ x) :=
    funext fun s => by simp [backwardHeatMode]
  rw [hslice, laplacian_smul _ (contDiff_cos_inner ξ).contDiffAt, laplacian_cos_inner, heq]
  refine h.congr_deriv ?_
  simp only [id, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ V] in
/-- **Growth of the mode:** `v(0,t) = e^{‖ξ‖² t}`. -/
theorem backwardHeatMode_zero_left (ξ : V) (t : ℝ) :
    backwardHeatMode ξ 0 t = Real.exp (‖ξ‖ ^ 2 * t) := by
  simp [backwardHeatMode]

/-- **Time reversal.** If `uₜ = Δu` for `t > 0`, then `v(x,t) := u(x,−t)` satisfies the
backward heat equation `vₜ = −Δv` for `t < 0`. -/
theorem hasDerivAt_time_reversal {u : V → ℝ → ℝ}
    (hpde : ∀ (x : V) (t : ℝ), 0 < t → HasDerivAt (u x) (Δ (fun y => u y t) x) t)
    (x : V) {t : ℝ} (ht : t < 0) :
    HasDerivAt (fun s => u x (-s)) (-(Δ (fun y => u y (-t)) x)) t := by
  have h := (hpde x (-t) (by linarith)).comp t (hasDerivAt_neg t)
  simpa [Function.comp_def, mul_comm] using h

end Heat
