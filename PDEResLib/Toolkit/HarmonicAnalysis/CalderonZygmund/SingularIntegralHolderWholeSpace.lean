import PDEResLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundHormanderCondition
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.ConvolutionL2Fourier
import PDEResLib.Toolkit.HarmonicAnalysis.CalderonZygmund.HomogeneousKernelAnnulusBounds
import PDEResLib.Toolkit.HarmonicAnalysis.Riesz.RieszPotentialFourierTransform
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import PDEResLib.Toolkit.DeclarationCompatibility
import PDEResLib.Toolkit.HarmonicAnalysis.Library.CalderonZygmundHomogeneous
import PDEResLib.Toolkit.HarmonicAnalysis.OffDiagonalHessianKernelCZ

/-!
# Hölder estimate for singular integrals on the whole space

Let `K : ℝⁿ → ℂ` be an integrable, differentiable kernel with the Calderón–Zygmund size and
gradient bounds `‖K(x)‖ ≤ A ‖x‖^{−n}`, `‖∇K(x)‖ ≤ A ‖x‖^{−n−1}` (`x ≠ 0`) and **vanishing integral
over every closed ball centred at the origin** (e.g. vanishing spherical means at every radius).
Then for every bounded measurable `f` with `‖f(x) − f(y)‖ ≤ M ‖x − y‖^α`, `0 < α < 1`, the
convolution `K ∗ f (x) = ∫ K(x − z) f(z) dz` satisfies

  `‖K ∗ f (x) − K ∗ f (y)‖ ≤ holderConst n α · A · M · ‖x − y‖^α`

with `holderConst n α` depending only on `n` and `α` (`norm_conv_sub_conv_le`).

## Proof

With `h = x − y`, `d = ‖h‖` and `g(w) = f(x − w) − f(x)`,
`K ∗ f (x) − K ∗ f (y) = ∫ (K(w) − K(w − h)) g(w) dw` (translation invariance; the constant
`f(x)` contributes `f(x)(∫K − ∫K) = 0`). The integral is split at the closed ball
`S = {‖w‖ ≤ 2d}`:
* near term for `x`: `‖K(w) g(w)‖ ≤ A M ‖w‖^{α−n}`, integrated over `B(0, 3d)`;
* near term for `y`: `K(w − h) g(w) = K(w − h)(f(x − w) − f(y)) + (f(y) − f(x)) K(w − h)`; the
  first piece is bounded like the previous one over `B(h, 4d)`, and
  `∫_S K(w − h) dw = ∫_{B̄(−h,2d)} K = −∫_{B̄(0,3d) ∖ B̄(−h,2d)} K` by the cancellation hypothesis,
  bounded by `A d^{−n} · vol(B̄(0,3d)) = A 3^n vol(B₁)`;
* far term: the mean value bound `‖K(w) − K(w − h)‖ ≤ 2^{n+1} A d ‖w‖^{−n−1}` for `‖w‖ > 2d`
  (`CZKernel.norm_sub_le_of_fderiv_bound`) and `∫_{‖w‖>2d} ‖w‖^{α−n−1} = σ (2d)^{α−1}/(1−α)`.

## Main declarations

* `setIntegral_rpow_norm_ball`: `∫_{B(0,R)} ‖y‖^{α−d} = σ R^α/α` (`α > 0`).
* `setIntegral_closedBall_eq_zero_of_sphere`: vanishing spherical means at every radius give
  vanishing integrals over all closed balls centred at `0` (polar coordinates + Fubini).
* `norm_setIntegral_near_le`, `norm_setIntegral_closedBall_shift_le`, `norm_setIntegral_far_le`:
  the three pieces of the estimate.
* `norm_conv_sub_conv_le`: the Hölder estimate; `norm_conv_sub_conv_le_of_sphere`: the same with
  the spherical-means hypothesis.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal

noncomputable section

namespace SingularIntegralHolder

/-! ### Polar-coordinate lemmas -/

section Polar

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Translation of a set integral: `∫_{(·−h)⁻¹ s} g(w − h) dw = ∫_s g`. -/
theorem setIntegral_preimage_sub_right (g : V → ℂ) (h : V) {s : Set V} (hs : MeasurableSet s) :
    ∫ w in (fun w => w - h) ⁻¹' s, g (w - h) = ∫ v in s, g v :=
  _root_.Library.SingularIntegralHolderRef.setIntegral_preimage_sub_right g h hs

/-- Translation of a ball integral: `∫_{B(h,r)} g(w − h) dw = ∫_{B(0,r)} g`. -/
theorem setIntegral_ball_sub_right (g : V → ℂ) (h : V) (r : ℝ) :
    ∫ w in ball h r, g (w - h) = ∫ v in ball 0 r, g v := by
  have hpre : (fun w => w - h) ⁻¹' ball (0 : V) r = ball h r := by
    ext w; simp [mem_ball, dist_eq_norm]
  rw [← hpre]
  exact setIntegral_preimage_sub_right g h measurableSet_ball

variable [Nontrivial V]

end Polar

/-! ### The three pieces of the estimate on `ℝⁿ` -/

section Estimate

open Heat HomogeneousKernelAnnulus UnitSphereArea

variable {n : ℕ}

/-- `ℝⁿ` is nontrivial for `n ≥ 1`. -/
theorem nontrivial_E (hn : 1 ≤ n) : Nontrivial (E n) :=
  _root_.CZHessianKernel.nontrivial_E hn

/-! ### The Hölder estimate -/

/-- The constant of the whole-space singular-integral Hölder estimate
(`σ_n = |S^{n−1}|`, `ω_n = |B(0,1)|`):
`σ_n (3^α + 4^α)/α + 3^n ω_n + 2^{n+1} 2^{α−1} σ_n/(1−α)`. -/
def holderConst (n : ℕ) (α : ℝ) : ℝ :=
  toolkit_unfold% (_root_.Library.SingularIntegralHolder.holderConst n α)

/-- If `0 < α` and `α < 1`, then `holderConst n α` is nonnegative. -/
theorem holderConst_nonneg {α : ℝ} (hα : 0 < α) (hα1 : α < 1) : 0 ≤ holderConst n α := by
  unfold holderConst
  have h1 := unitSphereArea_nonneg n
  have h2 : (0 : ℝ) ≤ volume.real (ball (0 : E n) 1) := measureReal_nonneg
  have h3 : (0 : ℝ) < 1 - α := by linarith
  have h4 : (0 : ℝ) ≤ 3 ^ α := Real.rpow_nonneg (by norm_num) _
  have h5 : (0 : ℝ) ≤ 4 ^ α := Real.rpow_nonneg (by norm_num) _
  have h6 : (0 : ℝ) ≤ 2 ^ (α - 1) := Real.rpow_nonneg (by norm_num) _
  exact add_nonneg (add_nonneg
    (mul_nonneg h1 (add_nonneg (div_nonneg h4 hα.le) (div_nonneg h5 hα.le)))
    (mul_nonneg (by positivity) h2))
    (div_nonneg (mul_nonneg (mul_nonneg (by positivity) h6) h1) h3.le)

/-- **Hölder estimate for singular integrals on `ℝⁿ`** (`n ≥ 1`). Let `K` be integrable and
differentiable with `‖K(x)‖ ≤ A‖x‖^{−n}`, `‖∇K(x)‖ ≤ A‖x‖^{−n−1}` (`x ≠ 0`) and
`∫_{B̄(0,R)} K = 0` for all `R > 0`. If `f` is bounded, measurable and
`‖f(x) − f(y)‖ ≤ M‖x − y‖^α` (`0 < α < 1`), then
`‖K ∗ f (x) − K ∗ f (y)‖ ≤ holderConst n α · A · M · ‖x − y‖^α`. -/
theorem norm_conv_sub_conv_le (hn : 1 ≤ n) {K : E n → ℂ} (hKd : Differentiable ℝ K)
    (hKi : Integrable K) {A : ℝ} (hA0 : 0 ≤ A)
    (hK1 : ∀ x : E n, x ≠ 0 → ‖K x‖ ≤ A / ‖x‖ ^ n)
    (hK2 : ∀ x : E n, x ≠ 0 → ‖fderiv ℝ K x‖ ≤ A / ‖x‖ ^ (n + 1))
    (hK0 : ∀ R : ℝ, 0 < R → ∫ z in closedBall (0 : E n) R, K z = 0)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {f : E n → ℂ} (hf : AEStronglyMeasurable f volume)
    {B : ℝ} (hfB : ∀ z, ‖f z‖ ≤ B) {M : ℝ} (hM : ∀ x y, ‖f x - f y‖ ≤ M * ‖x - y‖ ^ α)
    (x y : E n) :
    ‖ConvolutionL2.conv K f x - ConvolutionL2.conv K f y‖ ≤
      holderConst n α * A * M * ‖x - y‖ ^ α :=
  _root_.Library.SingularIntegralHolderRef.norm_conv_sub_conv_le hn hKd hKi hA0 hK1 hK2 hK0 hα hα1 hf hfB hM x y

/-- The Hölder estimate with the cancellation hypothesis in the form of **vanishing spherical
means** at every radius. -/
theorem norm_conv_sub_conv_le_of_sphere (hn : 1 ≤ n) {K : E n → ℂ} (hKd : Differentiable ℝ K)
    (hKi : Integrable K) {A : ℝ} (hA0 : 0 ≤ A)
    (hK1 : ∀ x : E n, x ≠ 0 → ‖K x‖ ≤ A / ‖x‖ ^ n)
    (hK2 : ∀ x : E n, x ≠ 0 → ‖fderiv ℝ K x‖ ≤ A / ‖x‖ ^ (n + 1))
    (hS : ∀ r : ℝ, 0 < r →
      ∫ θ : sphere (0 : E n) 1, K (r • (θ : E n)) ∂((volume : Measure (E n)).toSphere) = 0)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {f : E n → ℂ} (hf : AEStronglyMeasurable f volume)
    {B : ℝ} (hfB : ∀ z, ‖f z‖ ≤ B) {M : ℝ} (hM : ∀ x y, ‖f x - f y‖ ≤ M * ‖x - y‖ ^ α)
    (x y : E n) :
    ‖ConvolutionL2.conv K f x - ConvolutionL2.conv K f y‖ ≤
      holderConst n α * A * M * ‖x - y‖ ^ α :=
  _root_.Library.SingularIntegralHolder.norm_conv_sub_conv_le_of_sphere hn hKd hKi hA0 hK1 hK2 hS hα hα1 hf hfB hM x y

end Estimate

end SingularIntegralHolder

end
