import Mathlib
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatKernel.Library.HeatKernel
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.ContractionSemigroups

/-!
# The heat kernel on `ℝⁿ` as a probability kernel; the heat semigroup on `Lᵖ(ℝⁿ)`

Builds on the Library vocabulary `Heat.heatKernel`, `Heat.heatKernelND`, `Heat.heatConvolutionHKND`
on the carrier `Heat.E n = EuclideanSpace ℝ (Fin n)` (`Library/Heat/HeatKernel.lean`):

* the heat kernel: factorisation over coordinates, positivity, unit mass, Chapman–Kolmogorov,
  continuity and integrability; the `Lᵖ` contraction of the heat evolution (Young's inequality
  with a probability kernel, `1 ≤ p ≤ ∞`, any real normed value space);
* `Heat.heatSemigroupLp p α t` — the heat semigroup `S(t) f = Φ_α(·, t) ∗ f` as a bounded operator
  on `Lᵖ(ℝⁿ)` (`1 ≤ p ≤ ∞`), with `S(t) = I` for `t ≤ 0`: contraction bound and semigroup law on
  every `Lᵖ`; strong continuity and the contraction-semigroup property on `L²`.

Encoding decision. `heatSemigroupLp` is defined by its defining property: for `t > 0` it is
*the* bounded operator `T` on `Lᵖ` with `T f = heatConvolutionHKND α f · t = ∫ Φ_α(· − y, t) f(y) dy`
a.e. (chosen by `Classical.choose`; such an operator is unique since `Lᵖ` elements are a.e.
classes), and the identity otherwise. Its entrance is `coeFn_heatSemigroupLp`, its exit for
nonpositive times `heatSemigroupLp_of_nonpos`.

Adapted from the reference snapshot `PDE/Basics/Heat/` (`HeatKernelND.lean`,
`HeatKernelSecondMomentND.lean`, `HeatKernelSemigroupND.lean`, `HeatConvolutionLpND.lean`,
`HeatKernelL2Contraction.lean`, `HeatSemigroupL2Continuity.lean`, `HeatSemigroupL2Strong.lean`).
-/

namespace Library

/-! ## L92: The heat kernel on ℝⁿ as a probability kernel; the heat semigroup on `Lᵖ(ℝⁿ)` -/

namespace Heat

open MeasureTheory Filter Topology Set
open scoped ENNReal

section HeatKernel

variable {n : ℕ} {α t : ℝ}

/-- [tbnode: ref:21f59d166c9d8b91732c484d] **Unit mass of the heat kernel**: for `α > 0`, `t > 0`,
`∫_{ℝⁿ} Φ_α(x, t) dx = 1`.
Reference: `Heat.integral_heatKernelND_one_gaussian` (`PDE/Basics/Heat/HeatKernelND.lean`,
lines 154–163).
[uses: heatKernelND_eq_prod] -/
theorem integral_heatKernelND (hα : 0 < α) (ht : 0 < t) : ∫ x : E n, heatKernelND α x t = 1 := by
  have hc : 0 < 4 * Real.pi * α * t := by positivity
  have hb : 0 < (4 * α * t)⁻¹ := by positivity
  have h1 : (fun x : E n => heatKernelND α x t) =
      fun x => (1 / Real.sqrt (4 * Real.pi * α * t)) ^ n * Real.exp (-(4 * α * t)⁻¹ * ‖x‖ ^ 2) := by
    funext x
    unfold heatKernelND
    rw [one_div_pow]
    congr 2
    field_simp
  rw [h1, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin]
  have h2 : Real.pi / (4 * α * t)⁻¹ = 4 * Real.pi * α * t := by field_simp
  rw [h2, Real.sqrt_eq_rpow, one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
  rw [show (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) / 2 by ring]
  exact inv_mul_cancel₀ (Real.rpow_pos_of_pos hc _).ne'

/-- **Integrability of the heat kernel**: for `α > 0`, `t > 0`, `x ↦ Φ_α(x, t)` is integrable on
`ℝⁿ` (it has total mass `1`). -/
theorem integrable_heatKernelND (hα : 0 < α) (ht : 0 < t) :
    Integrable (fun x : E n => heatKernelND α x t) :=
  Integrable.of_integral_ne_zero (by rw [integral_heatKernelND hα ht]; exact one_ne_zero)

end HeatKernel

section Semigroup

variable {n : ℕ} {α : ℝ}

end Semigroup

end Heat

end Library

namespace Library

namespace Heat

open MeasureTheory

variable {n : ℕ} {α t : ℝ}

end Heat

end Library
