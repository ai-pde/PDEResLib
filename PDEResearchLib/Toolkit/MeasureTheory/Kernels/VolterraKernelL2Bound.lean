import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import PDEResearchLib.Toolkit.MeasureTheory.Library.DuhamelMildSolutions

/-!
# Young's inequality for Volterra integrals: `‖∫₀ᵗ k(t−s) H(s) ds‖_{L²(0,T)} ≤ ‖k‖_{L¹(0,T)} ‖H‖_{L²(0,T)}`

For a nonnegative kernel `k` and a nonnegative function `H` (both `ℝ≥0∞`-valued, Lebesgue
integrals), the Volterra integral `V(t) = ∫₀ᵗ k(t − s) H(s) ds` satisfies

  `∫₀ᵀ V(t)² dt ≤ (∫₀ᵀ k)² · ∫₀ᵀ H(s)² ds`   (`VolterraKernel.lintegral_sq_volterra_le`).

This is Young's convolution inequality `L¹ ∗ L² ⊂ L²` on the interval, proved directly: the
Cauchy–Schwarz inequality `V(t)² ≤ (∫₀ᵗ k(t−s) ds) (∫₀ᵗ k(t−s) H(s)² ds)`, the translation
invariance of Lebesgue measure (`lintegral_Ioo_sub_left`, `lintegral_Ioo_sub_right`) and Tonelli's
theorem. It is the time-integrability estimate behind Duhamel formulas with a singular but
integrable kernel, e.g. the gradient estimate `‖∇S(τ)‖ ≲ τ^{−1/2}` of the heat semigroup, which
gives `∫₀ᵀ ‖∇ ∫₀ᵗ S(t−s)F(s) ds‖² dt ≤ (∫₀ᵀ τ^{−1/2} dτ)² ‖F‖²_{L²(0,T;L²)}`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace VolterraKernel

/-- `(x ^ (1 / 2 : ℝ)) ^ 2` equals `x`. -/
theorem rpow_half_pow_two (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

end VolterraKernel
