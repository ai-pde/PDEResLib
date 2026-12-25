import Mathlib.MeasureTheory.Function.L2Space

/-!
# `‖g‖² = ∫ ‖g‖²` on `L²(μ)` for an arbitrary measure space

The squared `L²` norm of an element `g : Lp F 2 μ` equals the Bochner integral of `‖g x‖²`
(`L2NormSq.norm_sq_eq_integral`). The library has this fact for Lebesgue measure on an inner product
space (`FourierMultiplierL2.norm_sq_eq_integral`) and on `ℝ`; this is the version for a general
σ-finite-free measure space (e.g. the product `ℝ × ℝⁿ` with its product Lebesgue measure, which is not
an inner product space), together with the companion identity for `MemLp.toLp`
(`L2NormSq.norm_toLp_sq_eq_integral`).
-/

open MeasureTheory
open scoped ENNReal

namespace L2NormSq

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]

/-- `‖g‖² = ∫ ‖g x‖² dμ` for `g ∈ L²(μ, F)`. -/
theorem norm_sq_eq_integral (g : Lp F 2 μ) : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have h := (Lp.memLp g).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  rw [Lp.norm_def, h, ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat]
  have := Real.rpow_inv_natCast_pow (x := ∫ x, ‖g x‖ ^ 2 ∂μ) (n := 2)
    (integral_nonneg fun x => by positivity) two_ne_zero
  simpa using this

/-- `‖toLp g‖² = ∫ ‖g x‖² dμ` for `g ∈ L²(μ, F)` given as a function. -/
theorem norm_toLp_sq_eq_integral {g : α → F} (hg : MemLp g 2 μ) :
    ‖hg.toLp g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

end L2NormSq
