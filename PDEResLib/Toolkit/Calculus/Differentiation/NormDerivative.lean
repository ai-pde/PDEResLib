import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The derivative of the norm

Mathlib differentiates `‖·‖²` (`hasStrictFDerivAt_norm_sq`); away from the origin the norm itself
of a real inner product space is strictly differentiable with derivative `h ↦ ⟪x, h⟫/|x|`:

* `PDEResLib.hasStrictFDerivAt_norm`; the non-strict form is
  `(hasStrictFDerivAt_norm hx).hasFDerivAt`.
-/

open scoped RealInnerProductSpace

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative of the norm at `x ≠ 0` is `h ↦ ⟪x, h⟫/|x|`. -/
theorem hasStrictFDerivAt_norm {x : E} (hx : x ≠ 0) :
    HasStrictFDerivAt (fun y : E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h := (hasStrictFDerivAt_norm_sq x).sqrt (by positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  refine h.congr_fderiv ?_
  ext y
  simp
  field_simp

end PDEResLib
