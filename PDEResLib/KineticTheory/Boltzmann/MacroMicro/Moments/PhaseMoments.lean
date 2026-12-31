import PDEResLib.Toolkit.FunctionSpaces.TimeDependent.JointLp

/-! # Bounded velocity moments on the phase Hilbert space -/

open Filter MeasureTheory PDEResLib TimeDependent
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] [IsSeparable ν]

/-- Integrating a square-integrable phase field against a fixed velocity
test is bounded in the spatial square-integrable norm. -/
def velocityMomentCLM (ψ : Lp ℝ 2 ν) : Lp ℝ 2 (μ.prod ν) →L[ℝ] Lp ℝ 2 μ :=
  ((innerSL ℝ ψ).compLpL 2 μ).comp
    (lpUncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).symm.toContinuousLinearEquiv.toContinuousLinearMap

omit [SFinite μ] in
/-- The velocity moment against `ψ` is bounded by `‖ψ‖ ‖f‖`. -/
theorem norm_velocityMomentCLM_le (ψ : Lp ℝ 2 ν) (f : Lp ℝ 2 (μ.prod ν)) :
    ‖velocityMomentCLM ψ f‖ ≤ ‖ψ‖ * ‖f‖ := by
  have h := (innerSL ℝ ψ).norm_compLp_le
    ((lpUncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).symm f)
  change ‖(innerSL ℝ ψ).compLp ((lpUncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).symm f)‖ ≤ _
  simpa only [innerSL_apply_norm, LinearIsometryEquiv.norm_map] using h

omit [SFinite μ] in
/-- The Hilbert-space moment is the ordinary velocity integral on its
almost-everywhere representatives. -/
theorem velocityMomentCLM_apply_ae (ψ : Lp ℝ 2 ν) (f : Lp ℝ 2 (μ.prod ν)) :
    ⇑(velocityMomentCLM ψ f) =ᵐ[μ] fun x ↦ ∫ v, f (x, v) * ψ v ∂ν := by
  let g := (lpUncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).symm f
  filter_upwards [(innerSL ℝ ψ).coeFn_compLp' g,
    lpUncurry_symm_apply_ae ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f] with x hx hg
  change ((innerSL ℝ ψ).compLp g) x = _
  rw [hx, innerSL_apply_apply, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg] with v hv
  change ⟪ψ v, (g x) v⟫ = f (x, v) * ψ v
  rw [Real.inner_apply, hv, mul_comm]

end KineticTheory.Boltzmann
