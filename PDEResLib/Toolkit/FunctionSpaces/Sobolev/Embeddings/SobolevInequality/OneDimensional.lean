import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.TestFunctionBound
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# `W₀^{1,1} ⊂ L^∞` in dimension one

For every open set `Ω ⊆ ℝ` and every `u ∈ W₀^{1,1}(Ω; F)` (`F` a real Banach space),
`‖u‖_{L^∞(Ω)} ≤ ‖u'‖_{L¹(Ω)}`, with constant `1`.

## Main results

* `PDEResLib.enorm_le_lintegral_enorm_deriv`: `‖φ(x)‖ ≤ ∫ ‖φ'‖` for `φ ∈ C¹_c(ℝ; F)`
  (fundamental theorem of calculus on `(-∞, x]`).
* `PDEResLib.eLpNorm_top_le_eLpNorm_fderiv_of_real`: `‖φ‖_∞ ≤ ‖φ'‖_{L¹}` for `φ ∈ C¹_c(ℝ; F)`.
* `PDEResLib.MemWkpZero.eLpNorm_top_le_of_real`: `‖u‖_{L^∞(Ω)} ≤ ‖u'‖_{L¹(Ω)}` for
  `u ∈ W₀^{1,1}(Ω; F)`, by density of test functions
  (`PDEResLib.MemWkpZero.eLpNorm_le_of_forall_contDiff`).
-/

open MeasureTheory TopologicalSpace Filter Topology Set
open scoped ENNReal ContDiff

noncomputable section

namespace PDEResLib

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- `‖φ(x)‖ ≤ ∫ ‖φ'‖` for `φ ∈ C¹_c(ℝ; F)` (fundamental theorem of calculus), in `ℝ≥0∞`. -/
theorem enorm_le_lintegral_enorm_deriv {φ : ℝ → F} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (x : ℝ) : ‖φ x‖ₑ ≤ ∫⁻ y, ‖deriv φ y‖ₑ := by
  have hint : Integrable (deriv φ) :=
    (hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := x) (m := 0)
    (fun y _ => (hφ.differentiable one_ne_zero y).hasDerivAt) hint.integrableOn
    (hc.is_zero_at_infty.mono_left atBot_le_cocompact)
  rw [sub_zero] at h
  rw [← ofReal_integral_norm_eq_lintegral_enorm hint, ← ofReal_norm, ← h]
  exact ENNReal.ofReal_le_ofReal ((norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hint.norm (ae_of_all _ fun _ => norm_nonneg _)))

/-- `‖φ‖_∞ ≤ ‖φ'‖_{L¹}` for `φ ∈ C¹_c(ℝ; F)` (fundamental theorem of calculus). -/
theorem eLpNorm_top_le_eLpNorm_fderiv_of_real {φ : ℝ → F} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) : eLpNorm φ ∞ volume ≤ eLpNorm (fderiv ℝ φ) 1 volume := by
  rw [eLpNorm_exponent_top hφ.continuous.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm (hφ.continuous_fderiv one_ne_zero).aestronglyMeasurable]
  refine essSup_le_of_ae_le _ (ae_of_all _ fun x => ?_)
  refine (enorm_le_lintegral_enorm_deriv hφ hc x).trans (le_of_eq ?_)
  simp_rw [← ofReal_norm, norm_deriv_eq_norm_fderiv]

/-- **`W₀^{1,1}(Ω) ⊂ L^∞(Ω)` in dimension one**: `‖u‖_{L^∞(Ω)} ≤ ‖u'‖_{L¹(Ω)}` for every open
`Ω ⊆ ℝ` and every `u ∈ W₀^{1,1}(Ω; F)` (`u'` the weak derivative, in the operator norm). -/
theorem MemWkpZero.eLpNorm_top_le_of_real {Ω : Opens ℝ} {f : ℝ → F}
    (hf : MemWkpZero volume Ω 1 1 f) :
    eLpNorm f ∞ (volume.restrict Ω) ≤
      eLpNorm (weakIteratedFDeriv volume Ω 1 f) 1 (volume.restrict Ω) := by
  have h := hf.eLpNorm_le_of_forall_contDiff (q := ∞) le_rfl 1 fun φ hφ hc => by
    rw [ENNReal.coe_one, one_mul]; exact eLpNorm_top_le_eLpNorm_fderiv_of_real hφ hc
  rwa [ENNReal.coe_one, one_mul] at h

end PDEResLib
