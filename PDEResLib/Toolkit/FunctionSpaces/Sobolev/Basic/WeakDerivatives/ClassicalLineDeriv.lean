import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDeriv

/-!
# Continuous directional derivatives are weak derivatives

If a continuous function has a continuous derivative along one direction `v` on an open set, then
this derivative is the weak derivative along `v`. No differentiability in other directions is
assumed, so the result applies to functions with different regularity in different variables, such
as functions of class `C^{2,1}` in space and time.

## Main results

* `PDEResLib.hasWeakLineDeriv_of_hasLineDerivAt`
-/

open MeasureTheory TopologicalSpace Set
open scoped Distributions

noncomputable section

namespace PDEResLib

/-- **A continuous derivative along `v` is a weak derivative along `v`.** -/
theorem hasWeakLineDeriv_of_hasLineDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {f g : E → F} {v : E}
    (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    (h : ∀ x ∈ Ω, HasLineDerivAt ℝ f (g x) x v) : HasWeakLineDeriv μ Ω f v g := by
  have hf' : LocallyIntegrableOn f Ω μ := hf.locallyIntegrableOn Ω.isOpen.measurableSet
  have hg' : LocallyIntegrableOn g Ω μ := hg.locallyIntegrableOn Ω.isOpen.measurableSet
  refine ⟨hf', hg', fun φ ↦ ?_⟩
  rw [setIntegral_fderiv_testFunction_smul_eq_integral, setIntegral_testFunction_smul_eq_integral]
  have h1 := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (integrable_fderiv_testFunction_smul φ v hf')
    (TestFunction.integrable_smul φ hg') (TestFunction.integrable_smul φ hf')
    (fun x _ ↦ ((φ.contDiff.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt v)
    fun x hx ↦ h x (φ.tsupport_subset hx)
  simp only [ContinuousLinearMap.lsmul_apply] at h1
  rw [h1, neg_neg]

end PDEResLib
