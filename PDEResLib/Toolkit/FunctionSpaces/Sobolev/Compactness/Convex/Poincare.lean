import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Convex.Rellich
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Compactness.Abstract

/-!
# The Poincaré–Wirtinger inequality on bounded convex sets

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` a
bounded convex open set, `F` a finite-dimensional real normed space and `1 ≤ p < ∞`. Every
`f ∈ W^{1,p}(Ω; F)` satisfies `‖f - ⨍_Ω f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}`, by compactness
(`Sobolev/Compactness/Convex/Rellich.lean`) and the constancy of functions with zero weak
differential (`Sobolev/Compactness/Convex/Constancy.lean`).

## Main results

* `PDEResLib.exists_eLpNorm_sub_setAverage_le_of_convex`: **the Poincaré–Wirtinger inequality**
  `‖f - ⨍_Ω f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` on bounded convex open sets.

## Implementation notes

The inequality is the compactness argument of `Sobolev/Poincare/Compactness/Abstract.lean`
with the Rellich–Kondrachov theorem `PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_of_convex`,
so the constant is not explicit. Its scaled form on balls is in
`Sobolev/Compactness/Convex/Ball.lean`.
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal

noncomputable section

namespace PDEResLib

/-! ### The Poincaré–Wirtinger inequality -/

section Wirtinger

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Poincaré–Wirtinger inequality on bounded convex sets**: for `Ω` bounded, convex and open,
`1 ≤ p < ∞` and `F` finite-dimensional, there is `C ≥ 0` with
`‖f - ⨍_Ω f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for every `f ∈ W^{1,p}(Ω; F)` (operator norm of `Df`). -/
theorem exists_eLpNorm_sub_setAverage_le_of_convex (hp : p ≠ ∞) (hΩc : Convex ℝ (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → F, MemWkp μ Ω p 1 f →
      eLpNorm (fun x ↦ f x - ⨍ y in Ω, f y ∂μ) p (μ.restrict Ω) ≤
        ENNReal.ofReal C * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) :=
  exists_eLpNorm_sub_setAverage_le_of_compact hΩc.isPreconnected hΩb.measure_lt_top.ne
    fun _ hf _ hfM hDfM ↦ MemWkp.exists_subseq_tendsto_eLpNorm_of_convex hp hΩc hΩb hf hfM hDfM

end Wirtinger

end PDEResLib
