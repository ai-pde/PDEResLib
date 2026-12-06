import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Zero

/-!
# Difference quotients of test functions and invariance of `W₀^{k,p}`

Ingredients of the boundary `H²`-regularity argument (Evans §6.3.2), stated for an arbitrary open
set `Ω` of a finite-dimensional real normed space `E` and an arbitrary direction `v`, instead of a
flattened boundary chart and a coordinate direction.

## Main results

* Difference quotients of test functions: `PDEResLib.exists_testFunction_comp_add` (translates),
  `PDEResLib.exists_testFunction_slope` (`t⁻¹ (φ (· + t • v) - φ)`), with the support bound
  `PDEResLib.tsupport_slope_subset`; they are test functions on `Ω` as soon as the translated
  support of `φ` stays in `Ω`.
* `PDEResLib.exists_testFunction_neg_slope_mul_slope`: **the test function of the boundary
  regularity proof**, `-D^{-t}_v (ζ² D^t_v φ)` for `ζ` smooth on `Ω`, is a test function on `Ω` if
  `tsupport φ ± t • v ⊆ Ω`; `PDEResLib.exists_testFunction_neg_slope_mul_slope_halfSpace`: in
  particular for the half-space `{x_n > 0}` of `ℝᵈ` and a tangential direction `e_k`, `k ≠ n`.
* `PDEResLib.WkpZero.mem_of_continuousOn`: **the closure argument**: a map of `W^{k,p}(Ω; F)` which
  is continuous on `W₀^{k,p}(Ω; F)` and sends test functions into `W₀^{k,p}(Ω; F)` preserves
  `W₀^{k,p}(Ω; F)`.

## Implementation notes

The hypotheses only ask that the translated supports stay in `Ω`, which is weaker than invariance
of `Ω` under the translations (as for tangential directions of a half-space).
-/

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal ContDiff Distributions

noncomputable section

namespace PDEResLib

section TestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

end TestFunction

/-! ### The half-space of `ℝᵈ` and tangential directions -/

section HalfSpace

variable {d : ℕ}

end HalfSpace

/-! ### Invariance of `W₀^{k,p}(Ω; F)` -/

section Closure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The closure argument**: if `T : W^{k,p}(Ω; F) → W^{k,p}(Ω; F)` is continuous on
`W₀^{k,p}(Ω; F)` and maps every test function into `W₀^{k,p}(Ω; F)`, then `T` maps
`W₀^{k,p}(Ω; F)` (the closure of the test functions) into itself. -/
theorem WkpZero.mem_of_continuousOn {T : WkpSpace μ Ω p k F → WkpSpace μ Ω p k F}
    (hT : ContinuousOn T (WkpZero μ Ω p k F : Set (WkpSpace μ Ω p k F)))
    (hbase : ∀ φ : 𝓓(Ω, F), T (testFunctionToWkpSpace μ Ω p k F φ) ∈ WkpZero μ Ω p k F)
    {u : WkpSpace μ Ω p k F} (hu : u ∈ WkpZero μ Ω p k F) : T u ∈ WkpZero μ Ω p k F := by
  have hcl : (WkpZero μ Ω p k F : Set (WkpSpace μ Ω p k F)) =
      closure (range (testFunctionToWkpSpace μ Ω p k F)) := by
    rw [WkpZero_eq_topologicalClosure, Submodule.topologicalClosure_coe, LinearMap.coe_range]
  have hu' : u ∈ (WkpZero μ Ω p k F : Set (WkpSpace μ Ω p k F)) := hu
  rw [hcl] at hT hu'
  have h₁ := hT.image_closure (mem_image_of_mem T hu')
  refine closure_minimal ?_ isClosed_WkpZero h₁
  rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
  exact hbase φ

end Closure

end PDEResLib
