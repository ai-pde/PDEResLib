import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Compactness.PoincareWirtinger
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Consequences of compactness: Poincaré inequalities for classes and weak convergence

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` a
bounded convex open set, `F` a finite-dimensional real normed space and `1 ≤ p < ∞`. The
Rellich–Kondrachov theorem on `Ω` (`Sobolev/Compactness/Convex.lean`) gives the following.

## Main results

* `PDEResLib.exists_eLpNorm_le_of_convex_of_forall_tendsto_const`: **Poincaré inequality for a
  class by compactness**. If `S ⊆ W^{1,p}(Ω; F)` is invariant under multiplication by positive
  scalars and no `W^{1,p}(Ω)`-limit of elements of `S` is a nonzero constant, then
  `‖f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for all `f ∈ S`.
* `PDEResLib.exists_eLpNorm_le_of_convex_of_measure_le`: **Poincaré inequality for functions
  with a large zero set**: for `m > 0` there is `C` with `‖f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for every
  `f ∈ W^{1,p}(Ω; F)` vanishing on a measurable subset of `Ω` of measure at least `m`.
* `PDEResLib.exists_norm_le_of_forall_tendsto_dual`: a sequence of a real normed space along
  which every continuous linear functional converges is bounded (uniform boundedness).
* `PDEResLib.WkpSpace.tendsto_toLp_of_convex_of_weak`: **weak convergence in `W^{1,p}(Ω)`
  implies strong convergence in `Lᵖ(Ω)`** (inner-product space `E`, bundled spaces), an instance of
  the domain-independent `PDEResLib.WkpSpace.tendsto_toLp_of_weak_of_totallyBounded` (any Banach
  space `F`).

## Implementation notes

The Poincaré inequalities are instances of the compactness argument of
`Sobolev/Poincare/Compactness/Abstract.lean`, with
`PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_of_convex`.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### Uniform boundedness of weakly convergent sequences -/

/-- **Weakly convergent sequences are bounded**: if `ℓ (x n)` converges for every continuous
linear functional `ℓ` on a real normed space `X`, then `(‖x n‖)` is bounded. -/
theorem exists_norm_le_of_forall_tendsto_dual {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x : ℕ → X}
    (h : ∀ ℓ : StrongDual ℝ X, ∃ a : ℝ, Tendsto (fun n => ℓ (x n)) atTop (𝓝 a)) :
    ∃ C : ℝ, ∀ n, ‖x n‖ ≤ C := by
  set g : ℕ → StrongDual ℝ (StrongDual ℝ X) := fun n =>
    NormedSpace.inclusionInDoubleDual ℝ X (x n) with hg_def
  have hg : ∀ ℓ : StrongDual ℝ X, ∃ C, ∀ n, ‖g n ℓ‖ ≤ C := fun ℓ => by
    obtain ⟨a, ha⟩ := h ℓ
    obtain ⟨C, hC⟩ := ha.norm.bddAbove_range
    exact ⟨C, fun n => by simpa [g, NormedSpace.dual_def] using hC ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hg
  exact ⟨C, fun n => by
    rw [← (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map (x n)]
    exact hC n⟩

/-! ### Poincaré inequalities by compactness -/

section Poincare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

end Poincare

/-! ### Weak convergence in `W^{1,p}` -/

section WeakReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

end WeakReduction

section Weak

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

end Weak

end PDEResLib
