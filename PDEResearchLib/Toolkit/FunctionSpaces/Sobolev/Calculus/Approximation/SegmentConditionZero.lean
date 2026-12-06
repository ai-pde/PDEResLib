import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.SegmentCondition

/-!
# Zero extensions and `W₀^{k,p}` under the segment condition

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
Banach space, `1 ≤ p < ∞` and `Ω ⊆ E` open with the segment condition
(`PDEResLib.HasSegmentCondition`). If the extension of `u` by zero lies in `W^{k,p}(E; F)`, then
`u ∈ W₀^{k,p}(Ω; F)`. With `MemWkpZero.memWkp_indicator` this characterises `W₀^{k,p}(Ω)` as the
functions whose zero extension is Sobolev on `E`, for every `k` and every open set with the
segment condition (bounded or not). It is step B of `W₀^{1,p}(Ω) = ker trace`.

## Main results

* `PDEResLib.HasSegmentCondition.memWkpZero_of_memWkp_indicator`: zero extension in
  `W^{k,p}(E)` implies `W₀^{k,p}(Ω)`.
* `PDEResLib.HasSegmentCondition.memWkpZero_iff_memWkp_indicator`: the equivalence.
* Corollaries for Lipschitz and `C^m` boundaries.

## Implementation notes

* Design: `Core/Design-Note/TRACES-DESIGN-2026-11-25.md`, wave T0c.
* Proof: cut `f = 1_Ω u` off at infinity
  (`MemWkp.tendsto_eLpNorm_weakIteratedFDeriv_cutoff_smul_sub` on `E`), split it with the
  partition of unity adapted to the segment condition (`exists_segment_partition`,
  `Calculus/Approximation/SegmentCondition.lean`) into pieces `g` vanishing outside `Ω ∩ S`, `S`
  compact inside a segment neighbourhood with direction `y`. The translate `g (· - t • y)`,
  `0 < t < 1`, vanishes outside the compact set `(closure Ω ∩ S) + t • y ⊆ Ω`, so it is in
  `W₀^{k,p}(Ω)` (`MemWkp.memWkpZero_of_ae_eq_zero`), and it tends to `g` in `W^{k,p}(E)` as `t → 0`
  (continuity of translations). Since `f` vanishes outside `Ω`, translating *inward* needs no
  separate mollification: it is inside `memWkpZero_of_ae_eq_zero`.
-/

open MeasureTheory TopologicalSpace Filter Set Metric Function
open scoped ContDiff Topology ENNReal NNReal

noncomputable section

namespace PDEResLib

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ}

end PDEResLib
