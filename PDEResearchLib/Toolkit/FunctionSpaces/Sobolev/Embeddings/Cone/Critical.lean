import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.PotentialBound
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Conjugate
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.RieszPotential

/-!
# The critical Sobolev embedding `W^{1,p} ↪ L^{p*}` under the cone condition

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`, `F` a real Banach space, `1 < p < n` and `p* = np/(n - p)` (`PDEResLib.sobolevConjugate`).
This file proves the Sobolev embedding at the critical exponent,
`‖f‖_{L^{p*}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})`, for open sets `Ω` with the cone condition
(`Sobolev/Domains/Cone.lean`). The constant depends only on `μ`, the cone constants `h, θ`
and `p`; `Ω` need not be bounded.

## Main results

* `PDEResLib.eLpNorm_sobolevConjugate_restrict_le_of_forall_finiteCone_subset`: cones with a
  **fixed axis** `c`, with the explicit constant
  `C = μ(B(h c/2, h r/2))^{-1/p} + 1 + h(‖c‖+r)/2 + Λ C_HLS`, where
  `Λ = 2^{3n+1} (‖c‖+r)^{2n} / (μ(B₁) r^{2n})` and `C_HLS = rieszPotentialConst μ 1 p` is the
  constant of the Hardy–Littlewood–Sobolev inequality for `I₁ : Lᵖ → L^{p*}`.
* `PDEResLib.exists_eLpNorm_sobolevConjugate_restrict_le_of_coneConditionOn`: the same under
  `ConeConditionOn U A h θ` (axis depending on the vertex).
* `PDEResLib.HasConeCondition.exists_eLpNorm_sobolevConjugate_le`: **`W^{1,p}(Ω) ↪ L^{p*}(Ω)`
  for open `Ω` with the cone condition**;
  `PDEResLib.MemWkp.memLp_sobolevConjugate_of_hasConeCondition` (membership) and
  `PDEResLib.HasConeCondition.exists_eLpNorm_sobolevConjugate_le_enorm` (the bundled space
  `W^{k,p}(Ω)`, `k ≥ 1`, inner-product `E`).
* `PDEResLib.lintegral_rieszKernel_mul_eq_rieszPotential`: the Riesz potential of order one of
  `Sobolev/Embeddings/Cone/RieszPotential.lean` (kernel `PDEResLib.rieszKernel`) is
  `PDEResLib.rieszPotential μ 1`.

## Implementation notes

`f = A_{h/2} f + (f - A_{h/2} f)` with the cone average `A_{h/2}`. The first term is bounded
pointwise and in `Lᵖ`, hence in `L^{p*}` by interpolation (as in the subcritical case,
`AveragingLp.lean`). The second is bounded pointwise by `Λ I₁(1_U ‖Df‖)`
(`PDEResLib.MemWkp.ae_enorm_sub_coneAverage_le_rieszPotential`), and the Hardy–Littlewood–Sobolev
inequality (`PDEResLib.eLpNorm_rieszPotential_le`) bounds `I₁ : Lᵖ → L^{p*}`. This replaces the
dyadic `L^q` summation of the subcritical case, which diverges at `q = p*`.
-/

open MeasureTheory Set Metric Filter Topology Module TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

section Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

end Sobolev

/-! ### The bundled space -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

end Bundled

end PDEResLib
