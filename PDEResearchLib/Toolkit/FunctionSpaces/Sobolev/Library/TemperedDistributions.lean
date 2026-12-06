import Mathlib
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.Distributions

/-! ## L336: Tempered distributions: tempered extensions of distributions, bounded functions and their derivatives, Dirac combs on the line -/

/-!
# Tempered distributions

Vocabulary (on a real normed space `E`):
* `testFunctionToSchwartz φ` — a real test function `φ ∈ 𝓓(Ω, ℝ)` as a complex Schwartz function;
* `IsTemperedExtension G T` — `G ∈ 𝓢'(E, ℂ)` agrees with `T ∈ 𝓓'(E, ℝ)` on real test functions;
* `IsTemperedDistribution T` — `T` has a tempered extension (constructor
  `isTemperedDistribution_of_real`: a continuous functional on the real Schwartz space);
* `temperedDistributionOfBounded hc hM` — `T_H` for a bounded continuous `H : E → ℂ`
  (`temperedDistributionOfBounded_apply`, `norm_temperedDistributionOfBounded_apply_le`).

Results on the line: the derivative of `T_H` (`derivCLM_temperedDistributionOfBounded_apply`,
`norm_derivCLM_temperedDistributionOfBounded_apply_le`); a continuous function with a bounded
antiderivative is tempered (`isTemperedExtension_derivCLM_temperedDistributionOfBounded`,
`isTemperedDistribution_of_hasDerivAt_bounded`); `eˣ` is not tempered
(`not_isTemperedDistribution_toDistribution_exp`). Schwartz seminorm facts:
`seminorm_compSubConstCLM_le` (translates), `one_add_pow_mul_norm_apply_le` (pointwise decay),
`exists_norm_apply_le_sum_seminorm` (finitely many seminorms bound a tempered distribution).
Dirac combs `Σ aₖ δₖ` are tempered iff `aₖ` grows polynomially
(`exists_temperedDistribution_hasSum_of_polyGrowth`,
`polyGrowth_of_exists_temperedDistribution_hasSum`, `exists_hasSum_smul_delta_pnat_iff`).

Encoding: Mathlib's `𝓓'` uses real test functions and Mathlib's `𝓢'` complex Schwartz functions;
`testFunctionToSchwartz` is the bridge. Reference:
`PDE/Background/FunctionalAnalysis/TemperedRegularDistribution1D.lean`, `TemperedDiracComb.lean`.
-/

namespace Library

open MeasureTheory Set Filter Topology TopologicalSpace SchwartzMap
open scoped Distributions ContDiff SchwartzMap

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end Extension

section Bounded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).HasTemperateGrowth]

/-- The **tempered distribution of a bounded continuous function** `H : E → ℂ`
(`‖H‖ ≤ M`): `φ ↦ ∫ φ H` (`temperedDistributionOfBounded_apply`).
Encoding: Mathlib's `MeasureTheory.Lp.toTemperedDistribution` of `H ∈ L^∞`; the hypotheses are
explicit so that `H` and its bound stay visible to callers.
Reference: `TemperedRegular1D.ofBounded`
(`PDE/Background/FunctionalAnalysis/TemperedRegularDistribution1D.lean`, lines 70–72, on `ℝ`). -/
noncomputable def temperedDistributionOfBounded {H : E → ℂ} {M : ℝ} (hc : Continuous H)
    (hM : ∀ x, ‖H x‖ ≤ M) : 𝓢'(E, ℂ) :=
  Lp.toTemperedDistribution
    ((memLp_top_of_bound (μ := (volume : Measure E)) hc.aestronglyMeasurable M
      (ae_of_all _ hM)).toLp H)

end Bounded

section BoundedLine

end BoundedLine

section ExpNotTempered

end ExpNotTempered

section DiracComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end DiracComb

end Library

namespace Library

open MeasureTheory Filter TemperedDistribution
open scoped FourierTransform SchwartzMap

section DiracFourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end DiracFourier

end Library
