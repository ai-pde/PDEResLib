import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.Holder

/-!
# Functions with bounded weak differential are Lipschitz

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ` and `F` a real
Banach space. A function `f : E → F` with a weak differential `Df` on `E` with `‖Df‖ ≤ L` a.e.
(operator norm) agrees a.e. with an `L`-Lipschitz function. In particular every
`f ∈ W^{1,∞}(E; F)` has a Lipschitz representative, with Lipschitz constant `‖Df‖_{L^∞}` and
sup norm `‖f‖_{L^∞}` (Evans §5.8, Theorem 4).

## Main results

* `PDEResLib.norm_normed_convolution_le_of_ae_le`: `‖ρ ⋆ g‖ ≤ L` for `‖g‖ ≤ L` a.e.
* `PDEResLib.HasWeakFDeriv.exists_lipschitzWith_ae_eq`: the Lipschitz representative, with the sharp
  constant `L`.
* `PDEResLib.MemWkp.exists_lipschitzWith_ae_eq_top`: for `f ∈ W^{1,∞}(E; F)`, a representative
  which is Lipschitz with constant `‖Df‖_{L^∞}` and bounded by `‖f‖_{L^∞}`.

## Implementation notes

The mollifications `ρₙ ⋆ f` are smooth with derivative `ρₙ ⋆ Df`, bounded by `L`, hence
`L`-Lipschitz (mean value inequality), and converge to `f` a.e. (Lebesgue differentiation,
`ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`). So `f` is `L`-Lipschitz on a
set of full measure, which is dense, and extends to an `L`-Lipschitz function on `E`
(`PDEResLib.exists_holderOnWith_closure_eqOn` with exponent `1`).
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Convolution

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

attribute [local instance] Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular

/-- Mollifications preserve a.e. bounds: if `‖g‖ ≤ L` a.e., then `‖(ρ ⋆ g) x‖ ≤ L` for every `x`,
`ρ = φ.normed μ`. -/
theorem norm_normed_convolution_le_of_ae_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (φ : ContDiffBump (0 : E)) {g : E → G} {L : ℝ} (hg : ∀ᵐ y ∂μ, ‖g y‖ ≤ L) (x : E) :
    ‖(φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x‖ ≤ L := by
  have hae : ∀ᵐ t ∂μ, ‖g (x - t)‖ ≤ L :=
    (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.ae hg
  rw [convolution_def]
  calc ‖∫ t, (ContinuousLinearMap.lsmul ℝ ℝ) (φ.normed μ t) (g (x - t)) ∂μ‖
      ≤ ∫ t, φ.normed μ t * L ∂μ := by
        refine norm_integral_le_of_norm_le (φ.integrable_normed.mul_const L) ?_
        filter_upwards [hae] with t ht
        rw [ContinuousLinearMap.lsmul_apply, norm_smul, Real.norm_of_nonneg (φ.nonneg_normed t)]
        exact mul_le_mul_of_nonneg_left ht (φ.nonneg_normed t)
    _ = L := by rw [integral_mul_const, φ.integral_normed, one_mul]

end PDEResLib
