import Mathlib
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierMultipliers
import PDEResearchLib.Toolkit.FunctionalAnalysis.MeanValueInequality.Library.MeanValueInequality
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.Distributions
import PDEResearchLib.Toolkit.FunctionalAnalysis.HomogeneousDistributions.Library.HomogeneousDistributions

/-! ## L338: Principal values of homogeneous kernels of degree `−d` with vanishing spherical mean -/

/-!
# Principal values of homogeneous kernels of degree `−d`

Let `E` be a nontrivial finite-dimensional real normed space of dimension `d` with an additive
Haar measure, `σ = volume.toSphere` the induced surface measure on the unit sphere, and
`f : E → ℝ` continuous on `E ∖ {0}`, homogeneous of degree `−d`
(`f (r • x) = r^{−d} f x`, `r > 0`, `x ≠ 0`), with vanishing spherical mean `∫_S f dσ = 0`.

* `principalValue f φ = ∫_{‖x‖≤1} f (φ − φ(0)) + ∫_{‖x‖>1} f φ` — the principal value
  functional;
* integrability: `integrableOn_mul_compl_closedBall_of_continuousOn`,
  `integrableOn_abs_mul_norm_closedBall`, `integrableOn_mul_sub_closedBall`;
* annulus identities `setIntegral_annulus_of_isHomogeneous`, `setIntegral_abs_annulus`,
  `setIntegral_annulus_eq_zero`, `setIntegral_abs_mul_norm_closedBall`, positivity
  `integral_abs_sphere_pos` and non-integrability `not_integrableAtFilter_nhds_zero`;
* the split `setIntegral_compl_closedBall_eq_split` and existence of the limit
  `tendsto_setIntegral_compl_closedBall`;
* the continuity estimate `exists_abs_principalValue_le_of_isCompact`, the distribution
  `exists_distribution_eq_principalValue`, agreement with `f` off `0`
  (`principalValue_eq_integral_of_notMem_tsupport`) and homogeneity of degree `−d`
  (`isHomogeneousDistribution_of_eq_principalValue`, via `setIntegral_compl_closedBall_dilate`).

Encoding: annuli are `closedBall 0 a \ closedBall 0 ε` and exteriors `(closedBall 0 a)ᶜ`; kernels
and test functions are plain functions with explicit hypotheses; the distribution is obtained as an
existence (`∃ T : 𝓓'(E, ℝ), ∀ φ, T φ = …`).
Reference: `PDE/Background/FunctionalAnalysis/PrincipalValueHomogeneousND.lean`.
-/

namespace Library

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped Distributions ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

end Library

namespace Library

/-! ## L534: The principal value `PV(1/x)` on the line: the splitting `∫_{0<|x|≤1} (φ(x) − φ(0))/x + ∫_{|x|>1} φ(x)/x`, the seminorm bound, `PV(1/x) ∈ 𝓢'(ℝ)`, the regularisations `x/(x² + ε²)` and `1/(x ± iε)` (Sokhotski–Plemelj), the Fourier transform `−i√(π/2) sgn ξ` -/

/-!
Encoding. The value `⟨PV(1/x), φ⟩` is written inline as the symmetrised integral
`∫ x in Ioi 0, (φ x − φ (−x)) / x`, exactly as the Library's L245
(`Library.lineDerivOp_toDistribution_log_abs_apply`); the truncated integrals are written inline as
`∫ x in {x : ℝ | ε < |x|}, φ x / x`. No `pv`/`truncated` definitions are introduced, so every
statement below can be read and applied without unfolding anything; the link between the two
inline forms is `tendsto_truncated_div` (and, for Schwartz functions, the tempered distribution of
`exists_temperedDistribution_tendsto_truncated`). Test functions are `φ : ℝ → 𝕜` (`𝕜 = ℝ, ℂ`)
with the hypotheses the estimates consume (differentiable, `‖φ'‖ ≤ K`, `‖x φ(x)‖ ≤ M` or
`(1 + |x|)² ‖φ(x)‖ ≤ P`), or complex Schwartz functions `𝓢(ℝ, ℂ)` where the claim is about
`𝓢'(ℝ)`. The unitary Fourier transform of a Schwartz function is the Library's
`FourierSchwartz.unitaryS` (L115; on `ℝ`, `φ̂(ξ) = (2π)^{−1/2} ∫ e^{−ixξ} φ(x) dx`).

Relation to L338 (above): its `principalValue`, `setIntegral_compl_closedBall_eq_split`,
`tendsto_setIntegral_compl_closedBall` and `exists_distribution_eq_principalValue` treat degree-`−d`
homogeneous kernels (in `d = 1` including `1/x`) for real-valued compactly supported test functions
truncated by `closedBall`; this section covers `𝕜`/`ℂ`-valued test functions with decay bounds
(`‖x φ(x)‖ ≤ M`, `(1 + |x|)² ‖φ(x)‖ ≤ P`), Schwartz functions and the `𝓢'(ℝ)` element.

Reference: `PDE.Background.FunctionalAnalysis.PrincipalValue`
(`PDE/Background/FunctionalAnalysis/{PrincipalValueDistribution1D, PrincipalValueSchwartzSplit1D,
PrincipalValueFourierTransform1D}.lean`).
-/

open MeasureTheory Set Filter Topology Complex
open scoped SchwartzMap

namespace PrincipalValue

section Splitting

variable {𝕜 : Type*} [RCLike 𝕜]

end Splitting

/-! ### `PV(1/x)` as a tempered distribution -/

/-! ### Regularisations: `x/(x² + ε²)` and `1/(x ± iε)` -/

/-! ### The Fourier transform of `PV(1/x)` -/

end PrincipalValue

end Library
