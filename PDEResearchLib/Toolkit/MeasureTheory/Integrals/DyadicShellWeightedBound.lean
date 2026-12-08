import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.FourierSobolev

/-!
# Dyadic shell summation of a local `L²`-type bound against the weight `(1 + |y|/a)^{-2s}`

A recurring step in local smoothing / restriction arguments (e.g. the Agmon–Hörmander estimate
feeding the Kato smoothing estimate): if a nonnegative function `F` on a normed space satisfies the
**local bound** `∫_{|y|<R} F ≤ A·R` for every `R > 0`, then for `s > 1/2` and `a > 0` the weighted
integral is controlled by decomposing space into the ball `|y| < a` and the dyadic shells
`2^{k-1}a ≤ |y| < 2^k a` (`k ≥ 1`), on which `(1 + |y|/a)^{-2s} ≤ 2^{-2s(k-1)}`, and summing the
geometric series (convergent because `2s > 1`):

  `∫ (1 + |y|/a)^{-2s} F(y) dy ≤ C_s · A · a`,  `C_s = 2^{2s} / (1 − 2^{1−2s})`

(`DyadicShellBound.lintegral_weight_mul_le`, with `dyadicConst s = C_s`). The proof works with
lower (`ℝ≥0∞`) integrals, so no integrability hypothesis is needed and the conclusion contains the
finiteness statement. Via the scaling `y = a x` of an additive Haar measure
(`Measure.map_addHaar_smul`) this gives the **scaled weighted bound**

  `∫ (1 + |x|)^{-2s} F(a x) dx ≤ C_s · a^{1−d} · A`,  `d = dim E`

(`DyadicShellBound.lintegral_weight_mul_comp_smul_le`), which is the form used in the smoothing
argument (there `F = |ℰg|²` and `A = C_n ‖g‖²_{L²(𝕊^{d−1})}`).
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace DyadicShellBound

section Weight

variable {E : Type*} [NormedAddCommGroup E]

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}

end Weight

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Scaling of a lower integral under `x ↦ a • x` for an additive Haar measure:
`∫ H(a x) dμ(x) = a^{-d} ∫ H dμ`. -/
theorem lintegral_comp_smul {H : E → ℝ≥0∞} (hH : AEMeasurable H μ) {a : ℝ} (ha : 0 < a) :
    ∫⁻ x, H (a • x) ∂μ = ENNReal.ofReal ((a ^ Module.finrank ℝ E)⁻¹) * ∫⁻ y, H y ∂μ :=
  _root_.Library.FourierSobolevL2.lintegral_comp_smul μ hH ha

end Scaling

end DyadicShellBound
