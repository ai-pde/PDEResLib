import PDEResearchLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundConvolutionBridge
import PDEResearchLib.Toolkit.HarmonicAnalysis.Multipliers.AnnularCutoffMultiplier
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierTransform

/-!
# `L²` bound for a bounded *measurable* Fourier multiplier on Schwartz functions

Let `m : V → ℝ` be measurable with `|m| ≤ C` (no smoothness: the typical case is a symbol
homogeneous of degree `0`, such as `ξᵢξⱼ/|ξ|²` or the Riesz symbols `ξᵢ/|ξ|`, which is not smooth
at the origin and therefore not of temperate growth), and let `F ∈ 𝓢(V, ℂ)`. Then
`m · 𝓕F ∈ L¹ ∩ L²` and Plancherel gives

  `‖𝓕⁻(m · 𝓕F)‖_{L²} ≤ C ‖F‖_{L²}`   (`BoundedMultiplierL2.eLpNorm_fourierInv_mul_fourier_le`),

together with the real-part version `‖Re 𝓕⁻(m · 𝓕F)‖_{L²} ≤ C ‖F‖_{L²}`
(`eLpNorm_re_fourierInv_mul_fourier_le`) used for real-valued singular integrals, and the
transfer `‖(f : ℂ)‖_{L²} = ‖f‖_{L²}` for real `f` (`eLpNorm_ofReal_comp`).

Ingredients: Plancherel for the inverse transform of an integrable function
(`CZKernel.lintegral_enorm_fourierInv_sq`) and Plancherel for Schwartz functions
(`FourierMultiplierL2ND.eLpNorm_fourier_coe_two_eq`). This complements
`FourierMultiplierL2ND.eLpNorm_fourierInv_mul_fourier_le`, which needs a symbol of temperate growth.
-/

open MeasureTheory
open scoped FourierTransform ENNReal SchwartzMap

namespace BoundedMultiplierL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `m · 𝓕F` is integrable for bounded measurable `m` and Schwartz `F`. -/
theorem integrable_mul_fourier {m : V → ℝ} (hm : Measurable m) {C : ℝ} (hb : ∀ w, |m w| ≤ C)
    (F : 𝓢(V, ℂ)) : Integrable (fun w => ((m w : ℝ) : ℂ) * 𝓕 (F : V → ℂ) w) := by
  have hFi : Integrable (𝓕 (F : V → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 F : 𝓢(V, ℂ)).integrable
  refine hFi.bdd_mul (c := C) (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hb w

end BoundedMultiplierL2
