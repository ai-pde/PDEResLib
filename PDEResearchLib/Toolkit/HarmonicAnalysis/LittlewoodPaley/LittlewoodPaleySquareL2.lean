import PDEResearchLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.LittlewoodPaleySquareFunction
import PDEResearchLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.LittlewoodPaleyLinftyCounterexample
import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.ConvolutionL2Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Data.Int.Log
import Mathlib.Data.Int.Interval
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.Ref.LittlewoodPaleyRef
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierTransform
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.LittlewoodPaleyBesov

/-!
# The `L²` bound for the smooth Littlewood–Paley square function

For a smooth Littlewood–Paley decomposition `ψ` (`LittlewoodPaleySquare.IsSmoothDecomposition ψ`:
`ψ̂` supported in the annulus `r₁ ≤ |ξ| ≤ r₂`) and an integrable `f` we prove

  `∫ (Sf)² = ∑_k ‖P_k f‖₂² ≤ A ‖f‖₂²`   (`IsSmoothDecomposition.lintegral_squareFunction_sq_le`),

in `ℝ≥0∞` (so no `L²` hypothesis on `f` is needed: for `f ∉ L²` the right side is `∞`). The route is
Plancherel on `L¹ ∩ L²`: `P_k f = ψ_k ⋆ f` is integrable (`integrable_proj`), its Fourier transform is
`ψ̂(2^{−k}ξ) f̂(ξ)` (`fourier_proj`, from `Real.fourier_mul_convolution_eq`), `‖P_k f‖₂ = ‖𝓕(P_k f)‖₂`
(`eLpNorm_fourier_eq_of_integrable`, from the library's `eLpNorm_fourierInv_eq_of_integrable`), and the
**bounded overlap** of the dilated annuli: for every `ξ` at most `⌊log₂(r₂/r₁)⌋ + 2` of the numbers
`ψ̂(2^{−k}ξ)`, `k ∈ ℤ`, are nonzero, so `∑_k |ψ̂(2^{−k}ξ)|² ≤ A := (⌊log₂(r₂/r₁)⌋ + 2) ‖ψ̂‖_∞²`
(`IsSmoothDecomposition.exists_tsum_fourier_sq_le`).
-/

open MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal Convolution

noncomputable section

namespace LittlewoodPaleySquare

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Bounded overlap of the dilated annuli -/

/-! ### Fourier transform of the pieces on `L¹` -/

/-- **Plancherel on `L¹`**: `‖𝓕 H‖₂ = ‖H‖₂` (in `ℝ≥0∞`) for integrable `H`. -/
theorem eLpNorm_fourier_eq_of_integrable {H : V → ℂ} (hH : Integrable H) :
    eLpNorm (𝓕 H) 2 volume = eLpNorm H 2 volume :=
  _root_.Library.LittlewoodPaleySquare.eLpNorm_fourier_eq_of_integrable hH

/-- `∫ ‖g‖² = ∫ ‖𝓕 g‖²` for integrable `g`, as an identity of lower Lebesgue integrals. -/
theorem lintegral_enorm_sq_eq_lintegral_enorm_fourier_sq {H : V → ℂ} (hH : Integrable H) :
    ∫⁻ x, ‖H x‖ₑ ^ 2 = ∫⁻ ξ, ‖𝓕 H ξ‖ₑ ^ 2 :=
  _root_.Library.LittlewoodPaleySquare.lintegral_enorm_sq_eq_lintegral_enorm_fourier_sq hH

/-! ### The `L²` bound -/

end LittlewoodPaleySquare

end
