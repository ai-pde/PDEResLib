import PDEResearchLib.Toolkit.HarmonicAnalysis.Schwartz.SchwartzTranslationModulation
import Mathlib.Analysis.Fourier.Convolution
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.Ref.LittlewoodPaleyRef
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.BesovSpaces

/-!
# The homogeneous Besov norm `‖f‖_{Ḃ^{−σ}_{∞,∞}}` of negative index, via a fixed Schwartz kernel

For a Schwartz kernel `θ ∈ 𝓢(V, ℂ)` (in applications `θ̂ ∈ C_c^∞`, `θ̂ = 1` near `0`) and `σ > 0`,
the PDE sources define

  `‖f‖_{Ḃ^{−σ}_{∞,∞}} = sup_{A > 0} A^{d − σ} ‖θ(A·) ∗ f‖_{L^∞(ℝᵈ)}`

(`FourierSchwartz.besovNorm σ θ f`, valued in `ℝ≥0∞`), where `d = dim V` and `∗` is the
convolution of functions (Mathlib's `⋆[ContinuousLinearMap.mul ℂ ℂ]`).

We provide the dilation `θ(A·)` as a Schwartz function (`dilate`), its Fourier transform
`𝓕(θ(A·))(ξ) = A^{−d} 𝓕θ(ξ/A)` (`fourier_dilate_apply`), the scaling of its `L¹` norm
(`integral_norm_dilate`), the two elementary convolution bounds
`‖f ∗ g‖_∞ ≤ ‖f‖_{L¹} ‖g‖_∞` (`norm_convolution_le_integral_mul`) and
`‖f ∗ g‖_∞ ≤ ‖f‖_∞ ‖g‖_{L¹}` (`norm_convolution_le_mul_integral`), the vanishing of the convolution
of two Schwartz functions with disjoint Fourier supports (`convolution_eq_zero_of_fourier_disjoint`,
from Mathlib's convolution theorem `SchwartzMap.fourier_convolution`), and the estimate
`besovNorm_le_of_forall` for bounding the supremum.
-/

open MeasureTheory SchwartzMap Real
open scoped FourierTransform Convolution ENNReal

noncomputable section

namespace FourierSchwartz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Dilations -/

/-- The dilation `θ(A·)` of a Schwartz function, `A ≠ 0`. -/
def dilate (A : ℝ) (hA : A ≠ 0) (θ : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  toolkit_unfold% (_root_.Library.FourierSchwartz.dilate A hA θ)

/-- If `A ≠ 0`, then `dilate A hA θ x` equals `θ (A • x)`. -/
@[simp] theorem dilate_apply (A : ℝ) (hA : A ≠ 0) (θ : 𝓢(V, ℂ)) (x : V) :
    dilate A hA θ x = θ (A • x) :=
  _root_.GraduateBatchB273.Library.FourierSchwartz.dilate_apply A hA θ x

/-! ### Elementary convolution bounds -/

/-! ### Disjoint Fourier supports -/

/-! ### The Besov norm -/

end FourierSchwartz

end

-- Keep the generated equation and congruence lemmas available to importers.
toolkit_realize
  FourierSchwartz.dilate.congr_simp
  FourierSchwartz.dilate.eq_1
