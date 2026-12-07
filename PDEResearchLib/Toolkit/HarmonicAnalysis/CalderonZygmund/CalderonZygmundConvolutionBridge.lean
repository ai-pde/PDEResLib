import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.ConvolutionL2Fourier
import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.FourierL2Integrable
import PDEResearchLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.LittlewoodPaleySquareL2
import Mathlib.MeasureTheory.Group.LIntegral
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.SingularIntegrals

/-!
# Convolution with a bounded kernel and the convolution theorem (Calderón–Zygmund bridge)

Elementary facts about the pointwise convolution `ConvolutionL2.conv K h x = ∫ K(x − y) h(y) dy`
on a finite-dimensional real inner product space `V`, used to connect the Calderón–Zygmund kernel
estimates with the Fourier-side (`L²`) bounds of a multiplier.

* For a bounded measurable kernel `K` and integrable `h`, the convolution integrand is
  integrable (`integrable_conv_integrand`), `|K ⋆ h (x)| ≤ M ‖h‖₁` (`norm_conv_le`), and
  `K ⋆ ·` is additive on integrable functions (`conv_add`, `conv_sub`); convolving with an
  indicator restricts the integral (`conv_indicator_eq_setIntegral`).
* **The convolution theorem** for an integrable multiplier `m` and integrable `h`
  (`conv_fourierInv_eq`): `(𝓕⁻m) ⋆ h = 𝓕⁻(m · 𝓕h)` pointwise, so `(𝓕⁻m) ⋆ h` is continuous
  (`continuous_conv_fourierInv`). The proof writes `𝓕⁻m (x − y)` as the Fourier transform at `y` of
  the modulated function `w ↦ 𝐞⟪w, x⟫ m(w)` and uses the self-adjointness identity
  `∫ 𝓕φ · F = ∫ φ · 𝓕F` of `FourierL2.integral_fourier_mul_eq`.
* **Plancherel bound** (`lintegral_enorm_conv_fourierInv_sq_le`): if `|m| ≤ C₀` then
  `∫ |(𝓕⁻m) ⋆ h|² ≤ C₀² ∫ |h|²` in `ℝ≥0∞` (both sides may be infinite), from the convolution
  theorem and Plancherel for integrable functions
  (`LittlewoodPaleySquare.lintegral_enorm_sq_eq_lintegral_enorm_fourier_sq`).
-/

open MeasureTheory ConvolutionL2
open scoped FourierTransform ENNReal RealInnerProductSpace

noncomputable section
namespace CZKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Convolution with a bounded kernel -/

/-- The convolution integrand `y ↦ K(x − y) h(y)` is integrable for bounded measurable `K`, integrable `h`. -/
theorem integrable_conv_integrand {K h : V → ℂ} {M : ℝ} (hKm : AEStronglyMeasurable K volume)
    (hK : ∀ x, ‖K x‖ ≤ M) (hh : Integrable h) (x : V) :
    Integrable (fun y => K (x - y) * h y) :=
  hh.bdd_mul (hKm.comp_measurePreserving (Measure.measurePreserving_sub_left volume x))
    (Filter.Eventually.of_forall fun y => hK (x - y))

/-- If `∀ x, ‖K x‖ ≤ M` and `h` is integrable, then the norm of `conv K h x` is bounded above by
`M * ∫ y, ‖h y‖`. -/
theorem norm_conv_le {K h : V → ℂ} {M : ℝ} (hK : ∀ x, ‖K x‖ ≤ M) (hh : Integrable h) (x : V) :
    ‖conv K h x‖ ≤ M * ∫ y, ‖h y‖ :=
  _root_.Library.CZKernel.norm_conv_le hK hh x

/-- Assume `K` is almost everywhere strongly measurable with respect to `volume`, `∀ x, ‖K x‖ ≤
M`, `h₁` is integrable, and `h₂` is integrable. Then `conv K` preserves addition. -/
theorem conv_add {K h₁ h₂ : V → ℂ} {M : ℝ} (hKm : AEStronglyMeasurable K volume)
    (hK : ∀ x, ‖K x‖ ≤ M) (hh₁ : Integrable h₁) (hh₂ : Integrable h₂) :
    conv K (h₁ + h₂) = conv K h₁ + conv K h₂ :=
  _root_.Library.CZKernel.conv_add hKm hK hh₁ hh₂

/-! ### The convolution theorem for an integrable multiplier -/

/-- `m · 𝓕h` is integrable for `m` integrable and `h` integrable (`𝓕 h` is bounded). -/
theorem integrable_mul_fourier {m h : V → ℂ} (hm : Integrable m) (hh : Integrable h) :
    Integrable (fun w => m w * 𝓕 h w) :=
  _root_.Library.CZKernel.integrable_mul_fourier hm hh

/-- **The convolution theorem**: `(𝓕⁻m) ∗ h = 𝓕⁻(m · 𝓕h)` pointwise for integrable `m`, `h`. -/
theorem conv_fourierInv_eq {m h : V → ℂ} (hm : Integrable m) (hh : Integrable h) (x : V) :
    conv (𝓕⁻ m) h x = 𝓕⁻ (fun w => m w * 𝓕 h w) x :=
  _root_.Library.CZKernel.conv_fourierInv_eq hm hh x

/-- If `m` is integrable and `h` is integrable, then `conv (𝓕⁻ m) h` is continuous. -/
theorem continuous_conv_fourierInv {m h : V → ℂ} (hm : Integrable m) (hh : Integrable h) :
    Continuous (conv (𝓕⁻ m) h) :=
  _root_.Library.CZKernel.continuous_conv_fourierInv hm hh

/-! ### Plancherel bound -/

end CZKernel
end
