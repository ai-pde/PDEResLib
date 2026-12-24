import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Group.Measure
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.FourierL2Integrable
import PDEResLib.Toolkit.DeclarationCompatibility
import PDEResLib.Toolkit.HarmonicAnalysis.Contrib.B46.Ref.Background.HarmonicAnalysis.ConvolutionL2Fourier
import PDEResLib.Toolkit.HarmonicAnalysis.Library.FourierTransform
import PDEResLib.Toolkit.HarmonicAnalysis.Library.SingularIntegrals

/-!
# Convolution of `L²` functions and the Fourier transform (Plancherel in the extended sense)

For `f, g ∈ L²(V)` on a finite-dimensional real inner product space `V`, the pointwise convolution
`ConvolutionL2.conv f g x = ∫ f(x − y) g(y) dy` is defined for every `x` (Cauchy–Schwarz,
`enorm_conv_le`: `|f ⋆ g (x)| ≤ ‖f‖₂ ‖g‖₂`). Writing `𝓕₂` for the `L²` (Plancherel) Fourier
transform `MeasureTheory.Lp.fourierTransformₗᵢ` (Mathlib's normalisation
`𝓕f(ξ) = ∫ e^{−2πi⟨x,ξ⟩} f(x) dx`), we prove

* `conv_eq_fourierInv_mul`: **the `L²` convolution formula** `f ⋆ g = 𝓕⁻(𝓕₂f · 𝓕₂g)` pointwise,
  where `𝓕₂f · 𝓕₂g ∈ L¹` and `𝓕⁻` is the inverse Fourier integral. It is first obtained for
  Schwartz functions (`conv_schwartz_eq`, from Mathlib's `Real.fourier_mul_convolution_eq` and
  Fourier inversion) and then extended by density of `𝓢` in `L²`, using the bilinear estimates
  `|(f ⋆ g)(x)| ≤ ‖f‖₂ ‖g‖₂` and `|𝓕⁻H(x)| ≤ ‖H‖₁ ≤ ‖F‖₂ ‖G‖₂` for `H = F G`.
* `eLpNorm_fourierInv_eq_of_integrable`: **Plancherel in the extended sense** for `H ∈ L¹`:
  `‖𝓕⁻ H‖_{L²} = ‖H‖_{L²}` in `ℝ≥0∞` (both sides may be `∞`; in particular `𝓕⁻H ∈ L²` iff
  `H ∈ L²`). The nontrivial direction (`𝓕⁻H ∈ L²` forces `H ∈ L²`) identifies `𝓕₂(𝓕⁻H)` with `H`
  through tempered distributions (`fourier_toLp_fourierInv_ae_eq`).
* `eLpNorm_conv_eq`: consequently `‖f ⋆ g‖_{L²} = ‖𝓕₂f · 𝓕₂g‖_{L²}` in the extended sense, so
  `f ⋆ g ∈ L²` iff `𝓕₂f · 𝓕₂g ∈ L²`.
* `eLpNorm_conv_sq_le`: **`‖f ⋆ g‖₂² ≤ ‖f ⋆ f‖₂ ‖g ⋆ g‖₂`** for all `f, g ∈ L²(V)`, in `ℝ≥0∞`
  (the extended sense: trivially true when a right-hand norm is infinite, and `‖g ⋆ g‖₂ = 0`
  forces `g = 0`), by Cauchy–Schwarz on the Fourier side: `∫ |F|²|G|² ≤ (∫ |F|⁴)^{1/2} (∫ |G|⁴)^{1/2}`.

`conv_eq_convolution` identifies `conv f g` with Mathlib's `g ⋆[ContinuousLinearMap.mul ℂ ℂ] f`.
-/

open MeasureTheory FourierTransform SchwartzMap Filter
open scoped ENNReal RealInnerProductSpace Convolution

noncomputable section

namespace ConvolutionL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The pointwise convolution `(f ⋆ g)(x) = ∫ f(x − y) g(y) dy`. -/
def conv (f g : V → ℂ) (x : V) : ℂ :=
  toolkit_unfold% (_root_.Library.ConvolutionL2.conv f g x)

/-- The `L²` Fourier transform of `f ∈ L²(V)`, as a function. -/
abbrev ftL2 (f : Lp ℂ 2 (volume : Measure V)) : V → ℂ :=
  toolkit_unfold% (_root_.Library.ConvolutionL2.ftL2 f)

/-! ### Translation invariance and the Cauchy–Schwarz bound -/

/-- If `f` belongs to $L^{p}$, then the map `fun y => f (x - y)` belongs to $L^{p}$. -/
theorem memLp_sub_left {p : ℝ≥0∞} {f : V → ℂ} (hf : MemLp f p) (x : V) :
    MemLp (fun y => f (x - y)) p :=
  hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)

/-- The map `fun y => f (x - y)` agrees with the map `fun y => f' (x - y)` almost everywhere with
respect to `volume`. -/
theorem ae_eq_sub_left {f f' : V → ℂ} (h : f =ᵐ[volume] f') (x : V) :
    (fun y => f (x - y)) =ᵐ[volume] fun y => f' (x - y) :=
  (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp h

/-- The convolution integrand `y ↦ f(x − y) g(y)` is integrable for `f, g ∈ L²`. -/
theorem integrable_conv_integrand {f g : V → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) (x : V) :
    Integrable (fun y => f (x - y) * g y) :=
  _root_.GraduateBatchB46.Library.ConvolutionL2.integrable_conv_integrand hf hg x

/-- The $L^2$ seminorm of `f` for `volume` equals `(∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)`. -/
theorem eLpNorm_two_eq {f : V → ℂ} :
    PDEResLib.eLpNormWithoutMeasurability f 2 volume = (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
  _root_.Library.ConvolutionL2.eLpNorm_two_eq

/-- **Cauchy–Schwarz**: `|(f ⋆ g)(x)| ≤ ‖f‖₂ ‖g‖₂` (in `ℝ≥0∞`, for any measurable `f, g`). -/
theorem enorm_conv_le {f g : V → ℂ} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) (x : V) :
    ‖conv f g x‖ₑ ≤ eLpNorm f 2 volume * eLpNorm g 2 volume := by
  have hfx : AEStronglyMeasurable (fun y => f (x - y)) volume :=
    hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  calc ‖conv f g x‖ₑ ≤ ∫⁻ y, ‖f (x - y) * g y‖ₑ := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ y, ‖f (x - y)‖ₑ * ‖g y‖ₑ := by simp_rw [enorm_mul]
    _ ≤ (∫⁻ y, ‖f (x - y)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure V)
          Real.HolderConjugate.two_two hfx.aemeasurable.enorm hg.aemeasurable.enorm
        simpa using h
    _ = eLpNorm f 2 volume * eLpNorm g 2 volume := by
        rw [← _root_.Library.ConvolutionL2.eLpNorm_two_eq_of_aestronglyMeasurable hfx,
          ← _root_.Library.ConvolutionL2.eLpNorm_two_eq_of_aestronglyMeasurable hg]
        congr 1
        exact eLpNorm_comp_measurePreserving hf (Measure.measurePreserving_sub_left volume x)

/-! ### Bilinearity and a.e.-invariance -/

/-- `conv f g` equals `conv f' g`. -/
theorem conv_congr_left {f f' g : V → ℂ} (h : f =ᵐ[volume] f') : conv f g = conv f' g :=
  _root_.GraduateBatchB46.Library.ConvolutionL2.conv_congr_left h

/-- `conv f g` equals `conv f g'`. -/
theorem conv_congr_right {f g g' : V → ℂ} (h : g =ᵐ[volume] g') : conv f g = conv f g' :=
  _root_.GraduateBatchB46.Library.ConvolutionL2.conv_congr_right h

/-! ### The convolution formula for Schwartz functions -/

/-! ### Norm bookkeeping between `Lp` elements and functions -/

/-- `ftL2 (φ.toLp 2 volume)` agrees with the Fourier transform of `(φ : V → ℂ)` almost everywhere
with respect to `volume`. -/
theorem coeFn_fourier_toLp (φ : 𝓢(V, ℂ)) : ftL2 (φ.toLp 2 volume) =ᵐ[volume] 𝓕 (φ : V → ℂ) :=
  _root_.GraduateBatchB46.Library.ConvolutionL2.coeFn_fourier_toLp φ

/-! ### The inverse Fourier integral: `L¹` bound and linearity -/

/-! ### The `L²` convolution formula by density -/

/-- **The `L²` convolution formula**: for `f, g ∈ L²(V)` and every `x`,
`(f ⋆ g)(x) = 𝓕⁻(𝓕₂f · 𝓕₂g)(x)`, where `𝓕₂` is the `L²` Fourier transform and `𝓕⁻` the inverse
Fourier integral of the `L¹` function `𝓕₂f · 𝓕₂g`. -/
theorem conv_eq_fourierInv_mul (f g : Lp ℂ 2 (volume : Measure V)) (x : V) :
    conv f g x = 𝓕⁻ (fun ξ => ftL2 f ξ * ftL2 g ξ) x :=
  _root_.GraduateBatchB46.Library.ConvolutionL2.conv_eq_fourierInv_mul f g x

/-! ### Plancherel in the extended sense for `L¹` functions -/

/-- **Plancherel in the extended sense**: for `H ∈ L¹(V)`, `‖𝓕⁻ H‖_{L²} = ‖H‖_{L²}` in `ℝ≥0∞`
(both sides may be `∞`). -/
theorem eLpNorm_fourierInv_eq_of_integrable {H : V → ℂ} (hH : Integrable H) :
    eLpNorm (𝓕⁻ H) 2 volume = eLpNorm H 2 volume :=
  _root_.Library.ConvolutionL2.eLpNorm_fourierInv_eq_of_integrable hH

/-! ### The inequality `‖f ⋆ g‖₂² ≤ ‖f ⋆ f‖₂ ‖g ⋆ g‖₂` -/

end ConvolutionL2

end

-- Keep the generated equation and congruence lemmas available to importers.
toolkit_realize
  ConvolutionL2.conv.congr_simp
