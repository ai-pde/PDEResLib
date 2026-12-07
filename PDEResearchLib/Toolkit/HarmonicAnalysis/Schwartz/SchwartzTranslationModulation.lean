import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import PDEResearchLib.Toolkit.HarmonicAnalysis.Schwartz.FourierTransformSchwartz
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.FourierSobolevApparatus
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.SchwartzParametricFamilies
import PDEResearchLib.Toolkit.HarmonicAnalysis.RieszPotentialInversion.Library.RieszPotentialInversion

/-!
# Translation and modulation of Schwartz functions

For `a, b ∈ V` (a finite-dimensional real inner product space) and `φ ∈ 𝓢(V, E)` we define

* the **translate** `τ_a φ = φ(· − a)` (`FourierSchwartz.translate`), a continuous linear map on
  `𝓢(V, E)` (`translateCLM`), and
* the **modulation** `e^{2πi⟪x,b⟫} φ(x)` (`FourierSchwartz.modulate`), defined as
  `𝓕⁻ (τ_b (𝓕 φ))`, so that the Fourier modulation formula holds by construction and no
  temperate-growth argument for the character is needed.

## Main results (Mathlib's convention `𝓕φ(ξ) = ∫ e^{−2πi⟪x,ξ⟫} φ(x) dx`)

* `fourier_translate_apply`: `𝓕(τ_a φ)(ξ) = e^{−2πi⟪a,ξ⟫} 𝓕φ(ξ)` and
  `norm_fourier_translate_apply`: `|𝓕(τ_a φ)(ξ)| = |𝓕φ(ξ)|`;
* `fourier_modulate_apply`: `𝓕(e^{2πi⟪·,b⟫} φ)(ξ) = 𝓕φ(ξ − b)`;
* `modulate_apply`: `(modulate b φ)(x) = e^{2πi⟪x,b⟫} φ(x)`, `norm_modulate_apply`:
  `|(modulate b φ)(x)| = |φ(x)|`;
* `fourier_translate_mul_conj`: the "cross term" identity
  `𝓕(τ_a φ)(ξ) · conj(𝓕(τ_b φ)(ξ)) = e^{−2πi⟪a − b, ξ⟫} |𝓕φ(ξ)|²` used for `Hˢ` inner products of
  translates.
-/

open MeasureTheory SchwartzMap Real
open scoped FourierTransform RealInnerProductSpace ComplexConjugate

noncomputable section

namespace FourierSchwartz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Translation -/

section Translation

/-- The translate `τ_a φ = φ(· − a)` of a Schwartz function. -/
abbrev translate (a : V) (φ : 𝓢(V, E)) : 𝓢(V, E) :=
  toolkit_unfold% (_root_.Library.FourierSchwartz.translate a φ)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `translate a φ x` equals `φ (x - a)`. -/
@[simp] theorem translate_apply (a : V) (φ : 𝓢(V, E)) (x : V) : translate a φ x = φ (x - a) :=
  _root_.Library.FourierSchwartz.translate_apply a φ x

/-- **Fourier translation formula**: `𝓕(τ_a φ)(ξ) = e^{−2πi⟪a,ξ⟫} 𝓕φ(ξ)`. -/
theorem fourier_translate_apply (a : V) (φ : 𝓢(V, E)) (ξ : V) :
    𝓕 (translate a φ) ξ = 𝐞 (-⟪a, ξ⟫) • 𝓕 φ ξ :=
  _root_.Library.FourierSchwartz.fourier_translate_apply a φ ξ

end Translation

/-! ### Modulation -/

section Modulation

variable [CompleteSpace E]

/-- The modulation `e^{2πi⟪x,b⟫} φ(x)`, defined as `𝓕⁻ (τ_b (𝓕 φ))`. -/
def modulate (b : V) (φ : 𝓢(V, E)) : 𝓢(V, E) :=
  toolkit_unfold% (_root_.Library.FourierSchwartz.modulate b φ)

/-- **Fourier modulation formula**: `𝓕(e^{2πi⟪·,b⟫} φ)(ξ) = 𝓕φ(ξ − b)`. -/
theorem fourier_modulate_apply (b : V) (φ : 𝓢(V, E)) (ξ : V) :
    𝓕 (modulate b φ) ξ = 𝓕 φ (ξ - b) :=
  _root_.Library.FourierSchwartz.fourier_modulate_apply b φ ξ

/-- `(modulate b φ)(x) = e^{2πi⟪x,b⟫} φ(x)`. -/
theorem modulate_apply (b : V) (φ : 𝓢(V, E)) (x : V) : modulate b φ x = 𝐞 ⟪x, b⟫ • φ x :=
  _root_.Library.FourierSchwartz.modulate_apply b φ x

end Modulation

end FourierSchwartz

end

-- Keep the generated equation and congruence lemmas available to importers.
toolkit_realize
  FourierSchwartz.modulate.eq_1
