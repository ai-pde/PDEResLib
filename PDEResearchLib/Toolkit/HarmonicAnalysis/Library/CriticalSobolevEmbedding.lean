import Mathlib
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.RieszPotentials
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.SchwartzParametricFamilies
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.HomogeneousSobolev
import PDEResearchLib.Toolkit.HarmonicAnalysis.HardyLittlewoodSobolevND.Library.HardyLittlewoodSobolevND

/-! ## L585: Apparatus for the critical embedding `Ḣ^σ ↪ L^q`: the Riesz-kernel constant `π^{α−d/2}Γ((d−α)/2)/Γ(α/2)` and its Fourier formula, the `hsHomNorm` norm on functions, the autocorrelation `𝓕(|𝓕φ|²)` and the Riesz quadratic form bound via HLS, `L^q` duality against Schwartz functions -/

/-!
# The critical homogeneous Sobolev embedding `Ḣ^σ ↪ L^q` on Schwartz functions (port)

Ported from `PDE/Background/HarmonicAnalysis/CriticalSobolevEmbeddingND.lean` (with the
definitions `hsHomNorm`/`hsHomNormSq` of `HomogeneousSobolevBesovEmbedding.lean` and one lemma of
`LpHomogeneousSobolevDuality.lean`). The Riesz-kernel Fourier formula is taken from the Library's
`RieszPotentialFT.fourier_apply_eq_integral_norm_rpow` (same convention and constant).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace Library
namespace RieszPotentialFT

open MeasureTheory Real
open scoped SchwartzMap FourierTransform

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `𝓕φ` is continuous for Schwartz `φ`. -/
theorem continuous_fourier_schwartz (φ : 𝓢(V, ℂ)) : Continuous (𝓕 (φ : V → ℂ)) := by
  rw [← SchwartzMap.fourier_coe]
  exact (𝓕 φ : 𝓢(V, ℂ)).continuous

end RieszPotentialFT
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/HomogeneousSobolevBesovEmbedding.lean` -/
namespace Library
open MeasureTheory SchwartzMap Real Set Metric FourierSchwartz
open scoped FourierTransform Convolution ENNReal
namespace HomogeneousSobolevBesov
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end HomogeneousSobolevBesov
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/LpHomogeneousSobolevDuality.lean` -/
namespace Library
open MeasureTheory SchwartzMap Filter
open scoped FourierTransform ENNReal ComplexConjugate InnerProductSpace
namespace LpHomogeneousSobolevDuality
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end LpHomogeneousSobolevDuality
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/CriticalSobolevEmbeddingND.lean` -/
namespace Library
open MeasureTheory Set Metric Filter SchwartzMap
open scoped ENNReal FourierTransform RealInnerProductSpace ComplexConjugate
namespace CriticalSobolevEmbeddingND
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end CriticalSobolevEmbeddingND
end Library

end

/-! ## L586: Homogeneous Sobolev embeddings: `Ḣ^σ ↪ L^q` (`1/q = 1/2 − σ/d`) on Schwartz functions, the bounded pairing and `Lᵖ ↪ Ḣ^{−σ}` by duality, Hölder for complex pairings -/

/-!
The critical embedding of the homogeneous Sobolev space and its dual form, with the `Ḣˢ` norm of
a Schwartz `v` written `eLpNorm (𝓕 ⇑v) 2 (HomogeneousSobolev.homMeasure V s)` (Mathlib's
convention `𝓕 f(ξ) = ∫ e^{−2πi⟪x,ξ⟫} f(x) dx`):

* Hölder's inequality for complex pairings in `ℝ≥0∞` form, on any measure space;
* `Ḣ^σ ↪ L^q`, `1/q = 1/2 − σ/d`, on Schwartz functions;
* the bounded pairing `φ ↦ ∫ 𝓕φ · f` and `Lᵖ ↪ Ḣ^{−σ}` for the conjugate exponent.

References: `PDE/Background/HarmonicAnalysis/CriticalSobolevEmbeddingND.lean`,
`PDE/FunctionSpaces/SobolevSpace/LpHomogeneousSobolevDuality.lean`,
`PDE/FunctionSpaces/SobolevSpace/BesselPotentialLp.lean`.
-/

namespace Library

open MeasureTheory Set
open scoped ENNReal

noncomputable section

section Holder

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

end Holder
end

end Library

namespace Library

open MeasureTheory SchwartzMap Metric Set
open scoped ENNReal FourierTransform

noncomputable section

namespace HomogeneousSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end HomogeneousSobolev
end

end Library
