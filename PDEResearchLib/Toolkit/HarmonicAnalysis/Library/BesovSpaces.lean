import Mathlib
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.SchwartzParametricFamilies
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.HomogeneousSobolev
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.FourierSobolevApparatus
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.CalderonZygmundHomogeneous

/-! ## L234: Homogeneous Besov norms of negative index `Ḃ^{−σ}_{∞,∞}` via a dilated kernel -/

/-!
# Homogeneous Besov norms of negative index

For a kernel `θ : V → ℂ` on a finite-dimensional real inner product space `V` of dimension `d`
and `σ ∈ ℝ`, `‖f‖_{Ḃ^{−σ}_{∞,∞}} = sup_{A > 0} A^{d − σ} ‖θ(A·) ∗ f‖_{L^∞(V)}`
(`FourierSchwartz.besovNorm`, valued in `ℝ≥0∞`). The dilated kernel is the plain function
`fun x => θ (A • x)`, the convolution Mathlib's `⋆[ContinuousLinearMap.mul ℂ ℂ, volume]`; the
normalisation hypotheses on `θ̂` are left to the caller.

Reference: `PDE/Background/HarmonicAnalysis/BesovNegativeIndexNorm.lean`,
`BesovModulationDecay.lean`.
-/

namespace Library

section
open MeasureTheory Filter Topology
open scoped ENNReal Convolution

namespace FourierSchwartz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierSchwartz

end

end Library

/-!
The closed form of `∫_{B(0,ρ)} |ξ|^{−2s} dξ` as a lower Lebesgue integral
with the constant `d |B(0,1)|` (the area of the unit sphere), on any nontrivial finite-dimensional
real inner product space.
-/

namespace Library

open MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end

end Library

/-!
The Schwartz dilation `θ ↦ θ(A ·)` (the kernel of `besovNormDist`) and the transfer of bounds
`|θ̂| ≤ M ⇒ |𝓕θ| ≤ (2π)^{d/2} M` from the unitary convention.
-/

namespace Library

open MeasureTheory SchwartzMap
open scoped ENNReal FourierTransform RealInnerProductSpace

noncomputable section

namespace FourierSchwartz

section Dilation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- [tbnode: ref:447f668e1f54db9f2f51ab37] **The dilation of a Schwartz function**: for `A ≠ 0`
and `θ ∈ 𝓢(V, ℂ)`, the Schwartz function `x ↦ θ(A x)`.
Encoding: Mathlib's `SchwartzMap.compCLMOfContinuousLinearEquiv` along `x ↦ A • x`, so that
classes of estimates quantified over `𝓢(V, ℂ)` (the tempered convolution
`Library.TemperedConvolution.conv`) apply to dilates; the values are `dilate_apply`, and every
scaling law is stated on the plain function `fun x => θ (A • x)`
(`Library.FourierSchwartz.fourier_comp_smul_apply`).
Reference: `FourierSchwartz.dilate`
(`PDE/Background/HarmonicAnalysis/BesovNegativeIndexNorm.lean`, lines 38–39). -/
def dilate (A : ℝ) (hA : A ≠ 0) (θ : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ (LinearEquiv.smulOfNeZero ℝ V A hA).toContinuousLinearEquiv θ

end Dilation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierSchwartz
end

end Library


/-!
# Besov norms of tempered distributions; `Ḣˢ ↪ Ḃ^{s−d/2}_{∞,∞}`

For a Schwartz kernel `θ` and a tempered distribution `f ∈ 𝓢'(V, ℂ)` on a `d`-dimensional real
inner product space `V`, `‖f‖_{Ḃ^{−σ}_{∞,∞}} = sup_{A > 0} A^{d−σ} ‖θ(A·) ∗ f‖_{L^∞}`
(`TemperedConvolution.besovNormDist`), where `(θ(A·) ∗ f)(x) = ⟨f, θ(A(x − ·))⟩` is the Library's
tempered convolution `TemperedConvolution.conv` with the Schwartz dilate
`FourierSchwartz.dilate A _ θ`. The Library's `FourierSchwartz.besovNorm` (L234) is the same
supremum for a *function* `f` (Mathlib convolution); it cannot take an element of `Ḣˢ`, which is
only a tempered distribution.

Main result: if `|𝓕θ| ≤ M` and `𝓕θ = 0` outside `B(0, R)`, `R ≥ 1`, then for `0 ≤ s < d/2` and
every `f ∈ 𝓢'` whose Fourier transform is a function `g`,
`‖f‖_{Ḃ^{s−d/2}_{∞,∞}} ≤ (M K_R/√(d/2 − s)) ‖g‖_{L²(|ξ|^{2s} dξ)}`,
`K_R = √(d |B(0,1)|) R^{d/2}/√2` (written inline).

Reference: `PDE/Background/HarmonicAnalysis/HomogeneousSobolevBesovEmbedding.lean`,
`HomogeneousSobolevBesovEmbeddingTempered.lean`, `TemperedConvolutionSchwartz.lean`.
-/

namespace Library

open MeasureTheory SchwartzMap Metric Set
open scoped ENNReal FourierTransform

noncomputable section

namespace TemperedConvolution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end TemperedConvolution

namespace HomogeneousSobolevBesov

open TemperedConvolution HomogeneousSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end HomogeneousSobolevBesov
end

end Library
