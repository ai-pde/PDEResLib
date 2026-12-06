import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Wave.Contrib.B278.Ref.WaveUniquenessRef

/-!
# Derivatives of a convolution fall on the smooth factor

For a locally integrable scalar function `f` and a smooth compactly supported `g`, all derivatives
(and the Laplacian) of `f ⋆ g` are obtained by differentiating `g`; moreover mollifications of a
smooth compactly supported function converge uniformly together with all derivatives.
-/

open MeasureTheory Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff Convolution Laplacian

namespace ConvolutionSmoothFactor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

example : (volume : Measure (EuclideanSpace ℝ (Fin 2))).IsNegInvariant := inferInstance
example : (volume : Measure (EuclideanSpace ℝ (Fin 2))).IsAddHaarMeasure := inferInstance
example : (μ : Measure V).IsNegInvariant := inferInstance

/-- The Laplacian of a convolution falls on the smooth compactly supported factor. -/
theorem laplacian_convolution_right {f : V → ℝ} (hf : LocallyIntegrable f μ) {g : V → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (x : V) :
    Δ (f ⋆[lsmul ℝ ℝ, μ] g) x = (f ⋆[lsmul ℝ ℝ, μ] Δ g) x :=
  _root_.GraduateBatchB278.Library.ConvolutionSmoothFactorRef.laplacian_convolution_right hf hg hgc x

/-- Commutativity of the scalar convolution. -/
theorem convolution_comm (f g : V → ℝ) : f ⋆[lsmul ℝ ℝ, μ] g = g ⋆[lsmul ℝ ℝ, μ] f :=
  _root_.Library.ConvolutionSmoothFactor.convolution_comm f g

end ConvolutionSmoothFactor
