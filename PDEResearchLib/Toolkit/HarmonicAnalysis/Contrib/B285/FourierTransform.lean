
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierTransform
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.LittlewoodPaleyProjections
import PDEResearchLib.Toolkit.Calculus.Library.OneVariableCalculus

namespace GraduateBatchB285
open _root_.Library

/-! ## L115: The Fourier transform on ℝⁿ: L¹/L² bounds, Plancherel for convolutions, Schwartz derivatives, decay and derivative bounds -/

/-!
### Function-level derivative rules and Plancherel for Schwartz functions; the transform on the line

Function-level spellings (`𝓕 (fun x => fderiv ℝ f x m)`, Mathlib's function Laplacian `Δ ⇑f`) of
the Library's Schwartz-level derivative rules `Library.FourierSchwartz.fourier_lineDerivOp_apply`
and `Library.FourierSchwartz.fourier_laplacian_apply` (`Library/Domains/SmoothDomains.lean`), the
gradient form of Plancherel, and one-dimensional facts in the unnormalized and unitary
conventions (`Library.FourierL2.unnormalizedFT`, `Library.FourierSchwartz.unitaryFT`).
-/

namespace Library
open _root_.Library

open MeasureTheory SchwartzMap Set
open scoped FourierTransform RealInnerProductSpace Laplacian ContDiff ENNReal Convolution

noncomputable section

namespace FourierSchwartz
open _root_.Library.FourierSchwartz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierSchwartz

namespace FourierL2
open _root_.Library.FourierL2

end FourierL2

namespace TemperedFourier
open _root_.Library.TemperedFourier

open Real

end TemperedFourier

end

end Library

end GraduateBatchB285
