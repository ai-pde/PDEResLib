import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierTransform
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.SingularIntegrals
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.Ref.FourierRef
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.LittlewoodPaleyProjections

namespace GraduateBatchB273
open _root_.Library

/-! ## L115: The Fourier transform on ℝⁿ: L¹/L² bounds, Plancherel for convolutions, Schwartz derivatives, decay and derivative bounds -/

/-!
Batch B273, L115 additions. Fourier inversion and `Lˢ` bounds on Schwartz functions, the Fourier
transform of a multi-index derivative and its complexification bridge were promoted to
`Library/HarmonicAnalysis/FourierTransform.lean` (L115); the dilated kernel
`FourierSchwartz.scaledKernel` with its scaling laws and convolution identities to
`Library/HarmonicAnalysis/LittlewoodPaleyProjections.lean` (L500);
`ConvolutionL2.conv_eq_convolution` to `Library/HarmonicAnalysis/SingularIntegrals.lean` (L117).
Left here: the tag carriers `fourierInv_fourier_schwartz`,
`exists_schwartzMap_eq_of_hasCompactSupport` and the radial spherical-mean identity
`RadialFourier.integral_sphere_fourierInv_radial` (proved from the reference port).
-/

namespace Library
open _root_.Library

section
open Real MeasureTheory SchwartzMap
open scoped FourierTransform ENNReal Convolution RealInnerProductSpace ContDiff

noncomputable section

namespace FourierSchwartz
open _root_.Library.FourierSchwartz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierSchwartz

namespace RadialFourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end RadialFourier

end

end

end Library

end GraduateBatchB273
