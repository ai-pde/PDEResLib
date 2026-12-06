import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierMultipliers
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.FourierTransform
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.Ref.FourierRef
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.CalderonZygmundHomogeneous

namespace GraduateBatchB273
open _root_.Library

/-! ## L116: Order-zero symbols, annular cutoffs and kernel bounds of Fourier multipliers; homogeneous kernels on annuli -/

/-!
Batch B273, L116 additions. The truncated-homogeneous symbol and kernel bounds
(`SymbolClassZero.exists_isSymbolZero_cutoff_mul_of_homogeneous`,
`SymbolZeroKernel.exists_kernelBounds_cutoff_mul_of_homogeneous`) and the Schwartz `L²` multiplier
bound `FourierMultiplierL2ND.eLpNorm_fourierInv_mul_fourier_le` were promoted to
`Library/HarmonicAnalysis/FourierMultipliers.lean` (L116); the pointwise cutoff removal
`AnnularCutoff.tendsto_fourierInv_cutoff_mul` to
`Library/HarmonicAnalysis/CalderonZygmundHomogeneous.lean` (L503).
Left here: tag carriers of untagged Library theorems and the spherical means of truncated
`0`-homogeneous kernels (GT0622 steps, proved from the reference port).
-/

namespace Library
open _root_.Library

section
open MeasureTheory Set Filter Topology Metric SchwartzMap
open scoped ContDiff FourierTransform ENNReal RealInnerProductSpace

noncomputable section

namespace AnnularCutoff
open _root_.Library.AnnularCutoff

variable {V : Type*} [NormedAddCommGroup V] {η : ℝ → ℝ}

variable [InnerProductSpace ℝ V]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

end AnnularCutoff

namespace AnnularCutoff
open _root_.Library.AnnularCutoff

variable {n : ℕ} {η : ℝ → ℝ}

end AnnularCutoff

namespace SymbolClassZero
open _root_.Library.SymbolClassZero

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

end SymbolClassZero

namespace SymbolZeroKernel
open _root_.Library.SymbolZeroKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end SymbolZeroKernel

namespace FourierCutoffApproxIdentity
open _root_.Library.FourierCutoffApproxIdentity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierCutoffApproxIdentity

namespace FourierMultiplierL2ND
open _root_.Library.FourierMultiplierL2ND

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierMultiplierL2ND

end

end

end Library

end GraduateBatchB273
