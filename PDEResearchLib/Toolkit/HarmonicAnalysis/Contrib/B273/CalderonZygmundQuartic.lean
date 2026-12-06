import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierMultipliers
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.FourierMultipliers
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.Ref.FourierRef
import Mathlib.Analysis.MeanInequalities

namespace GraduateBatchB273
open _root_.Library

/-! ## L499: The quartic symbols `wᴵ/Σᵢ wᵢ⁴` of the operator `Σᵢ ∂ᵢ⁴` and their annular truncations -/

/-!
For a multi-index `I : Fin n → ℕ` the **quartic symbol** `m_I(w) = wᴵ / Σᵢ wᵢ⁴`
(`QuarticSymbol.symbol I`) is the Fourier multiplier of `∂ᴵ L⁻¹`, `L = Σᵢ ∂ᵢ⁴`
(`(2πi)⁴` cancels between `∂ᴵ` and `L` when `|I| = 4`). It is smooth off `0`, homogeneous of
degree `0` and bounded by `1` when `|I| = 4`, hence an order-zero symbol; its spherical mean
vanishes iff some `Iᵢ` is odd. The truncations `Ψ_ε (m_I − c)` (`QuarticSymbol.truncSymbol`,
`c = 0` or the spherical average `c_I`) are smooth and compactly supported; as truncations of the
`0`-homogeneous `m_I − c` their kernels satisfy Calderón–Zygmund bounds uniformly in `ε`
(`Library.SymbolZeroKernel.exists_kernelBounds_cutoff_mul_of_homogeneous`).

The Laplacian analogue `ξᵢξⱼ/|ξ|²` is `Library.CZLaplacianSchwartz.symbol` (L111); the quartic
symbol needs its own definition (degree-`4` numerator and the non-Euclidean denominator `Σwᵢ⁴`).

References: `PDE/Background/HarmonicAnalysis/AnnularCutoffMultiplier.lean`,
`QuarticKernelSphericalMeans.lean`, `SymbolClassZero.lean` (MIT 18.156 S16 Pset 5 Problem 2).
-/

namespace Library
open _root_.Library

section
open MeasureTheory Set Metric
open scoped ContDiff FourierTransform

noncomputable section

namespace QuarticSymbol

variable {n : ℕ}

/-- The **quartic symbol** `m_I(w) = (∏ᵢ wᵢ^{Iᵢ}) / Σᵢ wᵢ⁴` on `ℝⁿ` (equal to `0` at `w = 0`).
Encoding: a real-valued plain function on `EuclideanSpace ℝ (Fin n)` (coordinates are needed),
the multi-index as `I : Fin n → ℕ` (the Library's convention for `HolderSpace.multiDeriv` and
`FourierSchwartz.monomialDeriv`), `|I| = 4` a separate hypothesis where used.
Reference: `QuarticSymbol.symbol`
(`PDE/Background/HarmonicAnalysis/AnnularCutoffMultiplier.lean`). -/
def symbol (I : Fin n → ℕ) (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∏ i, w i ^ I i) / ∑ i, w i ^ 4

end QuarticSymbol

end

end

end Library

end GraduateBatchB273
