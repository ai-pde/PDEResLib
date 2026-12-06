import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.RadialPowerSobolev.Library.RadialPowerSobolev
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.FundamentalSolution.Library.FundamentalSolution
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.FourierSobolevApparatus
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierTransform
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.SchwartzParametricFamilies

/-! ## L470: Kernel potentials `∫_Ω f(y) K(x − y) dy` over bounded sets and the Riesz kernel `‖z‖^{−a}`: `Lᵖ` bounds, Fubini, the weak gradient of the kernel -/

/-!
For a kernel `K : G → ℝ` on a finite-dimensional real normed space `G` with additive Haar measure
`volume`, a set `Ω` and a density `f`, the potential
`kernelSetPotential K Ω f x = ∫_Ω f(y) K(x − y) dy`: its `Lᵖ(Ω)` bound for bounded `Ω`, Fubini
against `C_c` functions, the weak gradient of the Riesz kernel `‖x − y‖^{−a}` on inner product
spaces, and the `W^{1,p}(Ω)` membership of radial-power potentials `∫_Ω f(y) |x − y|^α dy` on
`Fin d → ℝ` (the Newtonian potential is `α = 2 − d`). Section L471 gives the weak Poisson equation
of the Newtonian potential.
-/

namespace Library

section
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RieszPotential

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [(volume : Measure G).IsAddHaarMeasure]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end RieszPotential

end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RadialPowerSobolev

open Sobolev RieszPotential

variable {d : ℕ+}

end RadialPowerSobolev

end

/-! ## L471: The Newtonian potential of densities over bounded sets: the weak Poisson equation `∫_Ω ∇u · ∇ψ = (n − 2)|S^{n−1}| ∫_Ω f ψ` -/

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Laplace

open Sobolev RieszPotential

variable {d : ℕ+}

end Laplace

end

end Library

namespace Library

/-! ## L533: The Fourier transform of the Riesz kernel `|x|^{−α}`, `0 < α < d`: Gamma subordination, the Gaussian transform in the `e^{−ix·ξ}` convention, temperedness of `|x|^{−α}` and `|ξ|^{α−d}`, the constant `2^{d−α} π^{d/2} Γ((d−α)/2)/Γ(α/2)` -/

/-!
Vocabulary: the Library's unnormalized Fourier transform
`FourierL2.unnormalizedFT f ξ = ∫ e^{−i⟪x,ξ⟫} f(x) dx` (L115). The tempered distribution
`|x|^{−α}` is the pairing `φ ↦ ∫ |x|^{−α} φ(x) dx` (written inline, with the integrand coerced to
`ℂ`), and its distributional Fourier transform is `φ ↦ ∫ |x|^{−α} φ̂(x) dx`. The Riesz constant
`2^{d−α} π^{d/2} Γ((d−α)/2)/Γ(α/2)` is written inline (no definition), so a caller reads the
value off the statement.

Reference: `RieszPotentialFT` (`PDE/Background/HarmonicAnalysis/RieszPotentialFourierTransform.lean`);
the `RieszPotentialFT` namespace of the Library (`FourierSobolevApparatus.lean`, L488) already holds
`integrableOn_norm_rpow_neg_ball` and `integrable_norm_rpow_neg_mul_schwartz`.
-/

open Real MeasureTheory Set SchwartzMap Metric
open scoped FourierTransform ENNReal

noncomputable section

namespace RieszPotentialFT

/-! ### Gamma-function integrals on `(0, ∞)` -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Temperedness of `|x|^{−a}` -/

/-! ### The Gaussian in the `e^{−ix·ξ}` convention -/

/-! ### The Fourier transform of `|x|^{−α}` -/

end RieszPotentialFT

end

end Library

namespace Library

open Real MeasureTheory Set SchwartzMap Metric
open scoped FourierTransform ENNReal SchwartzMap RealInnerProductSpace

noncomputable section

namespace RieszPotentialFT

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end RieszPotentialFT

/-! ## L578: Convolutions with tempered distributions of Fourier transform `c/|ξ|`: differentiability, the derivative formula, the `L²` gradient bound -/

namespace InverseNormSymbol

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end InverseNormSymbol

end

end Library
