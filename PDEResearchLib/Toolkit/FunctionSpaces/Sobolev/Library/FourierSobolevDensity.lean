import Mathlib
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.FourierSobolevApparatus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.TemperedDistributions
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.HomogeneousSobolev
import PDEResearchLib.Toolkit.Calculus.Library.DirectionalDerivativeLists

/-! ## L489: Fourier-side `Hˢ(V)`: integrability of `(1 + |ξ|²)^{−s}` (`δ₀ ∈ H^{−s}` iff `s > d/2`), the embedding `Hˢ ⊂ Cⁿ` for `s > n + d/2`, translation invariance of the `Hˢ` norm and non-compactness of translates, density of `C_c^∞(ℝᵈ ∖ {0})` in `Hˢ` for `s ≤ d/2` and the jet description of its closure; `C_c^∞` density in every `Hˢ`; Mathlib's `MemSobolev`/`besselPotential` versus Fourier representatives, Plancherel for representatives, line and direction-list derivatives on the Fourier side, `Hᵏ ≲ L² + Ẇ^{k,2}` -/

namespace Library

section
open MeasureTheory SchwartzMap FourierTransform Filter Topology Real
open scoped ENNReal InnerProductSpace ContDiff

noncomputable section

namespace FourierSobolevL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### The weight `(1 + |ξ|²)^{−s}` -/

/-! ### `Cⁿ` regularity of elements of the Hilbert space `Hs V s` -/

/-! ### Translates in `Hs V s` -/

/-! ### Density of `C_c^∞(V ∖ {0})` in `Hs V s` -/

end FourierSobolevL2

end

end

end Library

namespace Library

open MeasureTheory Set Filter FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap ContDiff

namespace DiracSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end DiracSobolev

end Library

namespace Library

open MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal ContDiff

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

namespace TemperedPointSupport

end TemperedPointSupport

namespace FourierSobolevL2

end FourierSobolevL2

end

end Library

/-!
### Mathlib's Bessel-potential `Hˢ` versus Fourier representatives

Mathlib's Sobolev space of order `s` (`TemperedDistribution.MemSobolev s 2 u`) asks for an `L²`
function `f` with `⟨D⟩ˢ u = f`, `⟨D⟩ˢ = TemperedDistribution.besselPotential V ℂ s` the Fourier
multiplier `(1 + |ξ|²)^{s/2}` (Mathlib's convention `𝓕u(ξ) = ∫ e^{−2πi⟨x,ξ⟩} u(x) dx`); it has no
norm. The Library's Fourier-side vocabulary describes `Hˢ` through a locally integrable
representative `g` of `𝓕u` (`HomogeneousSobolev.IsFourierRep u g`) and the norm
`FourierSobolevL2.hsENormFn s g = (∫ (1 + |ξ|²)ˢ |g|²)^{1/2}`. The two bridges below identify the
classes and the norms, `‖f‖_{L²} = ‖g‖_{Hˢ}` (Plancherel):

* `exists_isFourierRep_of_besselPotential_eq` — from Mathlib's witness to a representative;
* `exists_besselPotential_eq_of_isFourierRep` — from a representative to Mathlib's witness.

Two facts on representatives: the representative `2πi⟨ξ, v⟩ G` of a line derivative `∂_v u`
(`isFourierRep_lineDerivOp`) with the order-lowering bound `‖∂_v u‖_{H^{σ−1}} ≤ 2π|v| ‖u‖_{H^σ}`
(`hsENormFn_sub_one_inner_mul_le`), and the integer-order bound
`‖g‖_{Hᵏ} ≲ ‖g‖_{L²} + ‖∇ᵏg‖_{L²}` for `C^k` functions (`exists_hsENormFn_natCast_le`).
-/

namespace Library

open MeasureTheory SchwartzMap FourierTransform TemperedDistribution Real
open scoped ENNReal LineDeriv RealInnerProductSpace

noncomputable section

namespace FourierSobolevL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Derivatives along direction lists: classical versus distributional -/

end FourierSobolevL2

end

end Library
