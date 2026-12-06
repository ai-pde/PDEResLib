import Mathlib
import PDEResearchLib.Toolkit.Calculus.Library.SmoothCutoff
import PDEResearchLib.Toolkit.Calculus.Library.Divergence
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities

/-!
# Interior cutoffs of open sets and the frontier-vanishing divergence lemma

For an arbitrary open set `Ω` of a finite-dimensional real inner product space (no boundary
regularity):

* `Cutoff.exists_contDiff_cutoff_infDist`: smooth cutoffs `χ_δ` equal to `0` near `Ωᶜ` and to `1`
  at distance `≥ 4δ` from it, with `‖Dχ_δ‖ ≤ 1/δ`;
* `Cutoff.norm_le_mul_infDist_compl_of_frontier_zero`: `|f x| ≤ L · dist(x, Ωᶜ)` for `f` vanishing
  on `∂Ω` with `‖Df‖ ≤ L` on `Ω̄`;
* `Cutoff.integral_fderiv_apply_eq_zero_of_frontier_zero`: `∫_Ω ∂_v f = 0` for bounded `Ω` and
  `f ∈ C¹` near `Ω̄` vanishing on `∂Ω`.
-/

namespace Library

/-! ## L45: Interior cutoffs and the frontier-vanishing divergence lemma -/

section
open MeasureTheory Metric Set Filter Topology Bornology
open scoped Convolution ContDiff

namespace Cutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Cutoff
end

section
open MeasureTheory Set Bornology
open scoped Laplacian

namespace Cutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Cutoff

end

end Library

/-! ### Green's symmetric identity for boundary-vanishing functions, closure regularity only

`integral_mul_laplacian_eq_neg_of_frontier_zero` needs `C²` on an open neighbourhood of `Ω̄`;
the identity below takes only `C(Ω̄) ∩ C²(Ω)` with bounded gradient, on an arbitrary bounded
open set (no boundary regularity).
-/

namespace Library

open MeasureTheory Set Bornology Metric Filter Topology
open scoped Laplacian

namespace Cutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Cutoff

/-! ### Integrated divergences of fields vanishing on the boundary; integration by parts
against compactly supported vector fields (`Library.divergence` form)
-/

section
open Set Filter Topology Metric MeasureTheory Bornology
open scoped ContDiff RealInnerProductSpace

namespace Cutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Cutoff

section VectorIBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end VectorIBP

end

/-! ### Green's first identity with one factor vanishing on the frontier -/

section

open MeasureTheory Set Bornology
open scoped RealInnerProductSpace Laplacian

namespace Cutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Cutoff


namespace Cutoff

section TestFunctionGreenIdentity

open MeasureTheory Set Filter Topology Metric Bornology
open scoped RealInnerProductSpace Laplacian ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end TestFunctionGreenIdentity

end Cutoff

end

end Library

/-!
### Green's second identity for functions vanishing on the boundary, `C²` near `Ω̄`

For `Ω` bounded and open in a finite-dimensional real inner product space and `u, v ∈ C²(O)` on an
open `O ⊇ Ω̄`, both vanishing on `∂Ω`: `∫_Ω (u Δv − v Δu) = 0`, with no boundary regularity of
`Ω` (every dimension, any bounded open set; the ball and interval cases of the reference are
instances). It is the `C²(O)` entrance to the closure-regularity identity
`Library.Cutoff.integral_mul_laplacian_eq_of_frontier_zero_of_closure`.
-/

namespace Library

section
open MeasureTheory Set Bornology Metric
open scoped Laplacian

namespace Cutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Cutoff

end

end Library

namespace Library

section
open MeasureTheory Set Bornology
open scoped Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end

end Library

namespace Library

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

section VectorIBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end VectorIBP

end Library

namespace Library

open MeasureTheory Set Bornology Metric Filter Topology
open scoped Laplacian

namespace Cutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Cutoff

end Library

namespace Library

section
open Set Filter Topology Metric MeasureTheory Bornology
open scoped RealInnerProductSpace

namespace Cutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Cutoff

end

end Library

/-! ### Green's first identity against `C²_c` test functions with a `C¹` factor

* `Cutoff.setIntegral_mul_laplacian_eq_neg_setIntegral_inner_gradient`: for `g ∈ C¹(U)` and
  `w ∈ C²_c` with `tsupport w ⊆ U`, `∫_U g Δw = −∫_U ⟪∇g, ∇w⟫`.
-/

namespace Library

open MeasureTheory Set
open scoped RealInnerProductSpace Laplacian

namespace Cutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Cutoff

end Library

namespace Library

section
open MeasureTheory Set
open scoped RealInnerProductSpace Laplacian

namespace Cutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Cutoff

end

section
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace

namespace Cutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Cutoff

end

end Library

/-!
### Whole-space Green's first identity with one compactly supported factor

The cases `U = univ` of `Library.Cutoff.setIntegral_laplacian_mul_eq_neg_integral_inner_of_tsupport_subset`
(compact support on the `C¹` factor) and
`Library.Cutoff.setIntegral_mul_laplacian_eq_neg_setIntegral_inner_gradient` (compact support on
the `C²` factor).
-/

namespace Library

section WholeSpaceGreen

open MeasureTheory Set
open scoped RealInnerProductSpace Laplacian

namespace Cutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Cutoff

end WholeSpaceGreen


section

open MeasureTheory Metric Set Filter Topology Bornology
open scoped RealInnerProductSpace ContDiff Laplacian

namespace Cutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Cutoff

end

end Library
