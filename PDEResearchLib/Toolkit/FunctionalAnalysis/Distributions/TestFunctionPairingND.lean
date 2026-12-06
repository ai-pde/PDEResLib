import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Pairing with Test Functions on an Open Set (`n` dimensions)

Integration by parts against smooth compactly supported test functions supported in an open
set `U` of a finite-dimensional real vector space, formulated with *directional derivatives*
`fun x => fderiv ℝ φ x v`.  This is the analytic backbone of weak (distributional) solution
concepts: no boundary terms appear because the test function vanishes near `∂U`, and the
"coefficient" function only needs regularity on `U`.

## Main declarations

* `tsupport_dirDeriv_subset`, `hasCompactSupport_dirDeriv`, `contDiff_dirDeriv`,
  `contDiffOn_dirDeriv_of_isOpen` — bookkeeping for directional derivatives.
* `continuous_mul_of_continuousOn_of_tsupport_subset`,
  `integrable_mul_of_continuousOn_of_tsupport_subset` — a product `g · h` with `g` merely
  continuous on `U` and `h` compactly supported in `U` is continuous / integrable on the whole
  space.
* `integral_mul_dirDeriv_eq_neg`, `setIntegral_mul_dirDeriv_eq_neg` — first-order IBP
  `∫ g ∂_vφ = −∫ (∂_v g) φ` for `g ∈ C¹(U)` (over the whole space / over `U`).
* `integral_mul_dirDeriv2_eq` — second-order IBP `∫ g ∂_v∂_vφ = ∫ (∂_v∂_v g) φ` for `g ∈ C²(U)`.
* `fderiv_dirDeriv_eq`, `dirDeriv2_comm` — mixed directional derivatives of a `C²` function
  commute (Schwarz/Clairaut, from Mathlib's `isSymmSndFDerivAt`).
* `hasLineDerivAt_zero_of_forall_eq`, `integral_mul_dirDeriv_eq_zero_of_hasLineDerivAt_zero` —
  a function constant along the direction `v` pairs to zero with `∂_vφ` (the mechanism behind
  "travelling waves are weak solutions").
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace PDE.Background.FunctionalAnalysis.TestFunctionPairingND

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Directional derivatives: supports and regularity -/

/-! ## Products of an interior-regular function with a test function -/

/-! ## Symmetry of mixed directional derivatives -/

/-! ## Functions constant along a direction -/


/-! ## Integration by parts against test functions supported in `U` -/

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ## Fundamental lemma of the calculus of variations -/

end PDE.Background.FunctionalAnalysis.TestFunctionPairingND
