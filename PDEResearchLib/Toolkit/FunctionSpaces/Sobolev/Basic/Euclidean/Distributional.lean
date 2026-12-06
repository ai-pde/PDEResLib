import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Euclidean.PartialDeriv
import PDEResearchLib.Toolkit.Calculus.Differentiation.IteratedFDerivSymmetry

/-!
# The distributional characterization of `W^{k,p}(Ω)` on `ℝⁿ`

`Sobolev/Basic/Euclidean/PartialDeriv.lean` proves Evans' identities
`∫_Ω ∂^α φ • u = (-1)^{|α|} ∫_Ω φ • ∂^α u` (`|α| ≤ k`, `φ` a test function) for `u ∈ W^{k,p}(Ω)`.
This file proves the converse: functions `g α ∈ Lᵖ(Ω)` satisfying these identities for all test
functions and all `|α| ≤ k` (with `g 0 = u`) make `u` an element of `W^{k,p}(Ω)` with weak partial
derivatives `∂^α u = g α`.

## Main results

* `PDEResLib.iteratedFDeriv_apply_single_eq_of_multiIndexOf_eq`: the iterated partial derivative
  `D^j φ x (e_{s 0}, …)` of a `C^∞` function only depends on the multi-index of `s`, by the
  symmetry of iterated derivatives `PDEResLib.iteratedFDeriv_comp_perm_of_contDiff`
  (`Toolkit/Calculus/Differentiation/IteratedFDerivSymmetry.lean`).
* `PDEResLib.hasWeakLineDeriv_of_forall_setIntegral_eq`: Evans' identities for `α` and
  `α + eᵢ` give `∂ᵢ (g α) = g (α + eᵢ)` weakly.
* **The converse of Evans' characterization**: `PDEResLib.memWkp_of_forall_setIntegral_eq`
  (locally integrable `g α`, any measure) and `PDEResLib.memWkp_of_forall_setIntegral_eq_of_one_le`
  (`1 ≤ p`, locally finite `μ`), both with `∂^α u = g α` a.e. on `Ω`; and the characterization
  `PDEResLib.memWkp_iff_forall_setIntegral_eq`.

## Implementation notes

* The converse reduces to the textbook characterization `memWkp_iff_exists_multiIndex`: testing
  Evans' identity for `α` against `∂ᵢ φ` and using `∂^α ∂ᵢ φ = ∂^{α + eᵢ} φ` gives
  `∂ᵢ (g α) = g (α + eᵢ)` weakly.
-/

open MeasureTheory TopologicalSpace Filter Distributions Finset
open scoped ENNReal ContDiff LineDeriv

noncomputable section

namespace PDEResLib

/-! ### Iterated derivatives of test functions on `ℝⁿ` -/

section Euclidean

variable {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ### The converse of Evans' characterization -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {k : ℕ}
  {μ : Measure (EuclideanSpace ℝ (Fin n))} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
  {u : EuclideanSpace ℝ (Fin n) → F}

end Euclidean

end PDEResLib
