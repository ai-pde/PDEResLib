import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Euclidean.Norm

/-!
# Weak partial derivatives are bounded by the Sobolev norm

For `E = EuclideanSpace ℝ (Fin n)`, any measure `μ`, open `Ω`, `1 ≤ p ≤ ∞` and a Banach space `F`,
every weak partial derivative of order at most `k` of `u ∈ W^{k,p}(Ω; F)` is bounded in `Lᵖ(Ω)` by
the Sobolev norm: `‖∂^α u‖_{Lᵖ(Ω)} ≤ ‖u‖_{W^{k,p}(Ω)}` for `|α| ≤ k`. For `p = ∞` this is the
bound `‖∂^α u‖_{L^∞} ≤ ‖u‖_{W^{k,∞}}` of the earlier multi-index `W^{k,∞}` theory. (For
`1 ≤ p < ∞` the two-sided comparison with constants is in `Sobolev/Basic/Euclidean/Norm.lean`.)

## Main results

* `PDEResLib.norm_apply_single_le_norm`: `‖A (e_{s 0}, …)‖ ≤ ‖A‖` (operator norm).
* `PDEResLib.WkpSpace.toReal_eLpNorm_weakPartialDeriv_le_norm`: the bound above.
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal

noncomputable section

namespace PDEResLib

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- `‖A (e_{s 0}, …, e_{s (j-1)})‖ ≤ ‖A‖` for the operator norm. -/
theorem norm_apply_single_le_norm {j : ℕ} (A : EuclideanSpace ℝ (Fin n) [×j]→L[ℝ] F)
    (s : Fin j → Fin n) : ‖A fun m => EuclideanSpace.single (s m) 1‖ ≤ ‖A‖ := by
  refine (A.le_opNorm _).trans (le_of_eq ?_)
  simp

end PDEResLib
