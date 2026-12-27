import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Euclidean.Norm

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

/-- **Weak partial derivatives are bounded by the Sobolev norm**: `‖∂^α u‖_{Lᵖ(Ω)} ≤ ‖u‖_{W^{k,p}}`
for `u ∈ W^{k,p}(Ω; F)` and `|α| ≤ k` (any `1 ≤ p ≤ ∞`, in particular `p = ∞`). -/
theorem WkpSpace.toReal_eLpNorm_weakPartialDeriv_le_norm {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsLocallyFiniteMeasure μ] {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {k : ℕ} (u : WkpSpace μ Ω p k F) {α : Fin n → ℕ} (hα : ∑ i, α i ≤ k) :
    (eLpNorm (weakPartialDeriv μ Ω α u) p (μ.restrict Ω)).toReal ≤ ‖u‖ := by
  refine le_trans ?_ (u.toReal_eLpNorm_le_norm hα)
  refine ENNReal.toReal_mono (u.memWkp.memLp_weakIteratedFDeriv hα).eLpNorm_ne_top
    (eLpNorm_mono ((ContinuousMultilinearMap.apply ℝ (fun _ => EuclideanSpace ℝ (Fin n)) F
      _).continuous.comp_aestronglyMeasurable
        (u.memWkp.memLp_weakIteratedFDeriv hα).aestronglyMeasurable) fun x => ?_)
  exact norm_apply_single_le_norm _ _

end PDEResLib
