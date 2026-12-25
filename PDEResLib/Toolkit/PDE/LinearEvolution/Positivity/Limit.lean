import PDEResLib.Toolkit.PDE.LinearEvolution.Duality.Limit
import PDEResLib.Toolkit.PDE.LinearEvolution.Positivity.Stampacchia

/-!
# Nonnegative weak solutions

For `H = L²(ν)` and `K` the nonnegative cone, the hypotheses of the positivity theorem for the
regularized problems (`Positivity/Stampacchia.lean`) are stable under the truncation of `b` (where
`b` is replaced by `c ⟪·, ·⟫_W`) and hold for `r = ⟪·, ·⟫_V`, provided the inner products of `V`
and `W` satisfy `⟪v₊, v₋⟫ ≥ 0` (true for `H¹`-type norms, where it is `0`). With
`LinearEvolutionData.exists_weak_solution_ae_mem` (`Duality/Limit.lean`) this gives
`NegPart.exists_nonneg_weak_solution`: under the positivity hypotheses there is a nonnegative weak
solution.

The projected version (`ProjectedEvolutionData.exists_weak_solution`) is not covered: the
truncated skew forms `σ(P_N ·, ·)` do not satisfy the chain-rule identity `σ(v₋, v) = σ(v₋, v₋)`
in general (spectral projections do not commute with the lattice operations).
-/

open MeasureTheory Set Filter Topology WeakConv
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace PDEResLib

open TimeDependent

/-- The nonnegative cone of `L²(ν)` is convex. -/
theorem L2.convex_Ici_zero {α : Type*} [MeasurableSpace α] {ν : Measure α} :
    Convex ℝ (Ici (0 : Lp ℝ 2 ν)) := by
  intro x hx y hy a b ha hb _
  refine (Lp.coeFn_nonneg _).1 ?_
  filter_upwards [Lp.coeFn_add (a • x) (b • y), Lp.coeFn_smul a x, Lp.coeFn_smul b y,
    (Lp.coeFn_nonneg x).2 hx, (Lp.coeFn_nonneg y).2 hy] with t h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha h4) (mul_nonneg hb h5)


/-! ### Nonnegative weak solutions -/

namespace NegPart

open LinearEvolutionData

variable {V W α : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [MeasurableSpace α] {ν : Measure α}
  {P : LinearEvolutionData V W (Lp ℝ 2 ν)} (n : NegPart P.ι)

/-- **Existence of a nonnegative weak solution** (weak maximum principle), `H = L²(ν)`. Assume

* `σ(v₋, v) = σ(v₋, v₋)` (chain rule for the skew form),
* `b(t; v₊, v₋) ≥ 0` for a.e. `t`, `v₊ = v − v₋` (off-diagonal positivity),
* `⟪v₊, v₋⟫_V ≥ 0` and `⟪v₊, v₋⟫_W ≥ 0` (the lattice is compatible with the inner products of
  `V` and `W`, as for `H¹`-type norms),
* `⟨F(t), v₋⟩ ≤ 0` for a.e. `t`, and `u₀ ≥ 0`.

Then there is a weak solution `u ∈ L²(0, T; W)` of `∂ₜ u + S u + B(t) u = F`, `u(0) = u₀`, with
the bounds of `LinearEvolutionData.exists_weak_solution` and `u(t) ≥ 0` in `L²(ν)` for a.e.
`t ∈ (0, T)`. -/
theorem exists_nonneg_weak_solution {u₀ : Lp ℝ 2 ν} {F : ℝ → StrongDual ℝ W}
    (hF : MemLp F 2 P.μ)
    (hskew : ∀ v, P.skewForm (n.negPart v) (P.ι v) =
      P.skewForm (n.negPart v) (P.ι (n.negPart v)))
    (hb : ∀ᵐ t ∂P.μ, ∀ v, 0 ≤ P.gardingForm t (P.incVW (v - n.negPart v)) (n.negPart v))
    (hV : ∀ v, 0 ≤ ⟪v - n.negPart v, n.negPart v⟫)
    (hW : ∀ v, 0 ≤ ⟪P.incVW (v - n.negPart v), P.incVW (n.negPart v)⟫)
    (hF0 : ∀ᵐ t ∂P.μ, ∀ v, F t (P.incVW (n.negPart v)) ≤ 0) (hu₀ : 0 ≤ u₀) :
    ∃ u : Lp W 2 P.μ, P.IsWeakSolution u₀ F u ∧
      (∀ᵐ t ∂P.μ, ‖P.incWH (u t)‖ ^ 2 ≤ P.energyBound u₀ F) ∧
      P.gardingConst * (∫ t in Ioo 0 P.T, ‖u t‖ ^ 2) ≤ P.energyBound u₀ F ∧
      ∀ᵐ t ∂P.μ, 0 ≤ P.incWH (u t) := by
  refine P.exists_weak_solution_ae_mem u₀ hF isClosed_Ici L2.convex_Ici_zero
    fun k v hv hsol => ?_
  have hκ : (0 : ℝ) ≤ 1 / (k + 1) := by positivity
  have hrc : ∀ v : V, ‖v‖ ^ 2 - 0 * ‖(P.truncate k).ι v‖ ^ 2 ≤
      (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) v v := fun v => by
    rw [zero_mul, sub_zero]; exact (real_inner_self_eq_norm_sq v).ge
  have hM : ∀ᵐ t ∂(P.truncate k).μ, ‖(P.truncate k).gardingForm t‖ ≤ k + ‖P.coerciveForm‖ :=
    Eventually.of_forall (P.norm_truncatedForm_le k)
  have hbk : ∀ᵐ t ∂(P.truncate k).μ, ∀ v, 0 ≤ (P.truncate k).gardingForm t
      ((P.truncate k).incVW (v - n.negPart v)) (n.negPart v) := by
    filter_upwards [hb] with t ht v
    simp only [truncate_gardingForm, truncate_incVW, truncatedForm]
    split_ifs
    · exact ht v
    · rw [coerciveForm_apply]
      exact mul_nonneg P.gardingConst_pos.le (hW v)
  exact n.ae_nonneg_of_isViscousWeakSolution (P := P.truncate k) hκ le_rfl hrc hF hv hM hsol
    hskew hbk (fun v => by rw [innerSL_apply_apply]; exact hV v) hF0 hu₀

end NegPart

end PDEResLib
