import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Weak.Basic

/-!
# Mazur's lemma

A weakly convergent sequence has convex combinations of its tails which converge strongly.

## Main results

* `PDEResLib.exists_convexHull_tendsto_of_weakTendsto`: **Mazur's lemma**.
-/

open Set Filter Topology

noncomputable section

namespace PDEResLib

open WeakConv

/-- **Mazur's lemma**: if `xₙ ⇀ a` weakly, then there are `yₖ → a` in norm such that `yₖ` is a
convex combination of the `xₙ` with `n ≥ k`. -/
theorem exists_convexHull_tendsto_of_weakTendsto {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x : ℕ → X} {a : X} (h : WeakTendsto x a) :
    ∃ y : ℕ → X, (∀ k, y k ∈ convexHull ℝ (x '' Ici k)) ∧ Tendsto y atTop (𝓝 a) := by
  have h1 (k : ℕ) : a ∈ closure (convexHull ℝ (x '' Ici k)) := by
    refine mem_of_weakTendsto_of_isClosed_of_convex isClosed_closure
      (convex_convexHull ℝ _).closure (x := fun n ↦ x (n + k)) (fun n ↦ ?_)
      (weakTendsto_comp_tendsto_atTop h (tendsto_add_atTop_nat k))
    exact subset_closure (subset_convexHull ℝ _ ⟨n + k, Nat.le_add_left k n, rfl⟩)
  have h2 (k : ℕ) : ∃ y ∈ convexHull ℝ (x '' Ici k), dist a y < 1 / ((k : ℝ) + 1) :=
    Metric.mem_closure_iff.1 (h1 k) _ (by positivity)
  choose y hy hd using h2
  refine ⟨y, hy, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (dist_comm _ _).trans_le (hd k).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

end PDEResLib
