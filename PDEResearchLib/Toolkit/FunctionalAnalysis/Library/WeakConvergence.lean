import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.CompactOperators

/-! ## L333: Weak convergence in normed spaces: subsequences, uniqueness of weak limits, general scalar fields, weak plus norm convergence, compact operators; the sine system of `L²(0, π)` -/

/-!
# Weak convergence

Elementary facts of the Library predicate `WeakConv.WeakTendsto` (real normed spaces, L1) and of
weak convergence over a general scalar field:
* `WeakConv.WeakTendsto.comp_strictMono`, `WeakConv.WeakTendsto.unique`: subsequences and
  uniqueness of weak limits;
* `WeakConv.tendsto_clm_map_of_forall_clm`, `WeakConv.tendsto_norm_sub_sq_of_forall_clm`: weak
  continuity of bounded operators and "weak + convergence of norms ⇒ strong" over `RCLike` /
  nontrivially normed scalar fields;
* `IsCompactOperator.tendsto_of_weakTendsto`: compact operators send weakly convergent sequences
  to norm-convergent ones; `IsSeqCompactOperator.isCompactOperator`: the sequential criterion
  for compactness of an arbitrary map (no linearity or continuity);
* `WeakConv.sinPiL2`: the normalised sines `√(2/π) sin(nx)` in `L²(0, π)`, orthonormal, of norm
  `1`, weakly null but not strongly null (sibling of the Library's `sinL2` on `(0, 2π)`).
-/

namespace Library

section
open Filter Topology MeasureTheory Real
open scoped InnerProductSpace

namespace WeakConv

section Normed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]


end Normed

section GeneralScalars


end GeneralScalars

/-! ### The normalised sine system of `L²(0, π)` -/


end WeakConv

end

section
open Filter Topology


end

noncomputable section

open Filter Topology

/-! ### The sequential criterion for compact operators, for arbitrary maps -/

/-- [tbnode: ref:96afdc2cc954d7e4a257dbe1] **Sequential criterion for compact operators (any map)**:
let `T : E → F` be any map (no linearity or continuity) from a normed group to a pseudo-metric
space. If every bounded sequence `(xₙ)` in `E` (`‖xₙ‖ ≤ M`) has a subsequence `x_{m j}` with
`T (x_{m j})` convergent in `F` (`Library.IsSeqCompactOperator T`), then `T` is a compact operator
(`IsCompactOperator T`: the closed unit ball, a neighbourhood of `0`, is mapped into the compact set
`closure (T '' closedBall 0 1)`).
Encoding: the hypothesis is the Library's `IsSeqCompactOperator`, which is literally the reference's
`∀ x M, (∀ n, ‖x n‖ ≤ M) → ∃ m y, StrictMono m ∧ Tendsto (fun j => T (x (m j))) atTop (𝓝 y)`.
[uses: Library.IsSeqCompactOperator, Library.isSeqCompactOperator_iff_isCompactOperator] -/
theorem IsSeqCompactOperator.isCompactOperator {E F : Type*} [NormedAddCommGroup E]
    [PseudoMetricSpace F] {T : E → F} (h : IsSeqCompactOperator T) : IsCompactOperator T := by
  refine ⟨closure (T '' Metric.closedBall 0 1), ?_, ?_⟩
  · refine IsSeqCompact.isCompact ?_
    intro z hz
    have happrox : ∀ n : ℕ, ∃ x : E, ‖x‖ ≤ 1 ∧ dist (z n) (T x) < 1 / (n + 1 : ℝ) := by
      intro n
      have hzn := hz n
      rw [Metric.mem_closure_iff] at hzn
      obtain ⟨w, hw_mem, hw_dist⟩ := hzn (1 / (n + 1 : ℝ)) (by positivity)
      obtain ⟨x, hx_ball, hx_eq⟩ := hw_mem
      exact ⟨x, mem_closedBall_zero_iff.mp hx_ball, by rwa [hx_eq]⟩
    choose x hx_norm hx_dist using happrox
    obtain ⟨m, y, hm, hconv⟩ := h x 1 hx_norm
    refine ⟨y, ?_, m, hm, ?_⟩
    · refine mem_closure_of_tendsto hconv (Filter.Eventually.of_forall fun j => ?_)
      exact ⟨x (m j), mem_closedBall_zero_iff.mpr (hx_norm (m j)), rfl⟩
    · rw [tendsto_iff_dist_tendsto_zero]
      have hg : Tendsto (fun j : ℕ => 1 / (j + 1 : ℝ) + dist (T (x (m j))) y) atTop
          (𝓝 0) := by
        have h1 : Tendsto (fun j : ℕ => 1 / (j + 1 : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 : Tendsto (fun j => dist (T (x (m j))) y) atTop (𝓝 0) :=
          tendsto_iff_dist_tendsto_zero.mp hconv
        have h3 := h1.add h2
        rwa [add_zero] at h3
      refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_) hg
      have htri : dist ((z ∘ m) j) y ≤ dist (z (m j)) (T (x (m j))) + dist (T (x (m j))) y :=
        dist_triangle _ _ _
      refine htri.trans (add_le_add ?_ le_rfl)
      refine (hx_dist (m j)).le.trans ?_
      have hmj : (j : ℝ) + 1 ≤ (m j : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ hm.le_apply
      exact one_div_le_one_div_of_le (by positivity) hmj
  · refine Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) ?_
    intro w hw
    exact subset_closure ⟨w, hw, rfl⟩

end

end Library
