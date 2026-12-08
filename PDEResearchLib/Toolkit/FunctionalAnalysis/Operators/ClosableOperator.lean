import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Algebra.Module.LinearPMap

/-!
# Closable operators: quasi-dissipativity and closed graph inequalities

Two facts on unbounded operators `A : E →ₗ.[ℂ] E` used when a generator is obtained as the closure
of an operator defined on smooth functions.

## Main results

* `LinearPMap.isClosable_of_re_inner_le`: on a complex inner product space, a densely defined
  quasi-dissipative operator (`Re ⟪A x, x⟫ ≤ ω ‖x‖²` on `D(A)`) is closable.
* `LinearPMap.forall_closure_of_forall`: a property of the pairs `(x, A x)` described by a closed
  set of `E × E` passes from the graph of `A` to the graph of its closure.
-/

open Filter Topology
open scoped InnerProductSpace

namespace LinearPMap

section Closable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **A densely defined quasi-dissipative operator is closable**: if `D(A)` is dense and
`Re ⟪A x, x⟫ ≤ ω ‖x‖²` on `D(A)`, then `A` is closable. -/
theorem isClosable_of_re_inner_le (A : E →ₗ.[ℂ] E) (hdense : Dense (A.domain : Set E))
    {om : ℝ}
    (hd : ∀ x : A.domain, RCLike.re ⟪A x, (x : E)⟫_ℂ ≤ om * ‖(x : E)‖ ^ 2) : A.IsClosable := by
  set g := A.graph.topologicalClosure
  have hg : ∀ (q : E × E) (_hq : q ∈ g) (_hq' : q.fst = 0), q.snd = 0 := by
    intro q hq hq1
    -- `Re⟨q.2, z⟩ ≤ 0` for `z ∈ D(A)`
    have key : ∀ z : A.domain, RCLike.re ⟪q.2, (z : E)⟫_ℂ ≤ 0 := by
      intro z
      have hstep : ∀ t : ℝ, 0 < t → t * RCLike.re ⟪q.2, (z : E)⟫_ℂ ≤
          om * ‖(z : E)‖ ^ 2 - RCLike.re ⟪A z, (z : E)⟫_ℂ := by
        intro t ht
        have hS : _root_.IsClosed
            {p : E × E | RCLike.re ⟪A z + (t : ℂ) • p.2, (z : E) + (t : ℂ) • p.1⟫_ℂ
              ≤ om * ‖(z : E) + (t : ℂ) • p.1‖ ^ 2} :=
          isClosed_le (RCLike.continuous_re.comp ((continuous_const.add
            (continuous_const.smul continuous_snd)).inner (continuous_const.add
              (continuous_const.smul continuous_fst))))
            (continuous_const.mul ((continuous_const.add
              (continuous_const.smul continuous_fst)).norm.pow 2))
        have hsub : (A.graph : Set (E × E)) ⊆ {p : E × E | RCLike.re ⟪A z + (t : ℂ) • p.2,
            (z : E) + (t : ℂ) • p.1⟫_ℂ ≤ om * ‖(z : E) + (t : ℂ) • p.1‖ ^ 2} := by
          intro p hp
          obtain ⟨y, hy1, hy2⟩ := (A.mem_graph_iff).1 hp
          have := hd (z + (t : ℂ) • y)
          rw [LinearPMap.map_add, LinearPMap.map_smul] at this
          simp only [Set.mem_setOf_eq]
          rw [← hy1, ← hy2]
          simpa using this
        have hq' : q ∈ _root_.closure (A.graph : Set (E × E)) := by
          rw [← Submodule.topologicalClosure_coe]; exact hq
        have h1 := closure_minimal hsub hS hq'
        simp only [Set.mem_setOf_eq, hq1, smul_zero, add_zero] at h1
        rw [inner_add_left, _root_.map_add, inner_smul_left, Complex.conj_ofReal] at h1
        simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at h1 ⊢
        linarith
      by_contra hpos
      push Not at hpos
      set c := om * ‖(z : E)‖ ^ 2 - RCLike.re ⟪A z, (z : E)⟫_ℂ
      have := hstep ((|c| + 1) / RCLike.re ⟪q.2, (z : E)⟫_ℂ) (by positivity)
      rw [div_mul_cancel₀ _ hpos.ne'] at this
      linarith [le_abs_self c]
    have hall : ∀ z : E, RCLike.re ⟪q.2, z⟫_ℂ ≤ 0 := fun z =>
      hdense.induction (P := fun z => RCLike.re ⟪q.2, z⟫_ℂ ≤ 0) (fun z hz => key ⟨z, hz⟩)
        (isClosed_le (RCLike.continuous_re.comp (continuous_const.inner continuous_id))
          continuous_const) z
    have := hall q.2
    rw [inner_self_eq_norm_sq] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm this (sq_nonneg _)))
  exact ⟨g.toLinearPMap, (Submodule.toLinearPMap_graph_eq g hg).symm⟩

end Closable

/-- An inequality on the graph of `P` that is closed in the graph topology extends to the graph
of `P.closure`. -/
theorem forall_closure_of_forall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {P : E →ₗ.[ℂ] E} {S : Set (E × E)} (hS : _root_.IsClosed S)
    (h : ∀ x : P.domain, ((x : E), P x) ∈ S) (x : P.closure.domain) :
    ((x : E), P.closure x) ∈ S := by
  by_cases hP : P.IsClosable
  · have hx := P.closure.mem_graph x
    rw [← hP.graph_closure_eq_closure_graph, ← SetLike.mem_coe,
      Submodule.topologicalClosure_coe] at hx
    refine closure_minimal (fun q hq => ?_) hS hx
    obtain ⟨y, hy1, hy2⟩ := (P.mem_graph_iff).1 hq
    have := h y
    rwa [hy1, hy2, Prod.mk.eta] at this
  · revert x
    rw [LinearPMap.closure_def' hP]
    exact h

end LinearPMap
