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
  refine ⟨A.graph.topologicalClosure.toLinearPMap,
    (Submodule.toLinearPMap_graph_eq _ fun q hq hq1 ↦ ?_).symm⟩
  -- `Re⟨A z + p.2, z + p.1⟩ ≤ ω ‖z + p.1‖²` holds on the closure of the graph
  have hcl : ∀ z : A.domain, ∀ p ∈ A.graph.topologicalClosure,
      RCLike.re ⟪A z + p.2, (z : E) + p.1⟫_ℂ ≤ om * ‖(z : E) + p.1‖ ^ 2 := fun z ↦ by
    refine closure_minimal (s := (A.graph : Set (E × E))) (fun p hp ↦ ?_)
      (isClosed_le (RCLike.continuous_re.comp (by fun_prop)) (by fun_prop))
    obtain ⟨y, hy1, hy2⟩ := A.mem_graph_iff.1 hp
    simpa [← hy1, ← hy2, LinearPMap.map_add] using hd (z + y)
  -- applied to `t • q` with `t → ∞` it gives `Re⟨q.2, z⟩ ≤ 0` for `z ∈ D(A)`
  have key : ∀ z : A.domain, RCLike.re ⟪q.2, (z : E)⟫_ℂ ≤ 0 := fun z ↦ by
    by_contra! hpos
    obtain ⟨t, ht⟩ := exists_gt
      ((om * ‖(z : E)‖ ^ 2 - RCLike.re ⟪A z, (z : E)⟫_ℂ) / RCLike.re ⟪q.2, (z : E)⟫_ℂ)
    have h := hcl z _ (A.graph.topologicalClosure.smul_mem (t : ℂ) hq)
    rw [div_lt_iff₀ hpos] at ht
    simp [hq1, inner_add_left, -Complex.coe_smul, inner_smul_left] at h ht
    linarith
  have hq2 := hdense.induction (P := fun z ↦ RCLike.re ⟪q.2, z⟫_ℂ ≤ 0) (fun z hz ↦ key ⟨z, hz⟩)
    (isClosed_le (by fun_prop) continuous_const) q.2
  rw [inner_self_eq_norm_sq] at hq2
  simpa using hq2.antisymm (sq_nonneg _)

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
    refine closure_minimal (fun q hq ↦ ?_) hS hx
    obtain ⟨y, hy1, hy2⟩ := (P.mem_graph_iff).1 hq
    have := h y
    rwa [hy1, hy2, Prod.mk.eta] at this
  · revert x
    rw [LinearPMap.closure_def' hP]
    exact h

end LinearPMap
