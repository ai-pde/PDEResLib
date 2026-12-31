import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Algebra.Module.LinearPMap

/-!
# The hypocoercive compensator `(1 + S* S)⁻¹ S*`

For a closed operator `S : H →ₗ.[𝕜] H` on a Hilbert space, the bounded operator
`A = (1 + S* S)⁻¹ S*` is the compensator of Dolbeault–Mouhot–Schmeiser hypocoercivity (applied
to `S = T P`, the transport of macroscopic states). This file constructs it without adjoints:
`A f` is the first component of the orthogonal projection of `(0, f)` onto the graph of `S` in the
Hilbert sum `H ⊕ H`. Equivalently, `g = A f` is the unique `g ∈ D(S)` with

  `⟪g, φ⟫ + ⟪S g, S φ⟫ = ⟪f, S φ⟫`   for all `φ ∈ D(S)`,

the weak form of `(1 + S* S) g = S* f`.

## Main definitions

* `LinearPMap.graphL2 S`: the graph of `S` as a submodule of `WithLp 2 (H × H)`;
* `LinearPMap.compensator S`: the compensator `A`, a bounded operator;
* `LinearPMap.compCompensator S`: the bounded operator `S A`.

## Main results

* `LinearPMap.inner_compensator_add_inner_eq`: the weak equation above;
* `LinearPMap.compensator_mem_domain`, `LinearPMap.apply_compensator_eq_compCompensator`: for
  closed `S`, `A f ∈ D(S)` and `S (A f) = (S A) f`;
* `LinearPMap.eq_compensator_apply`: uniqueness of solutions of the weak equation;
* `LinearPMap.norm_compensator_le`, `LinearPMap.norm_compCompensator_le`: `‖A‖ ≤ ½` and
  `‖S A‖ ≤ 1`.

## Implementation notes

The orthogonal projection is taken onto `graphL2 Sᗮᗮ`, the closure of the graph, so that the
definitions need no closedness hypothesis; for closed `S` this closure is the graph itself. Both
components of the projected point are kept as bounded operators, so that `S A` appears in
statements without domain proofs. The
construction replaces the von Neumann theorem (`1 + S* S` is bijective, Kato V.3.24) used by
[DMS15]: only the weak equation is needed downstream.

## References

* [DMS15] J. Dolbeault, C. Mouhot, C. Schmeiser, *Hypocoercivity for linear kinetic equations
  conserving mass*, Trans. Amer. Math. Soc. 367 (2015) 3807–3828, §1.3.
* T. Kato, *Perturbation Theory for Linear Operators*, Springer, Theorem V.3.24.
-/

open scoped InnerProductSpace

namespace LinearPMap

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The graph of `S` as a submodule of the Hilbert sum `WithLp 2 (H × H)`. -/
def graphL2 (S : H →ₗ.[𝕜] H) : Submodule 𝕜 (WithLp 2 (H × H)) :=
  S.graph.comap (WithLp.linearEquiv 2 𝕜 (H × H)).toLinearMap

/-- Membership in `graphL2` is membership of the underlying pair in the graph. -/
theorem mem_graphL2 {S : H →ₗ.[𝕜] H} {p : WithLp 2 (H × H)} :
    p ∈ S.graphL2 ↔ WithLp.ofLp p ∈ S.graph :=
  Iff.rfl

/-- The graph of a closed operator is closed in the Hilbert sum. -/
theorem isClosed_graphL2 {S : H →ₗ.[𝕜] H} (hS : S.IsClosed) :
    _root_.IsClosed (S.graphL2 : Set (WithLp 2 (H × H))) :=
  hS.preimage (WithLp.prodContinuousLinearEquiv 2 𝕜 H H).continuous

variable [CompleteSpace H]

/-- The point `(A f, S A f)`: the orthogonal projection of `(0, f)` onto the closure of the graph
of `S` in `H ⊕ H`. -/
noncomputable def compensatorGraphPoint (S : H →ₗ.[𝕜] H) : H →L[𝕜] WithLp 2 (H × H) :=
  (S.graphL2ᗮᗮ).starProjection ∘L
    ((WithLp.prodContinuousLinearEquiv 2 𝕜 H H).symm : H × H →L[𝕜] WithLp 2 (H × H)) ∘L
      ContinuousLinearMap.inr 𝕜 H H

/-- The **hypocoercive compensator** `A = (1 + S* S)⁻¹ S*`: the first component of the orthogonal
projection of `(0, f)` onto the closure of the graph of `S` in `H ⊕ H`. -/
noncomputable def compensator (S : H →ₗ.[𝕜] H) : H →L[𝕜] H :=
  WithLp.fstL 2 𝕜 H H ∘L S.compensatorGraphPoint

/-- The bounded operator `S A = S (1 + S* S)⁻¹ S*`: the second component of the projection
defining the compensator. For closed `S` it is `S` applied to `A f`
(`apply_compensator_eq_compCompensator`). -/
noncomputable def compCompensator (S : H →ₗ.[𝕜] H) : H →L[𝕜] H :=
  WithLp.sndL 2 𝕜 H H ∘L S.compensatorGraphPoint

variable {S : H →ₗ.[𝕜] H}

/-- The projected point `(A f, S (A f))` lies on the graph when `S` is closed. -/
private theorem compensatorGraphPoint_mem (hS : S.IsClosed) (f : H) :
    S.compensatorGraphPoint f ∈ S.graphL2 := by
  have hcl : S.graphL2ᗮᗮ = S.graphL2 := by
    rw [Submodule.orthogonal_orthogonal_eq_closure]
    exact Submodule.ext fun p ↦ by
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, (isClosed_graphL2 hS).closure_eq]
      rfl
  have h := (S.graphL2ᗮᗮ).starProjection_apply_mem (WithLp.toLp 2 ((0 : H), f))
  exact (SetLike.ext_iff.1 hcl _).1 h

/-- The projected point is `(y, S y)` for some `y ∈ D(S)`. -/
private theorem exists_graph_point (hS : S.IsClosed) (f : H) :
    ∃ y : S.domain, (y : H) = S.compensator f ∧ S y = S.compCompensator f :=
  (mem_graph_iff S).1 (mem_graphL2.1 (compensatorGraphPoint_mem hS f))

/-- For closed `S`, the compensator takes values in the domain of `S`. -/
theorem compensator_mem_domain (hS : S.IsClosed) (f : H) : S.compensator f ∈ S.domain := by
  obtain ⟨y, hy, -⟩ := exists_graph_point hS f
  exact hy ▸ y.property

/-- For closed `S`, `compCompensator` is `S` applied to the compensator. -/
theorem apply_compensator_eq_compCompensator (hS : S.IsClosed) (f : H) :
    S ⟨S.compensator f, compensator_mem_domain hS f⟩ = S.compCompensator f := by
  obtain ⟨y, hy, hSy⟩ := exists_graph_point hS f
  rw [← hSy]
  exact congrArg S (Subtype.ext hy.symm)

/-- **The weak equation** `⟪A f, φ⟫ + ⟪S A f, S φ⟫ = ⟪f, S φ⟫` for all `φ ∈ D(S)`, i.e.
`(1 + S* S) (A f) = S* f` weakly. -/
theorem inner_compensator_add_inner_eq (f : H) (φ : S.domain) :
    ⟪S.compensator f, (φ : H)⟫_𝕜 + ⟪S.compCompensator f, S φ⟫_𝕜 = ⟪f, S φ⟫_𝕜 := by
  set v := WithLp.toLp 2 ((0 : H), f)
  set p := (S.graphL2ᗮᗮ).starProjection v
  have hφ : WithLp.toLp 2 ((φ : H), S φ) ∈ S.graphL2ᗮᗮ :=
    Submodule.le_orthogonal_orthogonal _ (mem_graphL2.2 (S.mem_graph φ))
  have h0 := (S.graphL2ᗮᗮ).starProjection_inner_eq_zero v _ hφ
  rw [WithLp.prod_inner_apply] at h0
  have e1 : (WithLp.ofLp (v - p)).1 = -(WithLp.ofLp p).1 := by
    simp [v]
  have e2 : (WithLp.ofLp (v - p)).2 = f - (WithLp.ofLp p).2 := by
    simp [v]
  rw [e1, e2, inner_neg_left, inner_sub_left] at h0
  change ⟪(WithLp.ofLp p).1, (φ : H)⟫_𝕜 + ⟪(WithLp.ofLp p).2, S φ⟫_𝕜 = ⟪f, S φ⟫_𝕜
  linear_combination -h0

/-- **Uniqueness**: a solution `g ∈ D(S)` of the weak equation is `A f`. -/
theorem eq_compensator_apply (hS : S.IsClosed) {f : H} (g : S.domain)
    (hg : ∀ φ : S.domain, ⟪(g : H), (φ : H)⟫_𝕜 + ⟪S g, S φ⟫_𝕜 = ⟪f, S φ⟫_𝕜) :
    (g : H) = S.compensator f := by
  set a : S.domain := ⟨S.compensator f, compensator_mem_domain hS f⟩
  have ha : S a = S.compCompensator f := apply_compensator_eq_compCompensator hS f
  have h : ∀ φ : S.domain, ⟪((g - a : S.domain) : H), (φ : H)⟫_𝕜 + ⟪S (g - a), S φ⟫_𝕜 = 0 := by
    intro φ
    have h1 := inner_compensator_add_inner_eq f φ
    have h2 := hg φ
    rw [map_sub, Submodule.coe_sub, inner_sub_left, inner_sub_left, ha]
    linear_combination h2 - h1
  set x : H := ((g - a : S.domain) : H)
  have h2 := h (g - a)
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
  have h3 : ‖x‖ ^ 2 + ‖S (g - a)‖ ^ 2 = 0 := by exact_mod_cast h2
  have h4 : ‖x‖ ^ 2 = 0 := by nlinarith [sq_nonneg (‖S (g - a)‖), sq_nonneg (‖x‖)]
  have h5 : (g : H) - S.compensator f = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
  exact sub_eq_zero.1 h5

/-- The energy identity `‖A f‖² + ‖S A f‖² = re ⟪f, S A f⟫`. -/
theorem norm_sq_compensator_add_norm_sq_eq (hS : S.IsClosed) (f : H) :
    ‖S.compensator f‖ ^ 2 + ‖S.compCompensator f‖ ^ 2 =
      RCLike.re ⟪f, S.compCompensator f⟫_𝕜 := by
  have h := congrArg RCLike.re
    (inner_compensator_add_inner_eq f ⟨S.compensator f, compensator_mem_domain hS f⟩)
  rw [apply_compensator_eq_compCompensator hS] at h
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_self_eq_norm_sq (𝕜 := 𝕜),
    ← AddMonoidHom.map_add RCLike.re]
  exact h

/-- `‖A f‖ ≤ ½ ‖f‖`. -/
theorem norm_compensator_apply_le (hS : S.IsClosed) (f : H) :
    ‖S.compensator f‖ ≤ 1 / 2 * ‖f‖ := by
  have h := norm_sq_compensator_add_norm_sq_eq hS f
  set y := S.compCompensator f
  have hcs : RCLike.re ⟪f, y⟫_𝕜 ≤ ‖f‖ * ‖y‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm f y)
  have : ‖S.compensator f‖ ^ 2 ≤ (1 / 2 * ‖f‖) ^ 2 := by
    nlinarith [sq_nonneg (‖y‖ - ‖f‖ / 2)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this

/-- `‖S A f‖ ≤ ‖f‖`. -/
theorem norm_compCompensator_apply_le (hS : S.IsClosed) (f : H) :
    ‖S.compCompensator f‖ ≤ ‖f‖ := by
  have h := norm_sq_compensator_add_norm_sq_eq hS f
  set y := S.compCompensator f
  have hcs : RCLike.re ⟪f, y⟫_𝕜 ≤ ‖f‖ * ‖y‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm f y)
  have : ‖y‖ ^ 2 ≤ ‖f‖ * ‖y‖ := by nlinarith [sq_nonneg ‖S.compensator f‖]
  by_cases hy : ‖y‖ = 0
  · rw [hy]; exact norm_nonneg f
  · nlinarith [norm_nonneg y, lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)]

/-- `‖A‖ ≤ ½`. -/
theorem norm_compensator_le (hS : S.IsClosed) : ‖S.compensator‖ ≤ 1 / 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (norm_compensator_apply_le hS)

/-- `‖S A‖ ≤ 1`. -/
theorem norm_compCompensator_le (hS : S.IsClosed) : ‖S.compCompensator‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]; exact norm_compCompensator_apply_le hS f

end LinearPMap
