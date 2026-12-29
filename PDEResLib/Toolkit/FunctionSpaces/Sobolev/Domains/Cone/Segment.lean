import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Examples.Convex

/-!
# The segment condition

A set `Ω` in a real normed space `E` satisfies the *segment condition* if every frontier point
`x₀` has a neighbourhood `U` and a nonzero vector `y` such that the open segment from `z` to
`z + y` lies in `Ω` for every `z ∈ closure Ω ∩ U`.

It is the classical hypothesis under which the smooth functions on `E`, restricted to `Ω`, are
dense in `W^{k,p}(Ω)` for `p < ∞` (density up to the boundary). Every
graph boundary satisfies it, whatever the regularity of the graph, so it is implied by Lipschitz
and `C^k` boundaries; every convex set with nonempty interior satisfies it. It neither implies
nor is implied by the cone condition: an outward cusp satisfies it but not the cone condition,
and a slit disk satisfies the cone condition but not this one.

## Main definitions

* `PDEResLib.HasSegmentCondition Ω`: the segment condition.

## Main results

* `PDEResLib.HasGraphBoundary.hasSegmentCondition`: a graph boundary of any class satisfies the
  segment condition; in particular `HasLipschitzBoundary.hasSegmentCondition` and
  `HasCkBoundary.hasSegmentCondition`.
* `Convex.hasSegmentCondition`: a convex set with nonempty interior satisfies it.
* `PDEResLib.hasSegmentCondition_of_isClopen`, `hasSegmentCondition_univ`,
  `hasSegmentCondition_empty`.
* `PDEResLib.HasSegmentCondition.image_continuousAffineEquiv`: invariance under continuous affine
  equivalences (in particular translations and linear changes of variables).

## Implementation notes

* The neighbourhood is a filter neighbourhood `U ∈ 𝓝 x₀`; asking for an open `U` gives the same
  notion. The vector `y` is required to be nonzero, as in the classical definition
  (Adams–Fournier, *Sobolev Spaces*, §4.11).
* `Ω` is not assumed open. For open `Ω` and a frontier point `x₀`, the condition says that the
  translate `closure Ω ∩ U + t • y` lies in `Ω` for `0 < t < 1`.
* The old Sobolev layer had no segment condition. Its density theorem up to the boundary
  (`Approximation/SmoothApproximationUpToBoundaryWkp.lean`, Evans §5.3.3) assumes a bounded
  open set with `C^1` boundary. Under the segment condition the same density holds without
  boundedness (Adams–Fournier, Theorem 3.22), so the new statement is strictly more general.
-/

open Set Filter Topology Metric

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `Ω` satisfies the **segment condition**: every frontier point `x₀` has a neighbourhood `U`
and a nonzero vector `y` such that `z + t • y ∈ Ω` for all `z ∈ closure Ω ∩ U` and `0 < t < 1`. -/
def HasSegmentCondition (Ω : Set E) : Prop :=
  ∀ x₀ ∈ frontier Ω, ∃ U ∈ 𝓝 x₀, ∃ y : E, y ≠ 0 ∧
    ∀ z ∈ closure Ω ∩ U, ∀ t ∈ Ioo (0 : ℝ) 1, z + t • y ∈ Ω

variable {Ω : Set E}

/-- A set with empty frontier (a clopen set) satisfies the segment condition vacuously. -/
theorem hasSegmentCondition_of_isClopen (hΩ : IsClopen Ω) : HasSegmentCondition Ω := by
  intro x₀ hx₀
  rw [hΩ.frontier_eq] at hx₀
  exact absurd hx₀ (notMem_empty x₀)

/-- The whole space satisfies the segment condition. -/
theorem hasSegmentCondition_univ : HasSegmentCondition (univ : Set E) :=
  hasSegmentCondition_of_isClopen isClopen_univ

/-- The empty set satisfies the segment condition. -/
theorem hasSegmentCondition_empty : HasSegmentCondition (∅ : Set E) :=
  hasSegmentCondition_of_isClopen isClopen_empty

/-- **Graph boundaries satisfy the segment condition.** Near a frontier point the direction `v`
of the graph chart, scaled down, works; no regularity of the graph beyond continuity is used. -/
theorem HasGraphBoundary.hasSegmentCondition {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop}
    (h : HasGraphBoundary R Ω) : HasSegmentCondition Ω := by
  intro x₀ hx₀
  obtain ⟨ℓ, v, hv, g, U, hg, -, hU, hx₀U, hsub, hsup⟩ := h x₀ hx₀
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀U
  set s : ℝ := δ / (2 * (‖v‖ + 1)) with hs_def
  have hv1 : 0 < ‖v‖ + 1 := by positivity
  have hs : 0 < s := by positivity
  have hsv : s * ‖v‖ < δ / 2 := by
    rw [hs_def, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg v]
  refine ⟨ball x₀ (δ / 2), ball_mem_nhds x₀ (half_pos hδ), s • v,
    smul_ne_zero hs.ne' (ne_zero_of_apply_eq_one hv), fun z ⟨hzc, hzb⟩ t ⟨ht0, ht1⟩ ↦ ?_⟩
  have hzU : z ∈ U := hδU (ball_subset_ball (half_le_self hδ.le) hzb)
  -- `z` lies in the closed supergraph, so `z + (t * s) • v` lies in the strict one
  have hz : g (kerProjAlong ℓ hv z) ≤ ℓ z :=
    ((closure_inter_eq_setOf_le hg hU hsub hsup).le ⟨hzc, hzU⟩).2
  rw [smul_smul]
  refine hsub ⟨hδU ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_right_comm]
    calc ‖z - x₀ + (t * s) • v‖ ≤ ‖z - x₀‖ + t * s * ‖v‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ < δ / 2 + δ / 2 := by
          refine add_lt_add_of_lt_of_le (by rwa [mem_ball, dist_eq_norm] at hzb) ?_
          rw [mul_assoc]
          exact (mul_le_of_le_one_left (by positivity) ht1.le).trans hsv.le
      _ = δ := add_halves δ
  · simp only [map_add, map_smul, hv, smul_eq_mul, mul_one, kerProjAlong_self, smul_zero,
      add_zero]
    nlinarith

/-- A domain with Lipschitz boundary satisfies the segment condition. -/
theorem HasLipschitzBoundary.hasSegmentCondition (h : HasLipschitzBoundary Ω) :
    HasSegmentCondition Ω :=
  HasGraphBoundary.hasSegmentCondition h

/-- A set with `C^k` boundary satisfies the segment condition. -/
theorem HasCkBoundary.hasSegmentCondition {k : ℕ∞} (h : HasCkBoundary k Ω) :
    HasSegmentCondition Ω :=
  HasGraphBoundary.hasSegmentCondition h

/-- **Convex sets satisfy the segment condition** when they have nonempty interior, since their
boundary is Lipschitz (`Convex.hasLipschitzBoundary`). -/
theorem _root_.Convex.hasSegmentCondition (hΩ : Convex ℝ Ω) (hne : (interior Ω).Nonempty) :
    HasSegmentCondition Ω :=
  (hΩ.hasLipschitzBoundary hne).hasSegmentCondition

/-- The segment condition is invariant under continuous affine equivalences. -/
theorem HasSegmentCondition.image_continuousAffineEquiv {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (f : E ≃ᴬ[ℝ] E') (h : HasSegmentCondition Ω) :
    HasSegmentCondition (f '' Ω) := by
  have hfr : frontier (f '' Ω) = f '' frontier Ω := (f.toHomeomorph.image_frontier Ω).symm
  have hcl : closure (f '' Ω) = f '' closure Ω := (f.toHomeomorph.image_closure Ω).symm
  intro x₀' hx₀'
  rw [hfr] at hx₀'
  obtain ⟨x₀, hx₀, rfl⟩ := hx₀'
  obtain ⟨U, hU, y, hy, hseg⟩ := h x₀ hx₀
  refine ⟨f '' U, f.toHomeomorph.isOpenMap.image_mem_nhds hU, f.linear y,
    (map_ne_zero_iff _ f.linear.injective).2 hy, ?_⟩
  rintro _ ⟨hzc, ⟨z, hzU, rfl⟩⟩ t ht
  rw [hcl] at hzc
  have hz : z ∈ closure Ω := f.injective.mem_set_image.1 hzc
  refine ⟨z + t • y, hseg z ⟨hz, hzU⟩ t ht, ?_⟩
  have := f.toAffineEquiv.map_vadd z (t • y)
  simp only [vadd_eq_add] at this
  rw [add_comm z]
  exact this.trans (by rw [map_smul, add_comm]; rfl)

end PDEResLib
