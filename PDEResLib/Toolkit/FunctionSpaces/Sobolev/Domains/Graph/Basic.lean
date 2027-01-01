import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Graph.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.ContinuousAffineEquiv

/-!
# Basic API for graph, Lipschitz and `C^k` boundaries

This file collects the first consequences of the definitions in `Core/Domains/Defs.lean`.
Throughout, `π = kerProjAlong ℓ hv` is the projection onto `ker ℓ` along `v` (`ℓ v = 1`), and a
*sandwich* on an open set `U` is the pair of inclusions
`{x ∈ U | g (π x) < ℓ x} ⊆ Ω` and `Ω ∩ U ⊆ {x | g (π x) ≤ ℓ x}` from `IsLocalSupergraph`.

## Main results

* `coe_kerProjAlong`, `kerProjAlong_add_smul`, `kerProjAlong_coe`: the projection along `v`.
* `interior_inter_eq_setOf_lt`, `closure_inter_eq_setOf_le`, `frontier_inter_eq`: under a
  sandwich on `U` (with `g` continuous), `interior Ω ∩ U`, `closure Ω ∩ U` and `frontier Ω ∩ U`
  are the strict supergraph, the closed supergraph and the graph. No openness of `Ω` is needed.
* `inter_eq_setOf_lt_of_isOpen`, `isLocalSupergraph_iff_inter_eq_of_isOpen`: for open `Ω` the
  sandwich is the equation `Ω ∩ U = {x ∈ U | g (π x) < ℓ x}`.
* `isOpen_of_forall_frontier_inter_eq`, `HasGraphBoundary.isOpen_iff_inter_eq`: the equation form
  at every frontier point characterises openness.
* `HasGraphBoundary.mono`, `HasCkBoundary.mono`, `HasLipschitzBoundary.hasCkBoundary_zero`.
* `HasCkBoundary.hasLipschitzBoundary`: a `C^k` boundary with `1 ≤ k` is a Lipschitz boundary.
* `hasGraphBoundary_of_isClopen`, `hasGraphBoundary_univ`, `hasGraphBoundary_empty`,
  `HasGraphBoundary.interior`, `HasGraphBoundary.closure`, `HasGraphBoundary.compl`.
* `HasGraphBoundary.image_continuousLinearEquiv`, `HasGraphBoundary.image_add_right`,
  `HasGraphBoundary.image_continuousAffineEquiv`, and their Lipschitz and `C^k` versions.

## Implementation notes

The generic statements take the class `R` as a parameter, with an explicit closure hypothesis on
`R` (stability under composition with continuous linear maps between hyperplanes, translations,
or negation). The Lipschitz and `C^k` classes satisfy all of them; the specialised statements are
given for `HasLipschitzBoundary` and `HasCkBoundary`.
-/

open Set Filter Topology

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The projection along `v` -/

section KerProjAlong

variable (ℓ : E →L[ℝ] ℝ) {v : E} (hv : ℓ v = 1)

/-- The projection along `v` is `x ↦ x - ℓ x • v`. -/
@[simp] theorem coe_kerProjAlong (x : E) : (kerProjAlong ℓ hv x : E) = x - ℓ x • v := rfl

/-- `ℓ` vanishes on the image of the projection. -/
theorem apply_coe_kerProjAlong (x : E) : ℓ (kerProjAlong ℓ hv x : E) = 0 :=
  (kerProjAlong ℓ hv x).property

/-- The projection along `v` kills `v`. -/
@[simp] theorem kerProjAlong_self : kerProjAlong ℓ hv v = 0 := by ext; simp [hv]

/-- The projection along `v` is invariant under moving along `v`. -/
@[simp] theorem kerProjAlong_add_smul (x : E) (t : ℝ) :
    kerProjAlong ℓ hv (x + t • v) = kerProjAlong ℓ hv x := by
  simp

/-- The projection along `v` is invariant under moving along `v`. -/
@[simp] theorem kerProjAlong_sub_smul (x : E) (t : ℝ) :
    kerProjAlong ℓ hv (x - t • v) = kerProjAlong ℓ hv x := by
  rw [sub_eq_add_neg, ← neg_smul, kerProjAlong_add_smul]

/-- The projection along `v` is the identity on `ker ℓ`. -/
@[simp] theorem kerProjAlong_coe (y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) :
    kerProjAlong ℓ hv (y : E) = y := by
  ext; simp [show ℓ y = 0 from y.property]

/-- Every `x` splits as `π x + ℓ x • v`. -/
theorem coe_kerProjAlong_add_smul (x : E) : (kerProjAlong ℓ hv x : E) + ℓ x • v = x := by simp

end KerProjAlong

/-- The transversal direction is nonzero. -/
theorem ne_zero_of_apply_eq_one {ℓ : E →L[ℝ] ℝ} {v : E} (hv : ℓ v = 1) : v ≠ 0 := by
  rintro rfl; simp at hv

/-! ### Interior, closure and frontier inside a sandwich -/

section Sandwich

variable {Ω U : Set E} {ℓ : E →L[ℝ] ℝ} {v : E} {hv : ℓ v = 1}
  {g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ}

/-- The strict supergraph inside an open set is open. -/
theorem isOpen_setOf_lt_kerProjAlong (hg : Continuous g) (hU : IsOpen U) :
    IsOpen {x ∈ U | g (kerProjAlong ℓ hv x) < ℓ x} :=
  hU.inter (isOpen_lt (hg.comp (kerProjAlong ℓ hv).continuous) ℓ.continuous)

/-- The closed supergraph is closed. -/
theorem isClosed_setOf_le_kerProjAlong (hg : Continuous g) :
    IsClosed {x | g (kerProjAlong ℓ hv x) ≤ ℓ x} :=
  isClosed_le (hg.comp (kerProjAlong ℓ hv).continuous) ℓ.continuous

/-- Points `x + t • w` tend to `x` as `t → 0⁺`. -/
private theorem tendsto_add_smul_nhdsGT (x w : E) :
    Tendsto (fun t : ℝ ↦ x + t • w) (𝓝[>] 0) (𝓝 x) := by
  have : Tendsto (fun t : ℝ ↦ x + t • w) (𝓝 0) (𝓝 (x + (0 : ℝ) • w)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
  simpa using this.mono_left nhdsWithin_le_nhds

/-- `a t < ε` for all small `t > 0`, if `ε > 0`. -/
theorem eventually_nhdsGT_zero_mul_lt (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, a * t < ε :=
  (((continuous_const_mul a).tendsto' 0 0 (mul_zero a)).mono_left nhdsWithin_le_nhds
    ).eventually_lt_const hε

/-- A neighbourhood of `x` contains `x + t • w` for some `t > 0`. -/
private theorem exists_pos_add_smul_mem {W : Set E} {x : E} (hW : W ∈ 𝓝 x) (w : E) :
    ∃ t : ℝ, 0 < t ∧ x + t • w ∈ W := by
  obtain ⟨t, ht, ht0⟩ :=
    (((tendsto_add_smul_nhdsGT x w).eventually hW).and self_mem_nhdsWithin).exists
  exact ⟨t, ht0, ht⟩

/-- Under a sandwich, `interior Ω ∩ U` is the strict supergraph in `U`. -/
theorem interior_inter_eq_setOf_lt (hg : Continuous g) (hU : IsOpen U)
    (hsub : {x ∈ U | g (kerProjAlong ℓ hv x) < ℓ x} ⊆ Ω)
    (hsup : Ω ∩ U ⊆ {x | g (kerProjAlong ℓ hv x) ≤ ℓ x}) :
    interior Ω ∩ U = {x ∈ U | g (kerProjAlong ℓ hv x) < ℓ x} := by
  refine Subset.antisymm (fun x ⟨hxi, hxU⟩ ↦ ⟨hxU, ?_⟩)
    (fun x hx ↦ ⟨interior_maximal hsub (isOpen_setOf_lt_kerProjAlong hg hU) hx, hx.1⟩)
  -- the points `x - t • v`, `t > 0` small, lie in `Ω ∩ U`, so they are not below the graph
  by_contra hlt
  obtain ⟨t, ht0, ht⟩ :=
    exists_pos_add_smul_mem ((isOpen_interior.inter hU).mem_nhds ⟨hxi, hxU⟩) (-v)
  rw [smul_neg, ← sub_eq_add_neg] at ht
  have := hsup ⟨interior_subset ht.1, ht.2⟩
  simp only [mem_ofPred_eq, map_sub, map_smul, hv, smul_eq_mul,
    mul_one, kerProjAlong_self, smul_zero, sub_zero] at this
  linarith [not_lt.1 hlt]

/-- Under a sandwich, `closure Ω ∩ U` is the closed supergraph in `U`. -/
theorem closure_inter_eq_setOf_le (hg : Continuous g) (hU : IsOpen U)
    (hsub : {x ∈ U | g (kerProjAlong ℓ hv x) < ℓ x} ⊆ Ω)
    (hsup : Ω ∩ U ⊆ {x | g (kerProjAlong ℓ hv x) ≤ ℓ x}) :
    closure Ω ∩ U = {x ∈ U | g (kerProjAlong ℓ hv x) ≤ ℓ x} := by
  refine Subset.antisymm (fun x ⟨hxc, hxU⟩ ↦ ⟨hxU, ?_⟩) (fun x ⟨hxU, hx⟩ ↦ ⟨?_, hxU⟩)
  · have h1 : x ∈ closure (U ∩ Ω) := hU.inter_closure ⟨hxU, hxc⟩
    rw [inter_comm] at h1
    exact closure_minimal hsup (isClosed_setOf_le_kerProjAlong hg) h1
  · -- the points `x + t • v`, `t > 0` small, lie in the strict supergraph
    refine mem_closure_of_tendsto (tendsto_add_smul_nhdsGT x v) ?_
    filter_upwards [(tendsto_add_smul_nhdsGT x v).eventually (hU.mem_nhds hxU),
      self_mem_nhdsWithin] with t htU ht0
    refine hsub ⟨htU, ?_⟩
    simp only [map_add, map_smul, hv, smul_eq_mul, mul_one, kerProjAlong_self,
      smul_zero, add_zero]
    have ht0 : (0 : ℝ) < t := ht0
    linarith

/-- **Local frontier is the graph.** Under a sandwich on `U`, `frontier Ω ∩ U` is the graph
`{x ∈ U | g (π x) = ℓ x}`. -/
theorem frontier_inter_eq (hg : Continuous g) (hU : IsOpen U)
    (hsub : {x ∈ U | g (kerProjAlong ℓ hv x) < ℓ x} ⊆ Ω)
    (hsup : Ω ∩ U ⊆ {x | g (kerProjAlong ℓ hv x) ≤ ℓ x}) :
    frontier Ω ∩ U = {x ∈ U | g (kerProjAlong ℓ hv x) = ℓ x} := by
  ext x
  have hi := Set.ext_iff.1 (interior_inter_eq_setOf_lt hg hU hsub hsup) x
  have hc := Set.ext_iff.1 (closure_inter_eq_setOf_le hg hU hsub hsup) x
  simp only [frontier, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq, lt_iff_le_and_ne] at hi hc ⊢
  have := @le_of_eq ℝ _ (g (kerProjAlong ℓ hv x)) (ℓ x)
  tauto

/-- For open `Ω`, a sandwich on `U` is the equation `Ω ∩ U = {x ∈ U | g (π x) < ℓ x}`. -/
theorem inter_eq_setOf_lt_of_isOpen (hΩ : IsOpen Ω) (hg : Continuous g) (hU : IsOpen U)
    (hsub : {x ∈ U | g (kerProjAlong ℓ hv x) < ℓ x} ⊆ Ω)
    (hsup : Ω ∩ U ⊆ {x | g (kerProjAlong ℓ hv x) ≤ ℓ x}) :
    Ω ∩ U = {x ∈ U | g (kerProjAlong ℓ hv x) < ℓ x} := by
  rw [← interior_inter_eq_setOf_lt hg hU hsub hsup, hΩ.interior_eq]

end Sandwich

/-! ### The equation form and openness -/

section Openness

variable {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Set E} {x₀ : E}

/-- For open `Ω`, being a local supergraph is the equation form
`Ω ∩ U = {x ∈ U | g (π x) < ℓ x}`. -/
theorem isLocalSupergraph_iff_inter_eq_of_isOpen (hΩ : IsOpen Ω) :
    IsLocalSupergraph R Ω x₀ ↔
      ∃ (ℓ : E →L[ℝ] ℝ) (v : E) (hv : ℓ v = 1) (g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ)
        (U : Set E), Continuous g ∧ R _ g ∧ IsOpen U ∧ x₀ ∈ U ∧
          Ω ∩ U = {x ∈ U | g (kerProjAlong ℓ hv x) < ℓ x} := by
  constructor
  · rintro ⟨ℓ, v, hv, g, U, hg, hR, hU, hx₀, hsub, hsup⟩
    exact ⟨ℓ, v, hv, g, U, hg, hR, hU, hx₀, inter_eq_setOf_lt_of_isOpen hΩ hg hU hsub hsup⟩
  · rintro ⟨ℓ, v, hv, g, U, hg, hR, hU, hx₀, heq⟩
    refine ⟨ℓ, v, hv, g, U, hg, hR, hU, hx₀, fun x hx ↦ (heq.superset hx).1, fun x hx ↦ ?_⟩
    exact (heq.subset hx).2.le

/-- **Openness criterion.** If at every frontier point `Ω` is locally the strict supergraph of a
continuous function, `Ω ∩ U = {x ∈ U | g (π x) < ℓ x}`, then `Ω` is open. -/
theorem isOpen_of_forall_frontier_inter_eq
    (h : ∀ x₀ ∈ frontier Ω, ∃ (ℓ : E →L[ℝ] ℝ) (v : E) (hv : ℓ v = 1)
      (g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ) (U : Set E), Continuous g ∧ IsOpen U ∧ x₀ ∈ U ∧
        Ω ∩ U = {x ∈ U | g (kerProjAlong ℓ hv x) < ℓ x}) :
    IsOpen Ω := by
  refine interior_eq_iff_isOpen.1 (interior_subset.antisymm fun x hxΩ ↦ ?_)
  by_contra hxi
  obtain ⟨ℓ, v, hv, g, U, hg, hU, hxU, heq⟩ := h x ⟨subset_closure hxΩ, hxi⟩
  exact hxi (interior_maximal (heq.symm.subset.trans inter_subset_left)
    (isOpen_setOf_lt_kerProjAlong hg hU) (heq.subset ⟨hxΩ, hxU⟩))

/-- **Openness criterion.** A set with a graph boundary is open if and only if, at every frontier
point, it is locally the strict supergraph: `Ω ∩ U = {x ∈ U | g (π x) < ℓ x}`. -/
theorem HasGraphBoundary.isOpen_iff_inter_eq (h : HasGraphBoundary R Ω) :
    IsOpen Ω ↔ ∀ x₀ ∈ frontier Ω, ∃ (ℓ : E →L[ℝ] ℝ) (v : E) (hv : ℓ v = 1)
      (g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ) (U : Set E), Continuous g ∧ R _ g ∧ IsOpen U ∧
        x₀ ∈ U ∧ Ω ∩ U = {x ∈ U | g (kerProjAlong ℓ hv x) < ℓ x} := by
  refine ⟨fun hΩ x₀ hx₀ ↦ (isLocalSupergraph_iff_inter_eq_of_isOpen hΩ).1 (h x₀ hx₀),
    fun h' ↦ isOpen_of_forall_frontier_inter_eq fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨ℓ, v, hv, g, U, hg, -, hU, hx₀U, heq⟩ := h' x₀ hx₀
  exact ⟨ℓ, v, hv, g, U, hg, hU, hx₀U, heq⟩

end Openness

/-! ### Monotonicity in the class -/

section Mono

variable {R R' : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Set E} {x₀ : E}

/-- A local supergraph of class `R` is one of any larger class `R'`. -/
theorem IsLocalSupergraph.mono
    (hRR' : ∀ (H : Submodule ℝ E) (g : H → ℝ), Continuous g → R H g → R' H g)
    (h : IsLocalSupergraph R Ω x₀) : IsLocalSupergraph R' Ω x₀ := by
  obtain ⟨ℓ, v, hv, g, U, hg, hR, hrest⟩ := h
  exact ⟨ℓ, v, hv, g, U, hg, hRR' _ g hg hR, hrest⟩

/-- A graph boundary of class `R` is one of any larger class `R'`. -/
theorem HasGraphBoundary.mono
    (hRR' : ∀ (H : Submodule ℝ E) (g : H → ℝ), Continuous g → R H g → R' H g)
    (h : HasGraphBoundary R Ω) : HasGraphBoundary R' Ω :=
  fun x₀ hx₀ ↦ (h x₀ hx₀).mono hRR'

/-- A `C^k` boundary is a `C^l` boundary for `l ≤ k`. -/
theorem HasCkBoundary.mono {k l : ℕ∞} (hlk : l ≤ k) (h : HasCkBoundary k Ω) :
    HasCkBoundary l Ω :=
  HasGraphBoundary.mono (fun _ _ _ hg ↦ hg.of_le (by exact_mod_cast hlk)) h

/-- A Lipschitz boundary is a `C⁰` (continuous graph) boundary. -/
theorem HasLipschitzBoundary.hasCkBoundary_zero (h : HasLipschitzBoundary Ω) :
    HasCkBoundary 0 Ω :=
  HasGraphBoundary.mono (fun _ _ hg _ ↦ contDiff_zero.2 hg) h

/-- **A `C^k` boundary with `1 ≤ k` is a Lipschitz boundary.** The `C¹` graph function is
Lipschitz near the base point; extend it from a small ball by McShane's extension and shrink the
neighbourhood accordingly. -/
theorem HasCkBoundary.hasLipschitzBoundary {k : ℕ∞} (hk : 1 ≤ k)
    (h : HasCkBoundary k Ω) : HasLipschitzBoundary Ω := by
  intro x₀ hx₀
  obtain ⟨ℓ, v, hv, g, U, -, hgk, hU, hx₀U, hsub, hsup⟩ := h x₀ hx₀
  set π := kerProjAlong ℓ hv
  have hk' : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast hk
  obtain ⟨K, t, ht, hK⟩ := ((hgk.of_le hk').contDiffAt (x := π x₀)).exists_lipschitzOnWith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
  obtain ⟨g', hg', hgg'⟩ := (hK.mono hball).extend_real
  refine ⟨ℓ, v, hv, g', U ∩ π ⁻¹' Metric.ball (π x₀) ε, hg'.continuous, ⟨K, hg'⟩,
    hU.inter (Metric.isOpen_ball.preimage π.continuous), ⟨hx₀U, Metric.mem_ball_self hε⟩,
    fun x ⟨⟨hxU, hxB⟩, hx⟩ ↦ hsub ⟨hxU, (hgg' hxB).symm ▸ hx⟩, fun x ⟨hxΩ, hxU, hxB⟩ ↦ ?_⟩
  have := hsup ⟨hxΩ, hxU⟩
  simp only [mem_ofPred_eq] at this ⊢
  rwa [← hgg' hxB]

end Mono

/-! ### Basic instances: clopen sets, interior, closure, complement -/

section Instances

variable {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Set E} {x₀ : E}

/-- A clopen set (empty frontier) has a graph boundary of every class. -/
theorem hasGraphBoundary_of_isClopen (hΩ : IsClopen Ω) : HasGraphBoundary R Ω := by
  intro x₀ hx₀
  simp [isClopen_iff_frontier_eq_empty.1 hΩ] at hx₀

/-- The whole space has a graph boundary of every class. -/
theorem hasGraphBoundary_univ : HasGraphBoundary R (univ : Set E) :=
  hasGraphBoundary_of_isClopen isClopen_univ

/-- The empty set has a graph boundary of every class. -/
theorem hasGraphBoundary_empty : HasGraphBoundary R (∅ : Set E) :=
  hasGraphBoundary_of_isClopen isClopen_empty

/-- The interior of a local supergraph is a local supergraph, with the same data. -/
theorem IsLocalSupergraph.interior (h : IsLocalSupergraph R Ω x₀) :
    IsLocalSupergraph R (interior Ω) x₀ := by
  obtain ⟨ℓ, v, hv, g, U, hg, hR, hU, hx₀, hsub, hsup⟩ := h
  exact ⟨ℓ, v, hv, g, U, hg, hR, hU, hx₀,
    interior_maximal hsub (isOpen_setOf_lt_kerProjAlong hg hU),
    (inter_subset_inter_left _ interior_subset).trans hsup⟩

/-- The closure of a local supergraph is a local supergraph, with the same data. -/
theorem IsLocalSupergraph.closure (h : IsLocalSupergraph R Ω x₀) :
    IsLocalSupergraph R (closure Ω) x₀ := by
  obtain ⟨ℓ, v, hv, g, U, hg, hR, hU, hx₀, hsub, hsup⟩ := h
  refine ⟨ℓ, v, hv, g, U, hg, hR, hU, hx₀, hsub.trans subset_closure, fun x hx ↦ ?_⟩
  exact ((closure_inter_eq_setOf_le hg hU hsub hsup).subset hx).2

/-- The interior of a set with a graph boundary has a graph boundary of the same class. -/
theorem HasGraphBoundary.interior (h : HasGraphBoundary R Ω) :
    HasGraphBoundary R (interior Ω) :=
  fun x₀ hx₀ ↦ (h x₀ (frontier_interior_subset hx₀)).interior

/-- The closure of a set with a graph boundary has a graph boundary of the same class. -/
theorem HasGraphBoundary.closure (h : HasGraphBoundary R Ω) :
    HasGraphBoundary R (closure Ω) :=
  fun x₀ hx₀ ↦ (h x₀ (frontier_closure_subset hx₀)).closure

/-- The complement of a local supergraph is a local supergraph, for the reversed data
`(-ℓ, -v, -g)`, provided the class `R` is stable under `g ↦ -g ∘ φ` for continuous linear maps
`φ` between hyperplanes. -/
theorem IsLocalSupergraph.compl
    (hR : ∀ (H H' : Submodule ℝ E) (φ : H' →L[ℝ] H) (g : H → ℝ), R H g → R H' fun y ↦ -g (φ y))
    (h : IsLocalSupergraph R Ω x₀) : IsLocalSupergraph R Ωᶜ x₀ := by
  obtain ⟨ℓ, v, hv, g, U, hg, hgR, hU, hx₀, hsub, hsup⟩ := h
  have hv' : (-ℓ) (-v) = 1 := by simp [hv]
  set φ := (kerProjAlong ℓ hv).comp (LinearMap.ker ((-ℓ : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)).subtypeL
  have hφ : ∀ x, φ (kerProjAlong (-ℓ) hv' x) = kerProjAlong ℓ hv x := fun x ↦ by
    have : (kerProjAlong (-ℓ) hv' x : E) = x - ℓ x • v := by
      rw [coe_kerProjAlong, neg_apply, neg_smul_neg]
    simp only [φ, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, this,
      kerProjAlong_sub_smul]
  refine ⟨-ℓ, -v, hv', fun y ↦ -g (φ y), U, (hg.comp φ.continuous).neg, hR _ _ φ g hgR, hU, hx₀,
    fun x ⟨hxU, hx⟩ hxΩ ↦ ?_, fun x ⟨hxΩ, hxU⟩ ↦ ?_⟩
  · have := hsup ⟨hxΩ, hxU⟩
    simp only [hφ, neg_apply, neg_lt_neg_iff, mem_ofPred_eq] at hx this
    linarith
  · simp only [hφ, neg_apply, neg_le_neg_iff, mem_ofPred_eq]
    exact not_lt.1 fun hlt ↦ hxΩ (hsub ⟨hxU, hlt⟩)

/-- The complement of a set with a graph boundary has a graph boundary of the same class, provided
the class is stable under `g ↦ -g ∘ φ` for continuous linear maps `φ` between hyperplanes. -/
theorem HasGraphBoundary.compl
    (hR : ∀ (H H' : Submodule ℝ E) (φ : H' →L[ℝ] H) (g : H → ℝ), R H g → R H' fun y ↦ -g (φ y))
    (h : HasGraphBoundary R Ω) : HasGraphBoundary R Ωᶜ :=
  fun x₀ hx₀ ↦ (h x₀ (frontier_compl Ω ▸ hx₀)).compl hR

/-- The complement of a set with Lipschitz boundary has Lipschitz boundary. -/
theorem HasLipschitzBoundary.compl (h : HasLipschitzBoundary Ω) : HasLipschitzBoundary Ωᶜ :=
  HasGraphBoundary.compl (fun _ _ φ _ ⟨L, hL⟩ ↦ ⟨L * ‖φ‖₊, (hL.comp φ.lipschitzWith).neg⟩) h

/-- The complement of a set with `C^k` boundary has `C^k` boundary. -/
theorem HasCkBoundary.compl {k : ℕ∞} (h : HasCkBoundary k Ω) : HasCkBoundary k Ωᶜ :=
  HasGraphBoundary.compl (R := fun _ g ↦ ContDiff ℝ k g)
    (fun _ _ φ _ hg ↦ ContDiff.neg (ContDiff.comp hg φ.contDiff)) h

end Instances

/-! ### Invariance under linear equivalences, translations and affine equivalences -/

section Invariance

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {R' : ∀ H : Submodule ℝ E', (H → ℝ) → Prop}
  {Ω : Set E} {x₀ : E}

/-- A local supergraph is carried to a local supergraph by a continuous linear equivalence
`e : E ≃L[ℝ] E'`: pull back `ℓ` along `e.symm` and push `v` forward. The class must be stable
under composition with continuous linear maps between hyperplanes. -/
theorem IsLocalSupergraph.image_continuousLinearEquiv
    (hR : ∀ (H : Submodule ℝ E) (H' : Submodule ℝ E') (φ : H' →L[ℝ] H) (g : H → ℝ),
      R H g → R' H' fun y ↦ g (φ y))
    (e : E ≃L[ℝ] E') (h : IsLocalSupergraph R Ω x₀) : IsLocalSupergraph R' (e '' Ω) (e x₀) := by
  obtain ⟨ℓ, v, hv, g, U, hg, hgR, hU, hx₀, hsub, hsup⟩ := h
  set ℓ' : E' →L[ℝ] ℝ := ℓ.comp (e.symm : E' →L[ℝ] E)
  have hv' : ℓ' (e v) = 1 := by simp [ℓ', hv]
  set φ := (kerProjAlong ℓ hv).comp
    ((e.symm : E' →L[ℝ] E).comp (LinearMap.ker (ℓ' : E' →ₗ[ℝ] ℝ)).subtypeL)
  have hφ : ∀ x, φ (kerProjAlong ℓ' hv' x) = kerProjAlong ℓ hv (e.symm x) := fun x ↦ by
    have : e.symm (kerProjAlong ℓ' hv' x : E') = e.symm x - ℓ' x • v := by
      rw [coe_kerProjAlong, map_sub, map_smul, e.symm_apply_apply]
    simp only [φ, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ContinuousLinearEquiv.coe_coe, this, kerProjAlong_sub_smul]
  have hℓ' : ∀ x, ℓ' x = ℓ (e.symm x) := fun _ ↦ rfl
  rw [e.image_eq_preimage_symm]
  refine ⟨ℓ', e v, hv', fun y ↦ g (φ y), e.symm ⁻¹' U, hg.comp φ.continuous, hR _ _ φ g hgR,
    hU.preimage e.symm.continuous, by simpa using hx₀, fun x ⟨hxU, hx⟩ ↦ ?_,
    fun x ⟨hxΩ, hxU⟩ ↦ ?_⟩
  · simp only [hφ, hℓ'] at hx
    exact hsub ⟨hxU, hx⟩
  · simpa [mem_ofPred_eq, hφ, hℓ'] using hsup ⟨hxΩ, hxU⟩

/-- A graph boundary is carried to a graph boundary by a continuous linear equivalence. -/
theorem HasGraphBoundary.image_continuousLinearEquiv
    (hR : ∀ (H : Submodule ℝ E) (H' : Submodule ℝ E') (φ : H' →L[ℝ] H) (g : H → ℝ),
      R H g → R' H' fun y ↦ g (φ y))
    (e : E ≃L[ℝ] E') (h : HasGraphBoundary R Ω) : HasGraphBoundary R' (e '' Ω) := by
  intro x' hx'
  have hfr : frontier (e '' Ω) = e '' frontier Ω := (e.toHomeomorph.image_frontier Ω).symm
  obtain ⟨x₀, hx₀, rfl⟩ := hfr ▸ hx'
  exact (h x₀ hx₀).image_continuousLinearEquiv hR e

/-- A local supergraph is carried to a local supergraph by a translation `x ↦ x + a`: the same
`ℓ, v`, with `g` replaced by `y ↦ g (y - π a) + ℓ a`. The class must be stable under such
changes. -/
theorem IsLocalSupergraph.image_add_right
    (hR : ∀ (H : Submodule ℝ E) (c : H) (d : ℝ) (g : H → ℝ), R H g → R H fun y ↦ g (y - c) + d)
    (a : E) (h : IsLocalSupergraph R Ω x₀) :
    IsLocalSupergraph R ((· + a) '' Ω) (x₀ + a) := by
  obtain ⟨ℓ, v, hv, g, U, hg, hgR, hU, hx₀, hsub, hsup⟩ := h
  set π := kerProjAlong ℓ hv
  have key : ∀ x, (g (π x - π a) + ℓ a < ℓ x ↔ g (π (x - a)) < ℓ (x - a)) ∧
      (g (π x - π a) + ℓ a ≤ ℓ x ↔ g (π (x - a)) ≤ ℓ (x - a)) := fun x ↦ by
    simp only [map_sub]; constructor <;> constructor <;> intro <;> linarith
  refine ⟨ℓ, v, hv, fun y ↦ g (y - π a) + ℓ a, (· - a) ⁻¹' U,
    (hg.comp (continuous_id.sub continuous_const)).add continuous_const, hR _ (π a) (ℓ a) g hgR,
    hU.preimage (continuous_id.sub continuous_const), by simpa using hx₀,
    fun x ⟨hxU, hx⟩ ↦ ?_, fun x ⟨hxΩ, hxU⟩ ↦ ?_⟩
  · have := hsub ⟨hxU, (key x).1.1 hx⟩
    simpa [sub_eq_add_neg] using this
  · exact (key x).2.2 (hsup ⟨by simpa [sub_eq_add_neg] using hxΩ, hxU⟩)

/-- A graph boundary is carried to a graph boundary by a translation `x ↦ x + a`. -/
theorem HasGraphBoundary.image_add_right
    (hR : ∀ (H : Submodule ℝ E) (c : H) (d : ℝ) (g : H → ℝ), R H g → R H fun y ↦ g (y - c) + d)
    (a : E) (h : HasGraphBoundary R Ω) : HasGraphBoundary R ((· + a) '' Ω) := by
  intro x' hx'
  have hfr : frontier ((· + a) '' Ω) = (· + a) '' frontier Ω :=
    ((Homeomorph.addRight a).image_frontier Ω).symm
  obtain ⟨x₀, hx₀, rfl⟩ := hfr ▸ hx'
  exact (h x₀ hx₀).image_add_right hR a

/-- The linear part of a continuous affine equivalence, as a continuous linear equivalence. -/
private def linearPart (e : E ≃ᴬ[ℝ] E') : E ≃L[ℝ] E' :=
  { e.toAffineEquiv.linear with
    continuous_toFun := e.toContinuousAffineMap.contLinear.continuous
    continuous_invFun := e.symm.toContinuousAffineMap.contLinear.continuous }

/-- An affine equivalence is its linear part plus its value at `0`. -/
private theorem linearPart_add (e : E ≃ᴬ[ℝ] E') (x : E) : linearPart e x + e 0 = e x := by
  exact (congrFun (AffineMap.decomp (e.toAffineEquiv : E →ᵃ[ℝ] E')) x).symm

/-- A graph boundary is carried to a graph boundary by a continuous affine equivalence. The class
must be stable under composition with continuous linear maps between hyperplanes and under
translations with added constants. -/
theorem HasGraphBoundary.image_continuousAffineEquiv
    (hR : ∀ (H : Submodule ℝ E) (H' : Submodule ℝ E') (φ : H' →L[ℝ] H) (g : H → ℝ),
      R H g → R' H' fun y ↦ g (φ y))
    (hR' : ∀ (H : Submodule ℝ E') (c : H) (d : ℝ) (g : H → ℝ), R' H g →
      R' H fun y ↦ g (y - c) + d)
    (e : E ≃ᴬ[ℝ] E') (h : HasGraphBoundary R Ω) : HasGraphBoundary R' (e '' Ω) := by
  have : e '' Ω = (· + e 0) '' (linearPart e '' Ω) := by
    rw [image_image]; simp only [linearPart_add]
  simpa [this] using (h.image_continuousLinearEquiv hR _).image_add_right hR' _

/-- The Lipschitz class is stable under composition with continuous linear maps. -/
private theorem lipschitz_comp {H : Type*} {H' : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup H'] [NormedSpace ℝ H'] (φ : H' →L[ℝ] H) {g : H → ℝ}
    (hg : ∃ L, LipschitzWith L g) : ∃ L, LipschitzWith L fun y ↦ g (φ y) :=
  let ⟨L, hL⟩ := hg; ⟨L * ‖φ‖₊, hL.comp φ.lipschitzWith⟩

/-- The Lipschitz class is stable under translation and adding constants. -/
private theorem lipschitz_translate {H : Type*} [NormedAddCommGroup H] (c : H) (d : ℝ)
    {g : H → ℝ} (hg : ∃ L, LipschitzWith L g) : ∃ L, LipschitzWith L fun y ↦ g (y - c) + d := by
  obtain ⟨L, hL⟩ := hg
  refine ⟨L, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simpa [dist_eq_norm] using hL.dist_le_mul (x - c) (y - c)

/-- A continuous linear equivalence carries a Lipschitz boundary to a Lipschitz boundary. -/
theorem HasLipschitzBoundary.image_continuousLinearEquiv (e : E ≃L[ℝ] E')
    (h : HasLipschitzBoundary Ω) : HasLipschitzBoundary (e '' Ω) :=
  HasGraphBoundary.image_continuousLinearEquiv (fun _ _ φ _ hg ↦ lipschitz_comp φ hg) e h

/-- A continuous linear equivalence carries a `C^k` boundary to a `C^k` boundary. -/
theorem HasCkBoundary.image_continuousLinearEquiv {k : ℕ∞} (e : E ≃L[ℝ] E')
    (h : HasCkBoundary k Ω) : HasCkBoundary k (e '' Ω) :=
  HasGraphBoundary.image_continuousLinearEquiv (R := fun _ g ↦ ContDiff ℝ k g)
    (R' := fun _ g ↦ ContDiff ℝ k g) (fun _ _ φ _ hg ↦ ContDiff.comp hg φ.contDiff) e h

/-- A translation carries a Lipschitz boundary to a Lipschitz boundary. -/
theorem HasLipschitzBoundary.image_add_right (a : E) (h : HasLipschitzBoundary Ω) :
    HasLipschitzBoundary ((· + a) '' Ω) :=
  HasGraphBoundary.image_add_right (fun _ c d _ hg ↦ lipschitz_translate c d hg) a h

/-- A translation carries a `C^k` boundary to a `C^k` boundary. -/
theorem HasCkBoundary.image_add_right {k : ℕ∞} (a : E) (h : HasCkBoundary k Ω) :
    HasCkBoundary k ((· + a) '' Ω) :=
  HasGraphBoundary.image_add_right (R := fun _ g ↦ ContDiff ℝ k g)
    (fun _ _ _ _ hg ↦ ContDiff.add (ContDiff.comp hg (contDiff_id.sub contDiff_const))
      contDiff_const) a h

/-- A continuous affine equivalence carries a Lipschitz boundary to a Lipschitz boundary. -/
theorem HasLipschitzBoundary.image_continuousAffineEquiv (e : E ≃ᴬ[ℝ] E')
    (h : HasLipschitzBoundary Ω) : HasLipschitzBoundary (e '' Ω) :=
  HasGraphBoundary.image_continuousAffineEquiv (fun _ _ φ _ hg ↦ lipschitz_comp φ hg)
    (fun _ c d _ hg ↦ lipschitz_translate c d hg) e h

/-- A continuous affine equivalence carries a `C^k` boundary to a `C^k` boundary. -/
theorem HasCkBoundary.image_continuousAffineEquiv {k : ℕ∞} (e : E ≃ᴬ[ℝ] E')
    (h : HasCkBoundary k Ω) : HasCkBoundary k (e '' Ω) :=
  HasGraphBoundary.image_continuousAffineEquiv (R := fun _ g ↦ ContDiff ℝ k g)
    (R' := fun _ g ↦ ContDiff ℝ k g) (fun _ _ φ _ hg ↦ ContDiff.comp hg φ.contDiff)
    (fun _ _ _ _ hg ↦ ContDiff.add (ContDiff.comp hg (contDiff_id.sub contDiff_const))
      contDiff_const) e h

end Invariance

end PDEResLib
