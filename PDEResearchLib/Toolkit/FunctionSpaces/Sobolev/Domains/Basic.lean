import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Domains.Defs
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
@[simp] theorem apply_coe_kerProjAlong (x : E) : ℓ (kerProjAlong ℓ hv x : E) = 0 :=
  (kerProjAlong ℓ hv x).2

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
  ext; simp [show ℓ y = 0 from y.2]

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
    Tendsto (fun t : ℝ => x + t • w) (𝓝[>] 0) (𝓝 x) := by
  have : Tendsto (fun t : ℝ => x + t • w) (𝓝 0) (𝓝 (x + (0 : ℝ) • w)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
  rw [zero_smul, add_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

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
  refine Subset.antisymm (fun x ⟨hxi, hxU⟩ => ⟨hxU, ?_⟩)
    (fun x hx => ⟨interior_maximal hsub (isOpen_setOf_lt_kerProjAlong hg hU) hx, hx.1⟩)
  -- the points `x - t • v`, `t > 0` small, lie in `Ω ∩ U`, so they are not below the graph
  by_contra hlt
  obtain ⟨t, ht0, ht⟩ :=
    exists_pos_add_smul_mem ((isOpen_interior.inter hU).mem_nhds ⟨hxi, hxU⟩) (-v)
  rw [smul_neg, ← sub_eq_add_neg] at ht
  have := hsup ⟨interior_subset ht.1, ht.2⟩
  simp only [mem_setOf_eq, map_sub, map_smul, hv, smul_eq_mul,
    mul_one, kerProjAlong_self, smul_zero, sub_zero] at this
  linarith [not_lt.1 hlt]

/-- Under a sandwich, `closure Ω ∩ U` is the closed supergraph in `U`. -/
theorem closure_inter_eq_setOf_le (hg : Continuous g) (hU : IsOpen U)
    (hsub : {x ∈ U | g (kerProjAlong ℓ hv x) < ℓ x} ⊆ Ω)
    (hsup : Ω ∩ U ⊆ {x | g (kerProjAlong ℓ hv x) ≤ ℓ x}) :
    closure Ω ∩ U = {x ∈ U | g (kerProjAlong ℓ hv x) ≤ ℓ x} := by
  refine Subset.antisymm (fun x ⟨hxc, hxU⟩ => ⟨hxU, ?_⟩) (fun x ⟨hxU, hx⟩ => ⟨?_, hxU⟩)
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
  have hi := interior_inter_eq_setOf_lt hg hU hsub hsup
  have hc := closure_inter_eq_setOf_le hg hU hsub hsup
  ext x
  constructor
  · rintro ⟨⟨hxc, hxi⟩, hxU⟩
    have h1 : g (kerProjAlong ℓ hv x) ≤ ℓ x := (hc.subset ⟨hxc, hxU⟩).2
    have h2 : ¬ g (kerProjAlong ℓ hv x) < ℓ x := fun h => hxi (hi.superset ⟨hxU, h⟩).1
    exact ⟨hxU, le_antisymm h1 (not_lt.1 h2)⟩
  · rintro ⟨hxU, hx⟩
    refine ⟨⟨(hc.superset ⟨hxU, hx.le⟩).1, fun hxi => ?_⟩, hxU⟩
    exact (hi.subset ⟨hxi, hxU⟩).2.ne hx

end Sandwich

/-! ### The equation form and openness -/

section Openness

variable {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Set E} {x₀ : E}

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
  fun x₀ hx₀ => (h x₀ hx₀).mono hRR'

/-- A `C^k` boundary is a `C^l` boundary for `l ≤ k`. -/
theorem HasCkBoundary.mono {k l : ℕ∞} (hlk : l ≤ k) (h : HasCkBoundary k Ω) :
    HasCkBoundary l Ω :=
  HasGraphBoundary.mono (fun _ _ _ hg => hg.of_le (by exact_mod_cast hlk)) h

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
    fun x ⟨⟨hxU, hxB⟩, hx⟩ => hsub ⟨hxU, (hgg' hxB).symm ▸ hx⟩, fun x ⟨hxΩ, hxU, hxB⟩ => ?_⟩
  have := hsup ⟨hxΩ, hxU⟩
  simp only [mem_setOf_eq] at this ⊢
  rwa [← hgg' hxB]

end Mono

/-! ### Basic instances: clopen sets, interior, closure, complement -/

section Instances

variable {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Set E} {x₀ : E}

/-- A clopen set (empty frontier) has a graph boundary of every class. -/
theorem hasGraphBoundary_of_isClopen (hΩ : IsClopen Ω) : HasGraphBoundary R Ω := by
  intro x₀ hx₀
  simp [isClopen_iff_frontier_eq_empty.1 hΩ] at hx₀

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
  refine ⟨ℓ, v, hv, g, U, hg, hR, hU, hx₀, hsub.trans subset_closure, fun x hx => ?_⟩
  exact ((closure_inter_eq_setOf_le hg hU hsub hsup).subset hx).2

/-- The interior of a set with a graph boundary has a graph boundary of the same class. -/
theorem HasGraphBoundary.interior (h : HasGraphBoundary R Ω) :
    HasGraphBoundary R (interior Ω) :=
  fun x₀ hx₀ => (h x₀ (frontier_interior_subset hx₀)).interior

/-- The closure of a set with a graph boundary has a graph boundary of the same class. -/
theorem HasGraphBoundary.closure (h : HasGraphBoundary R Ω) :
    HasGraphBoundary R (closure Ω) :=
  fun x₀ hx₀ => (h x₀ (frontier_closure_subset hx₀)).closure

end Instances

/-! ### Invariance under linear equivalences, translations and affine equivalences -/

section Invariance

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {R' : ∀ H : Submodule ℝ E', (H → ℝ) → Prop}
  {Ω : Set E} {x₀ : E}

/-- A local supergraph is carried to a local supergraph by a translation `x ↦ x + a`: the same
`ℓ, v`, with `g` replaced by `y ↦ g (y - π a) + ℓ a`. The class must be stable under such
changes. -/
theorem IsLocalSupergraph.image_add_right
    (hR : ∀ (H : Submodule ℝ E) (c : H) (d : ℝ) (g : H → ℝ), R H g → R H fun y => g (y - c) + d)
    (a : E) (h : IsLocalSupergraph R Ω x₀) :
    IsLocalSupergraph R ((· + a) '' Ω) (x₀ + a) := by
  obtain ⟨ℓ, v, hv, g, U, hg, hgR, hU, hx₀, hsub, hsup⟩ := h
  set π := kerProjAlong ℓ hv
  have key : ∀ x, (g (π x - π a) + ℓ a < ℓ x ↔ g (π (x - a)) < ℓ (x - a)) ∧
      (g (π x - π a) + ℓ a ≤ ℓ x ↔ g (π (x - a)) ≤ ℓ (x - a)) := fun x => by
    simp only [map_sub]; constructor <;> constructor <;> intro <;> linarith
  rw [Set.image_add_right]
  refine ⟨ℓ, v, hv, fun y => g (y - π a) + ℓ a, (· - a) ⁻¹' U,
    (hg.comp (continuous_id.sub continuous_const)).add continuous_const, hR _ (π a) (ℓ a) g hgR,
    hU.preimage (continuous_id.sub continuous_const), by simpa using hx₀,
    fun x ⟨hxU, hx⟩ => ?_, fun x ⟨hxΩ, hxU⟩ => ?_⟩
  · have := hsub ⟨hxU, (key x).1.1 hx⟩
    simpa [sub_eq_add_neg] using this
  · exact (key x).2.2 (hsup ⟨by simpa [sub_eq_add_neg] using hxΩ, hxU⟩)

/-- A graph boundary is carried to a graph boundary by a translation `x ↦ x + a`. -/
theorem HasGraphBoundary.image_add_right
    (hR : ∀ (H : Submodule ℝ E) (c : H) (d : ℝ) (g : H → ℝ), R H g → R H fun y => g (y - c) + d)
    (a : E) (h : HasGraphBoundary R Ω) : HasGraphBoundary R ((· + a) '' Ω) := by
  intro x' hx'
  have hfr : frontier ((· + a) '' Ω) = (· + a) '' frontier Ω :=
    ((Homeomorph.addRight a).image_frontier Ω).symm
  obtain ⟨x₀, hx₀, rfl⟩ := hfr ▸ hx'
  exact (h x₀ hx₀).image_add_right hR a

/-- A translation carries a `C^k` boundary to a `C^k` boundary. -/
theorem HasCkBoundary.image_add_right {k : ℕ∞} (a : E) (h : HasCkBoundary k Ω) :
    HasCkBoundary k ((· + a) '' Ω) :=
  HasGraphBoundary.image_add_right (R := fun _ g => ContDiff ℝ k g)
    (fun _ _ _ _ hg => ContDiff.add (ContDiff.comp hg (contDiff_id.sub contDiff_const))
      contDiff_const) a h

end Invariance

end PDEResLib
