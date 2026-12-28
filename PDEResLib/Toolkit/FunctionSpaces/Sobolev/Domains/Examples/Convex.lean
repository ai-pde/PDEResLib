import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Graph.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Convex sets have Lipschitz boundary

Every convex set `Ω` with nonempty interior in a real normed space `E` has Lipschitz boundary
(`Convex.hasLipschitzBoundary`). Neither boundedness, nor openness, nor finite dimension is
needed. In particular every open convex set has Lipschitz boundary
(`Convex.hasLipschitzBoundary_of_isOpen`), and so has every closed convex set with nonempty
interior.

## Proof

Let `z ∉ interior Ω` and let `B(a, ρ) ⊆ Ω`. Geometric Hahn–Banach separates `z` from the open
convex set `interior Ω` by a functional `f`; set `ℓ = -f` and let `v` be the multiple of `a - z`
with `ℓ v = 1`. Then `Ω` lies in the half-space `{ℓ z ≤ ℓ}`, and `v` points from `z` towards `a`.
Over `y ∈ ker ℓ`, the slice `{t | y + t • v ∈ Ω}` is an interval, bounded below by `ℓ z`; for
`y` near `π a` it contains `ℓ a`. Its infimum `g y` is a convex function of `y`, bounded on the
ball `B(π a, ρ)` of `ker ℓ`, hence Lipschitz on the half ball; extend it by McShane. On
`U = π⁻¹ B(π a, ρ / 2) ∩ {ℓ < ℓ a}` the set `Ω` is squeezed between the strict and the closed
supergraph of `g`. The neighbourhood `U` contains `z` because `π z = π a` and `ℓ z < ℓ a`.

## Main results

* `Convex.isLocalSupergraph_of_notMem_interior`: a convex set with nonempty interior is a local
  Lipschitz supergraph at every point outside its interior.
* `Convex.hasLipschitzBoundary`: convex sets with nonempty interior have Lipschitz boundary.
* `Convex.hasLipschitzBoundary_of_isOpen`: open convex sets have Lipschitz boundary.

The cone condition for convex sets is `Convex.hasConeCondition` in `Core/Domains/Cone.lean`.
-/

open Set Metric

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E}

/-- The slices of a convex set along a direction `v` are convex. -/
private theorem convex_setOf_add_smul_mem (hΩ : Convex ℝ Ω) (y v : E) :
    Convex ℝ {t : ℝ | y + t • v ∈ Ω} := by
  intro s hs t ht a b ha hb hab
  have h := hΩ hs ht ha hb hab
  obtain rfl : b = 1 - a := by linarith
  simp only [mem_ofPred_eq, smul_eq_mul] at h ⊢
  convert h using 1
  module

/-- **Convex sets are local Lipschitz supergraphs.** A convex set with nonempty interior is a
local supergraph of a Lipschitz function at every point outside its interior; in particular at
every frontier point. The transversal direction `v` points from the point towards an interior
point. -/
theorem _root_.Convex.isLocalSupergraph_of_notMem_interior (hΩ : Convex ℝ Ω)
    (hne : (interior Ω).Nonempty) {z : E} (hz : z ∉ interior Ω) :
    IsLocalSupergraph (fun _ g ↦ ∃ L, LipschitzWith L g) Ω z := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior a ha
  -- a functional separating `z` from `interior Ω`, hence `≤ f z` on `Ω`
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hΩ.interior isOpen_interior hz
  have hfΩ : ∀ x ∈ Ω, f x ≤ f z := by
    have hcl : closure (interior Ω) ⊆ {x | f x ≤ f z} :=
      closure_minimal (fun x hx ↦ (hf x hx).le) (isClosed_le f.continuous continuous_const)
    intro x hx
    rw [hΩ.closure_interior_eq_closure_of_nonempty_interior ⟨a, ha⟩] at hcl
    exact hcl (subset_closure hx)
  set c := f z - f a with hc_def
  have hc : 0 < c := sub_pos.2 (hf a ha)
  -- the graph data: `ℓ = -f` and `v ∥ a - z` with `ℓ v = 1`
  set ℓ : E →L[ℝ] ℝ := -f with hℓ_def
  set v : E := c⁻¹ • (a - z) with hv_def
  have hv : ℓ v = 1 := by
    simp only [hℓ_def, hv_def, neg_apply, map_smul, map_sub, smul_eq_mul]
    field_simp
    ring
  have hza : a = z + c • v := by
    rw [hv_def, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, add_sub_cancel]
  set π := kerProjAlong ℓ hv with hπ_def
  have hπ : π z = π a := by rw [hza, kerProjAlong_add_smul]
  have hℓΩ : ∀ x ∈ Ω, ℓ z ≤ ℓ x := fun x hx ↦ by
    simp only [hℓ_def, neg_apply, neg_le_neg_iff]
    exact hfΩ x hx
  have hℓa : ℓ z < ℓ a := by
    simp only [hℓ_def, neg_apply, neg_lt_neg_iff]
    exact hf a ha
  have hℓy : ∀ (y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) (t : ℝ), ℓ ((y : E) + t • v) = t := by
    intro y t
    have hy : ℓ (y : E) = 0 := y.property
    rw [map_add, map_smul, hy, hv, smul_eq_mul, mul_one, zero_add]
  -- the slices over `ker ℓ` and their infimum `g`
  set S : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → Set ℝ := fun y ↦ {t | (y : E) + t • v ∈ Ω}
  set g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ := fun y ↦ sInf (S y)
  have hbdd : ∀ y, BddBelow (S y) := fun y ↦ ⟨ℓ z, fun t ht ↦ hℓy y t ▸ hℓΩ _ ht⟩
  have hmemA : ∀ y, dist y (π a) < ρ → ℓ a ∈ S y := by
    intro y hy
    change (y : E) + ℓ a • v ∈ Ω
    refine interior_subset (hball ?_)
    rw [mem_ball, dist_eq_norm]
    have h := coe_kerProjAlong_add_smul ℓ hv a
    rw [Subtype.dist_eq, dist_eq_norm] at hy
    convert hy using 2
    rw [← hπ_def] at h
    rw [eq_sub_of_add_eq h]
    abel
  have hgA : ∀ y, dist y (π a) < ρ → ℓ z ≤ g y ∧ g y ≤ ℓ a := fun y hy ↦
    ⟨le_csInf ⟨_, hmemA y hy⟩ fun t ht ↦ hℓy y t ▸ hℓΩ _ ht, csInf_le (hbdd y) (hmemA y hy)⟩
  -- `g` is convex on `B(π a, ρ)`
  have hconv : ConvexOn ℝ (ball (π a) ρ) g := by
    refine ⟨convex_ball _ _, fun y₁ hy₁ y₂ hy₂ s t hs ht hst ↦
      le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    obtain ⟨t₁, ht₁, ht₁g⟩ :=
      exists_lt_of_csInf_lt ⟨_, hmemA y₁ hy₁⟩ (lt_add_of_pos_right (g y₁) hε)
    obtain ⟨t₂, ht₂, ht₂g⟩ :=
      exists_lt_of_csInf_lt ⟨_, hmemA y₂ hy₂⟩ (lt_add_of_pos_right (g y₂) hε)
    have hmem : s * t₁ + t * t₂ ∈ S (s • y₁ + t • y₂) := by
      have h := hΩ ht₁ ht₂ hs ht hst
      simp only [S, mem_ofPred_eq, Submodule.coe_add, Submodule.coe_smul] at h ⊢
      convert h using 1
      module
    have hle : g (s • y₁ + t • y₂) ≤ s * t₁ + t * t₂ := csInf_le (hbdd _) hmem
    have hε' : s * ε + t * ε = ε := by rw [← add_mul, hst, one_mul]
    simp only [smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left ht₁g.le hs, mul_le_mul_of_nonneg_left ht₂g.le ht]
  -- hence Lipschitz on the half ball; extend it by McShane
  have hLip := hconv.lipschitzOnWith_of_abs_le (M := |ℓ z| + |ℓ a|) (half_pos hρ) fun y hy ↦ by
    obtain ⟨h1, h2⟩ := hgA y hy
    have := abs_nonneg (ℓ z)
    have := abs_nonneg (ℓ a)
    exact abs_le.2 ⟨by linarith [neg_abs_le (ℓ z)], by linarith [le_abs_self (ℓ a)]⟩
  obtain ⟨G, hG, hGg⟩ := hLip.extend_real
  refine ⟨ℓ, v, hv, G, π ⁻¹' ball (π a) (ρ - ρ / 2) ∩ {x | ℓ x < ℓ a}, hG.continuous, ⟨_, hG⟩,
    (isOpen_ball.preimage π.continuous).inter (isOpen_lt ℓ.continuous continuous_const),
    ⟨by rw [mem_preimage, hπ]; exact mem_ball_self (by linarith), hℓa⟩, ?_, ?_⟩
  · -- the strict supergraph lies in `Ω`: slices are intervals containing `ℓ a`
    rintro x ⟨⟨hxB, hxa⟩, hx⟩
    rw [← hGg hxB] at hx
    have hxρ : dist (π x) (π a) < ρ := by
      have : dist (π x) (π a) < ρ - ρ / 2 := hxB
      linarith
    obtain ⟨s, hs, hsx⟩ := exists_lt_of_csInf_lt ⟨_, hmemA _ hxρ⟩ hx
    have hmem : ℓ x ∈ S (π x) := (convex_iff_ordConnected.1
      (convex_setOf_add_smul_mem hΩ _ v)).out hs (hmemA _ hxρ) ⟨hsx.le, hxa.le⟩
    simpa only [S, mem_ofPred_eq, hπ_def, coe_kerProjAlong_add_smul] using hmem
  · -- `Ω` lies in the closed supergraph: `ℓ x` belongs to the slice over `π x`
    rintro x ⟨hxΩ, hxB, -⟩
    simp only [mem_ofPred_eq]
    rw [← hGg hxB]
    refine csInf_le (hbdd _) ?_
    simpa only [S, mem_ofPred_eq, hπ_def, coe_kerProjAlong_add_smul] using hxΩ

/-- **Convex sets have Lipschitz boundary.** Every convex set with nonempty interior in a real
normed space has Lipschitz boundary; no boundedness, openness or finite dimension is needed. -/
theorem _root_.Convex.hasLipschitzBoundary (hΩ : Convex ℝ Ω) (hne : (interior Ω).Nonempty) :
    HasLipschitzBoundary Ω :=
  fun _ hz ↦ Convex.isLocalSupergraph_of_notMem_interior hΩ hne hz.2

/-- **Open convex sets have Lipschitz boundary.** -/
theorem _root_.Convex.hasLipschitzBoundary_of_isOpen (hΩ : Convex ℝ Ω) (ho : IsOpen Ω) :
    HasLipschitzBoundary Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · exact hasGraphBoundary_empty
  · exact Convex.hasLipschitzBoundary hΩ (ho.interior_eq.symm ▸ hne)

end PDEResLib
