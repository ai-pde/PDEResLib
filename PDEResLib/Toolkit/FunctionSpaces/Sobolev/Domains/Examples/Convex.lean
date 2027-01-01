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

/-- The lower boundary `y ↦ inf {t | (y, t) ∈ C}` of a convex set `C ⊆ F × ℝ` is convex on every
convex set over which the slices of `C` are nonempty and bounded below. -/
theorem convexOn_sInf_slice {F : Type*} [AddCommGroup F] [Module ℝ F] {C : Set (F × ℝ)}
    (hC : Convex ℝ C) {s : Set F} (hs : Convex ℝ s) (hne : ∀ y ∈ s, ∃ t, (y, t) ∈ C)
    (hbdd : ∀ y ∈ s, BddBelow {t | (y, t) ∈ C}) :
    ConvexOn ℝ s fun y ↦ sInf {t | (y, t) ∈ C} := by
  refine ⟨hs, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨t₁, ht₁, h₁⟩ := Real.lt_sInf_add_pos (s := {t | (y₁, t) ∈ C}) (hne y₁ hy₁) hε
  obtain ⟨t₂, ht₂, h₂⟩ := Real.lt_sInf_add_pos (s := {t | (y₂, t) ∈ C}) (hne y₂ hy₂) hε
  calc sInf {t | (a • y₁ + b • y₂, t) ∈ C} ≤ a * t₁ + b * t₂ :=
        csInf_le (hbdd _ (hs hy₁ hy₂ ha hb hab)) (hC ht₁ ht₂ ha hb hab)
    _ ≤ a * (sInf {t | (y₁, t) ∈ C} + ε) + b * (sInf {t | (y₂, t) ∈ C} + ε) := by gcongr
    _ = a • sInf {t | (y₁, t) ∈ C} + b • sInf {t | (y₂, t) ∈ C} + ε := by
        simp only [smul_eq_mul]
        linear_combination ε * hab

/-- **Supporting half-space with a transversal direction.** Let `Ω` be convex, `a ∈ interior Ω` and
`z ∉ interior Ω`. There are a functional `ℓ` with `ℓ z ≤ ℓ` on `Ω` and a positive multiple `v` of
`a - z` with `ℓ v = 1`. -/
theorem _root_.Convex.exists_supporting_functional (hΩ : Convex ℝ Ω) {a z : E}
    (ha : a ∈ interior Ω) (hz : z ∉ interior Ω) :
    ∃ (ℓ : E →L[ℝ] ℝ) (v : E) (c : ℝ), ℓ v = 1 ∧ 0 < c ∧ a = z + c • v ∧
      ∀ x ∈ Ω, ℓ z ≤ ℓ x := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hΩ.interior isOpen_interior hz
  have hc : 0 < f z - f a := sub_pos.2 (hf a ha)
  refine ⟨-f, (f z - f a)⁻¹ • (a - z), f z - f a, ?_, hc, ?_, fun x hx ↦ neg_le_neg ?_⟩
  · rw [map_smul, neg_apply, map_sub, neg_sub, smul_eq_mul, inv_mul_cancel₀ hc.ne']
  · rw [smul_inv_smul₀ hc.ne', add_sub_cancel]
  · have hcl : closure (interior Ω) ⊆ {x | f x ≤ f z} :=
      closure_minimal (fun x hx ↦ (hf x hx).le) (isClosed_le f.continuous continuous_const)
    rw [hΩ.closure_interior_eq_closure_of_nonempty_interior ⟨a, ha⟩] at hcl
    exact hcl (subset_closure hx)

/-- **Convex sets are local Lipschitz supergraphs.** A convex set with nonempty interior is a
local supergraph of a Lipschitz function at every point outside its interior; in particular at
every frontier point. The transversal direction `v` points from the point towards an interior
point. -/
theorem _root_.Convex.isLocalSupergraph_of_notMem_interior (hΩ : Convex ℝ Ω)
    (hne : (interior Ω).Nonempty) {z : E} (hz : z ∉ interior Ω) :
    IsLocalSupergraph (fun _ g ↦ ∃ L, LipschitzWith L g) Ω z := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior a ha
  obtain ⟨ℓ, v, c, hv, hc, hza, hℓΩ⟩ := hΩ.exists_supporting_functional ha hz
  set π := kerProjAlong ℓ hv with hπ_def
  have hπ : π z = π a := by rw [hza, kerProjAlong_add_smul]
  have hℓa : ℓ z < ℓ a := by
    rw [hza, map_add, map_smul, hv, smul_eq_mul, mul_one]
    exact lt_add_of_pos_right _ hc
  -- `Ω` in the coordinates `(y, t) ↦ y + t • v` of `ker ℓ × ℝ`, and its lower boundary `g`
  set C : Set (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × ℝ) := {p | (p.1 : E) + p.2 • v ∈ Ω} with hC_def
  have hC : Convex ℝ C := hΩ.linear_preimage
    ((LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)).subtype.coprod (LinearMap.toSpanSingleton ℝ E v))
  have hCx (x : E) : (π x, ℓ x) ∈ C ↔ x ∈ Ω := by
    rw [hC_def, mem_ofPred_eq, coe_kerProjAlong_add_smul]
  have hlow (y t) (h : (y, t) ∈ C) : ℓ z ≤ t := by
    have hy : ℓ (y : E) = 0 := y.property
    simpa [hy, hv] using hℓΩ _ h
  have hbdd (y) : BddBelow {t | (y, t) ∈ C} := ⟨ℓ z, hlow y⟩
  have hmemA (y) (hy : y ∈ ball (π a) ρ) : (y, ℓ a) ∈ C := by
    refine (interior_subset (hball (mem_ball.2 ?_)) : (y : E) + ℓ a • v ∈ Ω)
    calc dist ((y : E) + ℓ a • v) a = dist ((y : E) + ℓ a • v) (π a + ℓ a • v) := by
          rw [coe_kerProjAlong_add_smul]
      _ < ρ := by rwa [dist_add_right]
  -- `g` is convex and bounded on `B(π a, ρ)`, hence Lipschitz on the half ball
  have hLip := (convexOn_sInf_slice hC (convex_ball (π a) ρ) (fun y hy ↦ ⟨_, hmemA y hy⟩)
    fun y _ ↦ hbdd y).lipschitzOnWith_of_abs_le (M := max |ℓ z| |ℓ a|) (half_pos hρ) fun y hy ↦
      abs_le_max_abs_abs (le_csInf ⟨_, hmemA y hy⟩ (hlow y)) (csInf_le (hbdd y) (hmemA y hy))
  obtain ⟨G, hG, hGg⟩ := hLip.extend_real
  refine ⟨ℓ, v, hv, G, π ⁻¹' ball (π a) (ρ - ρ / 2) ∩ {x | ℓ x < ℓ a}, hG.continuous, ⟨_, hG⟩,
    (isOpen_ball.preimage π.continuous).inter (isOpen_lt ℓ.continuous continuous_const),
    ⟨by rw [mem_preimage, hπ]; exact mem_ball_self (by linarith), hℓa⟩, ?_, ?_⟩
  · -- the strict supergraph lies in `Ω`: slices are intervals containing `ℓ a`
    rintro x ⟨⟨hxB, hxa⟩, hx⟩
    rw [← hGg hxB] at hx
    have hxρ := hmemA _ (ball_subset_ball (sub_le_self ρ (half_pos hρ).le) hxB)
    obtain ⟨s, hs, hsx⟩ := exists_lt_of_csInf_lt (s := {t | (π x, t) ∈ C}) ⟨_, hxρ⟩ hx
    have hconv : Convex ℝ {t | (π x, t) ∈ C} := fun t₁ h₁ t₂ h₂ p q hp hq hpq ↦ by
      simpa [Convex.combo_self hpq] using hC h₁ h₂ hp hq hpq
    exact (hCx x).1 (hconv.ordConnected.out hs hxρ ⟨hsx.le, hxa.le⟩)
  · -- `Ω` lies in the closed supergraph: `ℓ x` belongs to the slice over `π x`
    rintro x ⟨hxΩ, hxB, -⟩
    rw [mem_ofPred_eq, ← hGg hxB]
    exact csInf_le (hbdd _) ((hCx x).2 hxΩ)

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
