import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Convex envelopes and their slope sets

For `g : ℝᵈ → ℝ` and a set `s`, the **convex envelope** `Γ = convexEnvelope s g` is the supremum
of the affine functions lying below `g` on `s`. The **slope set** `subdiff s Γ A` collects the
slopes `ξ` of affine functions supporting `Γ` (on `s`) at some point of `A`.

* `convexEnvelope_le`, `affine_le_convexEnvelope`, `convexOn_convexEnvelope` — basic properties;
* `ball_subset_subdiff_contact` — **slopes lemma**: if `g ≥ 0` on `s ∖ K`, `g` is continuous on the
  compact `K ⊆ s` and `g = −M < 0` somewhere, then every slope `|ξ| < M / diam s` supports `Γ` at a
  **contact point** `x ∈ K` (`Γ x = g x < 0`);
* `subdiff_ball_subset`, `volume_subdiff_ball_le` — **pinching bound**: if `Γ` lies within `h` of
  a supporting affine function at `x₀` on `B_{2r}(x₀)`, then all slopes of `Γ` on `B_r(x₀)` lie in
  `B̄_{h/r}(ξ₀)`, so their set has measure `≤ C (h/r)^d`.

These are the geometric half of the Alexandrov–Bakelman–Pucci estimate (Caffarelli–Cabré, Ch. 3;
Caffarelli–Silvestre 2009, §8); no convexity of `Γ` is needed for either.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

noncomputable section

namespace Geometry

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The **convex envelope** of `g` on `s`: the supremum of the affine functions below `g` on `s`. -/
def convexEnvelope (s : Set E) (g : E → ℝ) (x : E) : ℝ :=
  sSup {t | ∃ (ℓ : E →L[ℝ] ℝ) (c : ℝ), (∀ y ∈ s, ℓ y + c ≤ g y) ∧ t = ℓ x + c}

/-- The **slope set** of `Γ` on `A` (relative to `s`): slopes of affine functions that lie below
`Γ` on `s` and touch it at a point of `A`. -/
def subdiff (s : Set E) (Γ : E → ℝ) (A : Set E) : Set E :=
  {ξ | ∃ x ∈ A, ∀ y ∈ s, Γ x + ⟪ξ, y - x⟫ ≤ Γ y}

/-- At `x ∈ s`, the affine minorants of `g` on `s` are bounded above at `x` by `g x`. -/
theorem bddAbove_affineMinorants {s : Set E} {g : E → ℝ} {x : E} (hx : x ∈ s) :
    BddAbove {t | ∃ (ℓ : E →L[ℝ] ℝ) (c : ℝ), (∀ y ∈ s, ℓ y + c ≤ g y) ∧ t = ℓ x + c} :=
  ⟨g x, by rintro _ ⟨ℓ, c, hℓ, rfl⟩; exact hℓ x hx⟩

/-- If `g` is bounded below on `s`, it has a (constant) affine minorant on `s`. -/
theorem affineMinorants_nonempty {s : Set E} {g : E → ℝ} (hg : BddBelow (g '' s)) (x : E) :
    {t | ∃ (ℓ : E →L[ℝ] ℝ) (c : ℝ), (∀ y ∈ s, ℓ y + c ≤ g y) ∧ t = ℓ x + c}.Nonempty := by
  obtain ⟨b, hb⟩ := hg
  exact ⟨_, 0, b, fun y hy => by simpa using hb ⟨y, hy, rfl⟩, rfl⟩

/-- `Γ ≤ g` on `s` (for `g` bounded below on `s`). -/
theorem convexEnvelope_le {s : Set E} {g : E → ℝ} (hg : BddBelow (g '' s)) {x : E} (hx : x ∈ s) :
    convexEnvelope s g x ≤ g x := by
  exact csSup_le (affineMinorants_nonempty hg x) fun _ ⟨ℓ, c, hℓ, ht⟩ => ht ▸ hℓ x hx

/-- Every affine minorant of `g` on `s` lies below `Γ` on `s`. -/
theorem affine_le_convexEnvelope {s : Set E} {g : E → ℝ} (ℓ : E →L[ℝ] ℝ) (c : ℝ)
    (hℓ : ∀ y ∈ s, ℓ y + c ≤ g y) {x : E} (hx : x ∈ s) :
    ℓ x + c ≤ convexEnvelope s g x := by
  exact le_csSup (bddAbove_affineMinorants hx) ⟨ℓ, c, hℓ, rfl⟩

/-- `Γ` is convex on a convex `s` (for `g` bounded below on `s`). -/
theorem convexOn_convexEnvelope {s : Set E} (hs : Convex ℝ s) {g : E → ℝ}
    (hg : BddBelow (g '' s)) : ConvexOn ℝ s (convexEnvelope s g) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab => ?_⟩
  refine csSup_le (affineMinorants_nonempty hg _) ?_
  rintro _ ⟨ℓ, c, hℓ, rfl⟩
  have h1 := affine_le_convexEnvelope ℓ c hℓ hx
  have h2 := affine_le_convexEnvelope ℓ c hℓ hy
  calc ℓ (a • x + b • y) + c = a * (ℓ x + c) + b * (ℓ y + c) := by
        simp only [map_add, map_smul, smul_eq_mul]; linear_combination c * hab.symm
    _ ≤ a • convexEnvelope s g x + b • convexEnvelope s g y := by
        simp only [smul_eq_mul]; gcongr

/-- **Slopes lemma.** If `g ≥ 0` on `s ∖ K`, `g` is continuous on the compact `K ⊆ s`, `s` has
diameter `≤ D` and `g x₁ = −M < 0` at some `x₁ ∈ K`, then every slope `|ξ| < M / D` supports the
convex envelope at a contact point `x ∈ K` with `Γ x = g x < 0`. -/
theorem ball_subset_subdiff_contact {s K : Set E} (hK : IsCompact K) (hKs : K ⊆ s) {D : ℝ}
    (hD : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) {g : E → ℝ} (hg : ContinuousOn g K)
    (hg0 : ∀ y ∈ s \ K, 0 ≤ g y) {x₁ : E} (hx₁ : x₁ ∈ K) {M : ℝ}
    (hgx₁ : g x₁ = -M) :
    ball 0 (M / D) ⊆
      subdiff s (convexEnvelope s g) {x | x ∈ K ∧ convexEnvelope s g x = g x ∧ g x < 0} := by
  intro ξ hξ
  rw [mem_ball_zero_iff] at hξ
  have hD0 : 0 ≤ D := by simpa using hD x₁ (hKs hx₁) x₁ (hKs hx₁)
  rcases hD0.eq_or_lt with rfl | hDpos
  · simp at hξ; linarith [norm_nonneg ξ]
  have hξD : ‖ξ‖ * D < M := by rwa [lt_div_iff₀ hDpos] at hξ
  -- `|⟪ξ, y − x₁⟫| < M` on `s`
  have hinner : ∀ y ∈ s, |⟪ξ, y - x₁⟫| < M := fun y hy =>
    (abs_real_inner_le_norm _ _).trans_lt <| (mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using hD y hy x₁ (hKs hx₁)) (norm_nonneg ξ)).trans_lt hξD
  -- minimise `φ y = g y − ⟪ξ, y⟫` over `K`
  obtain ⟨z, hzK, hz⟩ := hK.exists_isMinOn ⟨x₁, hx₁⟩
    (hg.sub (continuous_const.inner continuous_id).continuousOn :
      ContinuousOn (fun y => g y - ⟪ξ, y⟫) K)
  replace hz : ∀ y ∈ K, g z - ⟪ξ, z⟫ ≤ g y - ⟪ξ, y⟫ := fun y hy => hz hy
  set m := g z - ⟪ξ, z⟫
  have hmx₁ : m ≤ -M - ⟪ξ, x₁⟫ := by simpa [hgx₁] using hz x₁ hx₁
  have hmin : ∀ y ∈ s, ⟪ξ, y⟫ + m ≤ g y := by
    intro y hy
    by_cases hyK : y ∈ K
    · linarith [hz y hyK]
    · have h0 := hg0 y ⟨hy, hyK⟩
      have h1 := (abs_lt.1 (hinner y hy)).2
      rw [inner_sub_right] at h1; linarith
  -- `g` is bounded below on `s`
  have hgb : BddBelow (g '' s) := by
    obtain ⟨b, hb⟩ := hK.bddBelow_image hg
    refine ⟨min b 0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    by_cases hyK : y ∈ K
    · exact (min_le_left _ _).trans (hb ⟨y, hyK, rfl⟩)
    · exact (min_le_right _ _).trans (hg0 y ⟨hy, hyK⟩)
  have hℓ : ∀ y ∈ s, innerSL ℝ ξ y + m ≤ g y := fun y hy => by
    simpa [innerSL_apply_apply] using hmin y hy
  have hΓz : convexEnvelope s g z = g z := le_antisymm (convexEnvelope_le hgb (hKs hzK))
    (by simpa [innerSL_apply_apply, m] using affine_le_convexEnvelope _ m hℓ (hKs hzK))
  refine ⟨z, ⟨hzK, hΓz, ?_⟩, fun y hy => ?_⟩
  · have h1 := (abs_lt.1 (hinner z (hKs hzK))).2
    rw [inner_sub_right] at h1; linarith
  · have := affine_le_convexEnvelope _ m hℓ hy
    simp only [innerSL_apply_apply] at this
    rw [hΓz, inner_sub_right]; linarith

/-- **Pinching bound.** If `ℓ(y) = Γ x₀ + ⟪ξ₀, y − x₀⟫` lies below `Γ` on `s ⊇ B_{2r}(x₀)` and
`Γ ≤ ℓ + h` on `B_{2r}(x₀)`, then every slope of `Γ` at a point of `B_r(x₀)` lies in
`B̄_{h/r}(ξ₀)`. -/
theorem subdiff_ball_subset {s : Set E} {Γ : E → ℝ} {x₀ ξ₀ : E} {r h : ℝ} (hr : 0 < r)
    (hs : ball x₀ (2 * r) ⊆ s) (hsupp : ∀ y ∈ s, Γ x₀ + ⟪ξ₀, y - x₀⟫ ≤ Γ y)
    (hpinch : ∀ y ∈ ball x₀ (2 * r), Γ y ≤ Γ x₀ + ⟪ξ₀, y - x₀⟫ + h) :
    subdiff s Γ (ball x₀ r) ⊆ closedBall ξ₀ (h / r) := by
  rintro ξ ⟨x, hx, hξ⟩
  rw [mem_ball] at hx
  have hx₀ : x₀ ∈ ball x₀ (2 * r) := mem_ball_self (by positivity)
  have hh : 0 ≤ h := by simpa using hpinch x₀ hx₀
  rw [mem_closedBall, dist_eq_norm, le_div_iff₀ hr]
  set v := ξ - ξ₀
  rcases eq_or_ne v 0 with hv | hv
  · simpa [hv] using hh
  -- test the slope inequality at `y = x + r e`, `e = v / ‖v‖`
  set e := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := norm_smul_inv_norm hv
  have hve : ⟪v, e⟫ = ‖v‖ := by
    simp only [e, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.2 hv]
  have hy : x + r • e ∈ ball x₀ (2 * r) := by
    rw [mem_ball]
    calc dist (x + r • e) x₀ ≤ dist (x + r • e) x + dist x x₀ := dist_triangle _ _ _
      _ < r + r := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, Real.norm_of_nonneg hr.le]
          linarith
      _ = 2 * r := by ring
  have h1 := hξ _ (hs hy)
  have h2 := hpinch _ hy
  have h3 := hsupp x (hs (ball_subset_ball (by linarith) (mem_ball.2 hx)))
  have key : r * ⟪v, e⟫ ≤ h := by
    simp only [v, inner_sub_left]
    rw [add_sub_cancel_left, show x + r • e - x₀ = (x - x₀) + r • e by abel] at *
    simp only [inner_add_right, inner_smul_right] at h1 h2
    linarith
  rwa [hve, mul_comm] at key

/-- **Pinching bound, measure form**: `|∂Γ(B_r(x₀))| ≤ |B_1| (h/r)^d`. -/
theorem volume_subdiff_ball_le {s : Set E} {Γ : E → ℝ} {x₀ ξ₀ : E} {r h : ℝ} (hr : 0 < r)
    (hs : ball x₀ (2 * r) ⊆ s) (hsupp : ∀ y ∈ s, Γ x₀ + ⟪ξ₀, y - x₀⟫ ≤ Γ y)
    (hpinch : ∀ y ∈ ball x₀ (2 * r), Γ y ≤ Γ x₀ + ⟪ξ₀, y - x₀⟫ + h) :
    volume (subdiff s Γ (ball x₀ r)) ≤
      ENNReal.ofReal ((h / r) ^ d) * volume (closedBall (0 : E) 1) := by
  have hh : 0 ≤ h := by simpa using hpinch x₀ (mem_ball_self (by positivity))
  calc volume (subdiff s Γ (ball x₀ r)) ≤ volume (closedBall ξ₀ (h / r)) :=
        measure_mono (subdiff_ball_subset hr hs hsupp hpinch)
    _ = _ := by
        rw [Measure.addHaar_closedBall' _ _ (by positivity), finrank_euclideanSpace_fin]

end Geometry
