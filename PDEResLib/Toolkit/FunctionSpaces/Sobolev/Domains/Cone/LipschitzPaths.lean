import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Cone.LipschitzCone
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Shift paths and short paths in Lipschitz domains

Two close points `x, y` of a bounded set `Ω` with Lipschitz boundary are joined inside `Ω` by the
polygonal **shift path** `x → x + v → y + v → y`, where the shift `v` depends only on the piece of a
finite cover containing `x` and on the scale `ρ ≥ ‖x - y‖`, not on the pair `(x, y)`. This makes
the path usable under an integral over pairs: it is the geometric input of the embedding
`W^{1,p}(Ω) ⊂ W^{σ,p}(Ω)` on bounded Lipschitz domains (the near-diagonal estimate
`PDEResLib.lintegral_enorm_sub_rpow_le_of_shift_cover` in
`Sobolev/Fractional/Interpolation/NearPart.lean` takes exactly the three segment conditions proved
here).

Two routes are given.
* **Cones.** If `x` and `y` are vertices of finite cones with a common axis `d` inside `U`, the
  shift path with `v = s • d` lies in `U` as soon as `‖x - y‖ < s θ` and `s` is less than the
  height (`shiftPath_subset_of_finiteCone_subset`). With the finite cone cover of
  `HasLipschitzBoundary.exists_finiteCone_cover` and its Lebesgue number this gives the global
  shift cover.
* **Charts.** In a Lipschitz chart (graph `g` over `ker ℓ` along `v`, `ℓ v = 1`), moving along `v`
  by `s` raises the height `ℓ x - g (π x)` above the graph by exactly `s`, and the height is
  `(‖ℓ‖ + L ‖π‖)`-Lipschitz. So the shift path with shift `s • v` stays above the graph once
  `(‖ℓ‖ + L ‖π‖) ‖x - y‖ ≤ s` (`LipschitzChart.shiftPath_subset`). In orthonormal coordinates
  (`‖v‖ = ‖ℓ‖ = 1`, `‖π‖ ≤ 1`) the constant is at most `1 + L`, the constant of the old layer.

## Main results

* `shiftPath_subset_of_finiteCone_subset`: shift paths between vertices of cones with a common
  axis (basis-free, no Lipschitz structure).
* `LipschitzChart.segment_subset_of_lt`: a segment in a chart's cylinder whose endpoints lie above
  the graph by more than `L ‖π (b - a)‖` lies in `interior Ω`.
* `LipschitzChart.shiftPath_subset`: the shift path in a chart, explicit conditions;
  `LipschitzChart.exists_local_shiftPath`: uniform version near a point of the chart's cylinder;
  `LipschitzChart.exists_local_path`: short paths of length `≤ (1 + 2 (‖ℓ‖ + L ‖π‖) ‖v‖) ‖x - y‖`.
* `HasLipschitzBoundary.exists_shift_cover`: **the shift cover of a bounded set with Lipschitz
  boundary** (finitely many open pieces covering `closure Ω`, shift directions `d i`, `‖d i‖ ≤ 1`,
  a common factor `Λ` and a scale `r₀`).
* `HasLipschitzBoundary.exists_path_cover`: **short polygonal paths**: close points of `Ω` are
  joined inside `Ω` by a three-segment path of length `≤ Λ ‖x - y‖`.

## Implementation notes

* Openness of `Ω` is never assumed; the endpoints `x, y` lie in `Ω` and the rest of each path lies
  in `interior Ω` (cones) or above the graph (charts). Nor is `Nontrivial E` assumed: on the
  trivial space all statements are trivial (shift `0`).
* The ambient space is a real normed space; the global results need `ProperSpace E` (compactness
  of the frontier), as `HasLipschitzBoundary.nonempty_atlas` does.
* The old layer (`Sobolev/Domains/LipschitzChartPaths{,Shift}.lean`) works in `EN m` / `RN m` with
  sup-norm pieces and "below the graph", so that its shifts are `P - Λ ρ w`. Here `Ω` lies above
  the graph and the shifts point into `Ω`: `x + Λ ρ d`, with `d = -w`.
-/

open Set Metric Bornology
open scoped NNReal

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E}

/-! ### Shift paths from cones -/

/-- **Shift paths from cones.** If `x, y ∈ U` are the vertices of cones `finiteCone · d H θ ⊆ U`
with a common axis `d`, `0 < s < H` and `‖x - y‖ < s θ`, then the three segments of the path
`x → x + s • d → y + s • d → y` lie in `U`. -/
theorem shiftPath_subset_of_finiteCone_subset {U : Set E} {x y d : E} {H θ s : ℝ}
    (hx : x ∈ U) (hy : y ∈ U) (hxU : finiteCone x d H θ ⊆ U) (hyU : finiteCone y d H θ ⊆ U)
    (hs : s ∈ Ioo 0 H) (hxy : ‖x - y‖ < s * θ) :
    segment ℝ x (x + s • d) ⊆ U ∧ segment ℝ (x + s • d) (y + s • d) ⊆ U ∧
      segment ℝ y (y + s • d) ⊆ U := by
  have hθ : 0 < θ := pos_of_mul_pos_right ((norm_nonneg _).trans_lt hxy) hs.1.le
  have hd : ∀ z : E, z + s • d ∈ finiteCone z d H θ := fun z ↦
    add_smul_mem_finiteCone hs (mem_ball_self hθ)
  have hyx : y + s • d ∈ finiteCone x d H θ := by
    refine ⟨s, hs, d + s⁻¹ • (y - x), ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hs.1.le), norm_sub_rev, inv_mul_lt_iff₀ hs.1]
      exact hxy
    · rw [smul_add, smul_smul, mul_inv_cancel₀ hs.1.ne', one_smul]
      abel
  refine ⟨?_, ?_, ?_⟩
  · exact ((convex_insert_finiteCone x d H θ).segment_subset (mem_insert _ _)
      (mem_insert_of_mem _ (hd x))).trans (insert_subset hx hxU)
  · exact ((convex_insert_finiteCone x d H θ).segment_subset (mem_insert_of_mem _ (hd x))
      (mem_insert_of_mem _ hyx)).trans (insert_subset hx hxU)
  · exact ((convex_insert_finiteCone y d H θ).segment_subset (mem_insert _ _)
      (mem_insert_of_mem _ (hd y))).trans (insert_subset hy hyU)

/-! ### Shift paths in a Lipschitz chart -/

namespace LipschitzChart

variable (c : LipschitzChart Ω)

/-- The footprint `‖π (z - center)‖ < r` of a chart is convex. -/
private theorem convex_footprint :
    Convex ℝ {z | ‖kerProjAlong c.ℓ c.hv (z - c.center)‖ < c.r} := by
  simpa only [preimage, mem_ball, dist_eq_norm, map_sub, ContinuousLinearMap.coe_coe] using
    (convex_ball (kerProjAlong c.ℓ c.hv c.center) c.r).linear_preimage
      (kerProjAlong c.ℓ c.hv).toLinearMap

/-- The vertical segment `[x, x + s • v]` from a point `x ∈ Ω` of a subcylinder lies in `Ω`. -/
private theorem segment_add_smul_subset {η s : ℝ} (hη : η + s ≤ c.h) (hs : 0 ≤ s) {x : E}
    (hx : x ∈ Ω) (hxc : x ∈ c.cylinder c.r η)
    (hx0 : 0 ≤ c.ℓ x - c.g (kerProjAlong c.ℓ c.hv x)) :
    segment ℝ x (x + s • c.v) ⊆ Ω := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have e : a • x + b • (x + s • c.v) = x + (b * s) • c.v := by
    rw [smul_add, smul_smul, ← add_assoc, ← add_smul, hab, one_smul]
  rw [e]
  rcases (mul_nonneg hb hs).eq_or_lt with h | h
  · rw [← h, zero_smul, add_zero]
    exact hx
  have hbs : b * s ≤ s := mul_le_of_le_one_left hs (by linarith)
  have hxη := (abs_lt.1 hxc.2).2
  refine interior_subset (c.mem_interior_of_height ?_ ?_ ?_).1
  · rw [add_sub_right_comm, kerProjAlong_add_smul]
    exact hxc.1
  · rw [c.height_add_smul]
    linarith
  · rw [c.height_add_smul]
    linarith

/-- **Segments above a Lipschitz graph.** Let `a, b` lie in the footprint of a chart and let
`Δ = ‖π (b - a)‖`. If both endpoints lie above the graph value at `a` by more than `L Δ`, and
below the top of the cylinder by more than `L Δ`, then the segment `[a, b]` lies in
`interior Ω` and in the chart's cylinder. -/
theorem segment_subset_of_lt {a b : E} (ha : ‖kerProjAlong c.ℓ c.hv (a - c.center)‖ < c.r)
    (hb : ‖kerProjAlong c.ℓ c.hv (b - c.center)‖ < c.r)
    (h1a : c.g (kerProjAlong c.ℓ c.hv a) + c.L * ‖kerProjAlong c.ℓ c.hv (b - a)‖ < c.ℓ a)
    (h1b : c.g (kerProjAlong c.ℓ c.hv a) + c.L * ‖kerProjAlong c.ℓ c.hv (b - a)‖ < c.ℓ b)
    (h2a : c.ℓ a - c.g (kerProjAlong c.ℓ c.hv a) + c.L * ‖kerProjAlong c.ℓ c.hv (b - a)‖ < c.h)
    (h2b : c.ℓ b - c.g (kerProjAlong c.ℓ c.hv a) + c.L * ‖kerProjAlong c.ℓ c.hv (b - a)‖ < c.h) :
    segment ℝ a b ⊆ interior Ω ∩ c.cylinder c.r c.h := by
  intro z hz
  have hπz : ‖kerProjAlong c.ℓ c.hv z - kerProjAlong c.ℓ c.hv a‖ ≤
      ‖kerProjAlong c.ℓ c.hv (b - a)‖ := by
    rw [map_sub _ b]
    exact norm_sub_le_of_mem_segment
      ((image_segment ℝ (kerProjAlong c.ℓ c.hv).toLinearMap.toAffineMap a b).subset
        (mem_image_of_mem _ hz))
  obtain ⟨hg1, hg2⟩ := abs_le.1 <| (c.lipschitzWith_g.norm_sub_le _ _).trans
    (mul_le_mul_of_nonneg_left hπz c.L.2)
  have hℓz := ((convex_Ioo (c.g (kerProjAlong c.ℓ c.hv a) + c.L * ‖kerProjAlong c.ℓ c.hv (b - a)‖)
    (c.h + c.g (kerProjAlong c.ℓ c.hv a) - c.L * ‖kerProjAlong c.ℓ c.hv (b - a)‖)).linear_preimage
      c.ℓ.toLinearMap).segment_subset ⟨h1a, by change c.ℓ a < _; linarith⟩
        ⟨h1b, by change c.ℓ b < _; linarith⟩ hz
  obtain ⟨h1, h2⟩ : _ < c.ℓ z ∧ c.ℓ z < _ := hℓz
  exact c.mem_interior_of_height (c.convex_footprint.segment_subset ha hb hz) (by linarith)
    (by linarith)

/-- **Shift paths in a Lipschitz chart.** Let `x, y ∈ Ω` lie in the subcylinder of radius `r` and
height `η`, and let `(‖ℓ‖ + L ‖π‖) ‖x - y‖ ≤ s` with `η + 2 s ≤ h`. Then the three segments of the
path `x → x + s • v → y + s • v → y` lie in `Ω`. -/
theorem shiftPath_subset {η s : ℝ} (hη : η + 2 * s ≤ c.h) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hxc : x ∈ c.cylinder c.r η) (hyc : y ∈ c.cylinder c.r η)
    (hs : (‖c.ℓ‖ + c.L * ‖kerProjAlong c.ℓ c.hv‖) * ‖x - y‖ ≤ s) :
    segment ℝ x (x + s • c.v) ⊆ Ω ∧ segment ℝ (x + s • c.v) (y + s • c.v) ⊆ Ω ∧
      segment ℝ y (y + s • c.v) ⊆ Ω := by
  have hs0 : 0 ≤ s := hs.trans' (by have := c.L.2; positivity)
  have hηh : η ≤ c.h := by linarith
  have hx0 : 0 ≤ c.ℓ x - c.g (kerProjAlong c.ℓ c.hv x) :=
    sub_nonneg.2 (c.subset_supergraph_of_le le_rfl hηh ⟨hx, hxc⟩)
  have hy0 : 0 ≤ c.ℓ y - c.g (kerProjAlong c.ℓ c.hv y) :=
    sub_nonneg.2 (c.subset_supergraph_of_le le_rfl hηh ⟨hy, hyc⟩)
  have h := c.segment_add_smul_subset (by linarith) hs0 hx hxc hx0
  refine ⟨h, ?_, c.segment_add_smul_subset (by linarith) hs0 hy hyc hy0⟩
  rcases eq_or_ne x y with rfl | hxy
  · rw [segment_same]
    exact singleton_subset_iff.2 (h (right_mem_segment ℝ _ _))
  have hK : 0 < ‖c.ℓ‖ + c.L * ‖kerProjAlong c.ℓ c.hv‖ :=
    add_pos_of_pos_of_nonneg (norm_pos_iff.2 fun h ↦ by simpa [h] using c.hv)
      (mul_nonneg c.L.2 (ContinuousLinearMap.opNorm_nonneg _))
  have hs1 : 0 < s := (mul_pos hK (norm_pos_iff.2 (sub_ne_zero.2 hxy))).trans_le hs
  intro z hz
  -- the height of `z` is controlled from both endpoints
  have hsum := dist_add_dist_of_mem_segment hz
  have h1 := abs_le.1 (c.abs_height_sub_le z (x + s • c.v))
  have h2 := abs_le.1 (c.abs_height_sub_le z (y + s • c.v))
  rw [height_add_smul] at h1 h2
  rw [dist_comm, dist_add_right, dist_eq_norm, dist_eq_norm, dist_eq_norm] at hsum
  rw [← hsum, mul_add] at hs
  have h3 := mul_nonneg hK.le (norm_nonneg (z - (x + s • c.v)))
  have h4 := mul_nonneg hK.le (norm_nonneg (z - (y + s • c.v)))
  have hfoot (w : E) : kerProjAlong c.ℓ c.hv (w + s • c.v - c.center) =
      kerProjAlong c.ℓ c.hv (w - c.center) := by
    rw [add_sub_right_comm, kerProjAlong_add_smul]
  have hz' := c.convex_footprint.segment_subset ((congrArg norm (hfoot x)).trans_lt hxc.1)
    ((congrArg norm (hfoot y)).trans_lt hyc.1) hz
  exact interior_subset (c.mem_interior_of_height hz' (by linarith)
    (by linarith [(abs_lt.1 hxc.2).2])).1

/-- **Local shift paths.** Every point `x₀` of a chart's cylinder has a ball `ball x₀ τ` such that
for `s < τ`, `x ∈ Ω ∩ ball x₀ τ` and `y ∈ Ω` with `(‖ℓ‖ + L ‖π‖) ‖x - y‖ ≤ s`, the three segments
of the path `x → x + s • v → y + s • v → y` lie in `Ω`. The shift `s • v` depends only on `s`,
not on the pair `(x, y)`. -/
theorem exists_local_shiftPath {x₀ : E} (hx₀ : x₀ ∈ c.cylinder c.r c.h) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ s < τ, ∀ x ∈ Ω ∩ ball x₀ τ, ∀ y ∈ Ω,
      (‖c.ℓ‖ + c.L * ‖kerProjAlong c.ℓ c.hv‖) * ‖x - y‖ ≤ s →
      segment ℝ x (x + s • c.v) ⊆ Ω ∧ segment ℝ (x + s • c.v) (y + s • c.v) ⊆ Ω ∧
        segment ℝ y (y + s • c.v) ⊆ Ω := by
  set K := ‖c.ℓ‖ + c.L * ‖kerProjAlong c.ℓ c.hv‖ with hK_def
  have hℓ : c.ℓ ≠ 0 := fun h ↦ by simpa [h] using c.hv
  have hK : 0 < K := by positivity
  set η := (|c.ℓ x₀ - c.g (kerProjAlong c.ℓ c.hv x₀)| + c.h) / 2 with hη_def
  have h2 := hx₀.2
  have hηh : η < c.h := by rw [hη_def]; linarith
  have hx₀' : x₀ ∈ c.cylinder c.r η := ⟨hx₀.1, by rw [hη_def]; linarith⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (c.isOpen_cylinder c.r η) x₀ hx₀'
  set τ := min (ε / 2) (min (K * ε / 2) ((c.h - η) / 2)) with hτ_def
  have hτ1 : τ ≤ ε / 2 := min_le_left _ _
  have hτ2 : τ ≤ K * ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ3 : τ ≤ (c.h - η) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨τ, lt_min (by positivity) (lt_min (by positivity) (by linarith)),
    fun s hs x hx y hy hxy ↦ ?_⟩
  have hxy' : ‖x - y‖ < ε / 2 := by
    refine lt_of_mul_lt_mul_left ?_ hK.le
    linarith
  have hxx₀ : dist x x₀ < ε / 2 := (mem_ball.1 hx.2).trans_le hτ1
  have hxc : x ∈ c.cylinder c.r η := hball (mem_ball.2 (by linarith))
  have hyc : y ∈ c.cylinder c.r η := by
    refine hball (mem_ball.2 ?_)
    calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by rw [dist_eq_norm, norm_sub_rev]; gcongr
      _ = ε := add_halves ε
  exact c.shiftPath_subset (by linarith) hx.1 hy hxc hyc hxy

/-- **Local short paths.** Every point `x₀` of a chart's cylinder has a ball `ball x₀ τ` such that
any `x ∈ Ω ∩ ball x₀ τ` and `y ∈ Ω` with `dist x y < τ` are joined by a polygonal path
`x → x' → y' → y` inside `Ω` of length at most `(1 + 2 (‖ℓ‖ + L ‖π‖) ‖v‖) ‖x - y‖`. -/
theorem exists_local_path {x₀ : E} (hx₀ : x₀ ∈ c.cylinder c.r c.h) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ x ∈ Ω ∩ ball x₀ τ, ∀ y ∈ Ω, dist x y < τ →
      ∃ x' y' : E, segment ℝ x x' ⊆ Ω ∧ segment ℝ x' y' ⊆ Ω ∧ segment ℝ y' y ⊆ Ω ∧
        ‖x - x'‖ + ‖x' - y'‖ + ‖y' - y‖ ≤
          (1 + 2 * (‖c.ℓ‖ + c.L * ‖kerProjAlong c.ℓ c.hv‖) * ‖c.v‖) * ‖x - y‖ := by
  set K := ‖c.ℓ‖ + c.L * ‖kerProjAlong c.ℓ c.hv‖ with hK_def
  have hK : 0 ≤ K := by have := c.L.val_nonneg; positivity
  obtain ⟨τ, hτ, h⟩ := c.exists_local_shiftPath hx₀
  refine ⟨τ / (K + 1), by positivity, fun x hx y hy hxy ↦ ?_⟩
  have hτ' : τ / (K + 1) ≤ τ := div_le_self hτ.le (by linarith)
  set s := K * ‖x - y‖ with hs_def
  have hs0 : 0 ≤ s := by positivity
  have hs : s < τ := by
    rw [dist_eq_norm, lt_div_iff₀ (by linarith)] at hxy
    nlinarith [norm_nonneg (x - y)]
  obtain ⟨h1, h2, h3⟩ := h s hs x ⟨hx.1, ball_subset_ball hτ' hx.2⟩ y hy le_rfl
  refine ⟨x + s • c.v, y + s • c.v, h1, h2, by rw [segment_symm]; exact h3, le_of_eq ?_⟩
  rw [sub_add_cancel_left, norm_neg, add_sub_add_right_eq_sub, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hs0, hs_def]
  ring

end LipschitzChart

/-! ### Bounded sets with Lipschitz boundary -/

namespace HasLipschitzBoundary

variable [ProperSpace E]

/-- **Shift cover of a bounded set with Lipschitz boundary.** For bounded `Ω` with Lipschitz
boundary in a proper space (e.g. a finite-dimensional one) there are finitely many open pieces
`R i` covering `closure Ω`, directions `d i` with `‖d i‖ ≤ 1`, a factor `Λ ≥ 0` and a scale
`r₀ > 0` such that for `0 < ρ < r₀`, `x ∈ Ω ∩ R i` and `y ∈ Ω` with `‖x - y‖ ≤ ρ`, the three
segments of the path `x → x + Λ ρ d i → y + Λ ρ d i → y` lie in `Ω`. -/
theorem exists_shift_cover (hL : HasLipschitzBoundary Ω) (hb : IsBounded Ω) :
    ∃ (ι : Type) (_ : Fintype ι) (R : ι → Set E) (d : ι → E) (Λ r₀ : ℝ),
      0 < r₀ ∧ 0 ≤ Λ ∧ (∀ i, IsOpen (R i)) ∧ (∀ i, ‖d i‖ ≤ 1) ∧ closure Ω ⊆ ⋃ i, R i ∧
      ∀ i, ∀ ρ ∈ Ioo 0 r₀, ∀ x ∈ Ω ∩ R i, ∀ y ∈ Ω, ‖x - y‖ ≤ ρ →
        segment ℝ x (x + (Λ * ρ) • d i) ⊆ Ω ∧
        segment ℝ (x + (Λ * ρ) • d i) (y + (Λ * ρ) • d i) ⊆ Ω ∧
        segment ℝ y (y + (Λ * ρ) • d i) ⊆ Ω := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- the trivial space: every segment between points of `Ω` is a point of `Ω`
    have hpt : ∀ x ∈ Ω, ∀ a b : E, segment ℝ a b ⊆ Ω := fun x hx a b z _ ↦
      Subsingleton.elim x z ▸ hx
    exact ⟨Unit, inferInstance, fun _ ↦ univ, fun _ ↦ 0, 0, 1, one_pos, le_rfl,
      fun _ ↦ isOpen_univ, fun _ ↦ by simp, fun _ _ ↦ mem_iUnion.2 ⟨(), trivial⟩,
      fun _ _ _ x hx _ _ _ ↦ ⟨hpt x hx.1 _ _, hpt x hx.1 _ _, hpt x hx.1 _ _⟩⟩
  obtain ⟨ι, hι, R, d, H, θ, δ, hH, hθ, hδ, -, hd, -, hleb, hcone⟩ :=
    hL.exists_finiteCone_cover hb
  -- shrink the pieces so that `ρ`-neighbours of a point of a piece stay in the old piece
  refine ⟨ι, hι, fun i ↦ ⋃ z ∈ {z | ball z δ ⊆ R i}, ball z (δ / 2), d, 2 / θ,
    min (δ / 2) (H * θ / 2), lt_min (by positivity) (by positivity), by positivity,
    fun i ↦ isOpen_biUnion fun _ _ ↦ isOpen_ball, fun i ↦ (hd i).le, fun x hx ↦ ?_,
    fun i ρ hρ x hx y hy hxy ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hleb x hx
    exact mem_iUnion.2 ⟨i, mem_biUnion (x := x) hi (mem_ball_self (half_pos hδ))⟩
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hx.2
  have hρδ : ρ < δ / 2 := hρ.2.trans_le (min_le_left _ _)
  have hρH : ρ < H * θ / 2 := hρ.2.trans_le (min_le_right _ _)
  have hxR : x ∈ R i := hz (ball_subset_ball (half_le_self hδ.le) hxz)
  have hyR : y ∈ R i := hz <| mem_ball.2 <| by
    rw [← dist_eq_norm, dist_comm] at hxy
    linarith [dist_triangle y x z, mem_ball.1 hxz]
  refine shiftPath_subset_of_finiteCone_subset hx.1 hy
    ((hcone i x ⟨subset_closure hx.1, hxR⟩).trans interior_subset)
    ((hcone i y ⟨subset_closure hy, hyR⟩).trans interior_subset)
    ⟨mul_pos (div_pos two_pos hθ) hρ.1, ?_⟩ ?_
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hθ]
    linarith
  · rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hθ.ne']
    linarith [hρ.1]

/-- **Short paths in a bounded set with Lipschitz boundary.** There are `Λ ≥ 1` and `r₀ > 0` such
that any two points `x, y ∈ Ω` with `dist x y < r₀` are joined by a polygonal path
`x → x' → y' → y` inside `Ω` of length at most `Λ ‖x - y‖`. -/
theorem exists_path_cover (hL : HasLipschitzBoundary Ω) (hb : IsBounded Ω) :
    ∃ Λ r₀ : ℝ, 1 ≤ Λ ∧ 0 < r₀ ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y < r₀ →
      ∃ x' y' : E, segment ℝ x x' ⊆ Ω ∧ segment ℝ x' y' ⊆ Ω ∧ segment ℝ y' y ⊆ Ω ∧
        ‖x - x'‖ + ‖x' - y'‖ + ‖y' - y‖ ≤ Λ * ‖x - y‖ := by
  obtain ⟨ι, hι, R, d, Λ, r₀, hr₀, hΛ, -, hd, hcov, hpath⟩ := hL.exists_shift_cover hb
  refine ⟨1 + 2 * Λ, r₀, by linarith, hr₀, fun x hx y hy hxy ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · refine ⟨x, x, ?_, ?_, ?_, by simp⟩ <;>
      simpa only [segment_same, singleton_subset_iff] using hx
  set ρ := ‖x - y‖ with hρ_def
  have hρ : ρ ∈ Ioo 0 r₀ :=
    ⟨norm_pos_iff.2 (sub_ne_zero.2 hne), by rw [hρ_def, ← dist_eq_norm]; exact hxy⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (subset_closure hx))
  obtain ⟨h1, h2, h3⟩ := hpath i ρ hρ x ⟨hx, hi⟩ y hy le_rfl
  refine ⟨x + (Λ * ρ) • d i, y + (Λ * ρ) • d i, h1, h2, by rw [segment_symm]; exact h3, ?_⟩
  have hv : ‖(Λ * ρ) • d i‖ ≤ Λ * ρ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hd i)
  rw [sub_add_cancel_left, norm_neg, add_sub_add_right_eq_sub, add_sub_cancel_left, ← hρ_def]
  nlinarith

end HasLipschitzBoundary

end PDEResLib
