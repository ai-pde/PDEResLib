import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Atlas.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Cone.Basic

/-!
# Lipschitz boundaries satisfy the cone condition

In a Lipschitz chart the set lies above the graph of an `L`-Lipschitz function `g` over `ker ℓ`,
along the transversal direction `v` (`ℓ v = 1`). Moving from a point `x` with `g (π x) ≤ ℓ x`
along a direction `w` close to the unit axis `v / ‖v‖` raises `ℓ` at rate about `1 / ‖v‖` and
moves the graph value `g ∘ π` at rate at most `L ‖π‖ ‖w - v / ‖v‖‖`, so a finite cone with vertex
`x` around `v / ‖v‖` lies strictly above the graph, hence in `interior Ω`. Its height and
aperture depend only on `L`, `‖v‖`, `‖ℓ‖`, `‖π‖` and the room left in the chart's cylinder.
Covering `closure Ω` by the half-size cylinders of an atlas and a thickening of its compact
interior piece gives the cone condition for every bounded set with Lipschitz boundary.

## Main results

* `LipschitzChart.finiteCone_subset`: the local cone with explicit conditions on the height and
  the aperture; `LipschitzChart.exists_finiteCone_subset` (on a subcylinder) and
  `LipschitzChart.exists_local_cone` (near a point of the chart's cylinder): existence of
  uniform constants.
* `LipschitzAtlas.exists_cone_cover`, `LipschitzAtlas.exists_coneConditionOn`: an atlas gives
  a finite open cover of `closure Ω` by pieces with a fixed unit axis each, and the cone
  condition with vertices in `closure Ω` and cones in `interior Ω`.
* `HasLipschitzBoundary.exists_finiteCone_cover`: the same for every bounded set with
  Lipschitz boundary in a proper space, together with a Lebesgue number of the cover.
* `HasLipschitzBoundary.exists_coneConditionOn_closure`, `HasLipschitzBoundary.hasConeCondition`,
  `HasLipschitzBoundary.hasConeCondition_closure`, `HasLipschitzBoundary.hasConeCondition_interior`:
  **bounded sets with Lipschitz boundary satisfy the cone condition** (as do their closure and
  interior).
* `add_smul_mem_of_finiteCone_subset` and `HasLipschitzBoundary.exists_cone_cover`: the cone
  cover in the segment form of the old Sobolev layer,
  `x + t • k ∈ Ω` for `t ∈ [0, 1]`, `‖k - (Λ ρ) • d i‖ ≤ ρ`, `0 < ρ < r₀`, `x ∈ Ω ∩ R i`.

## Implementation notes

* Openness of `Ω` is never assumed: vertices may lie in `closure Ω`, and cones lie in
  `interior Ω`.
* The space must be nontrivial (unit axes exist); on the trivial space the bounded set
  `univ = {0}` has Lipschitz boundary but no cone.
* The old layer (`Sobolev/Domains/LipschitzChartCones*.lean`) uses "below the graph" in the sup
  norm of `RN m`; here the norm is that of `E`, and the axes point into `Ω`. The old statements
  are the segment form `HasLipschitzBoundary.exists_cone_cover` applied in `RN m`, with
  `w i = - d i` and a common `Λ`.
-/

open Set Filter Topology Metric Bornology
open scoped NNReal

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E}

/-! ### The local cone in a Lipschitz chart -/

namespace LipschitzChart

variable (c : LipschitzChart Ω)

/-- The unit axis `v / ‖v‖` of a chart, pointing into `Ω`. -/
noncomputable def axis : E := ‖c.v‖⁻¹ • c.v

/-- The norm of `c.axis` equals one. -/
theorem norm_axis : ‖c.axis‖ = 1 :=
  norm_smul_inv_norm (𝕜 := ℝ) (ne_zero_of_apply_eq_one c.hv)

/-- `kerProjAlong c.ℓ c.hv c.axis` vanishes. -/
theorem kerProjAlong_axis : kerProjAlong c.ℓ c.hv c.axis = 0 := by
  simp [axis, map_smul]

/-- `c.ℓ c.axis` equals `‖c.v‖⁻¹`. -/
theorem apply_axis : c.ℓ c.axis = ‖c.v‖⁻¹ := by
  simp [axis, c.hv]

/-- The height `ℓ x - g (π x)` above the graph is `(‖ℓ‖ + L ‖π‖)`-Lipschitz. -/
theorem abs_height_sub_le (x y : E) :
    |(c.ℓ x - c.g (kerProjAlong c.ℓ c.hv x)) - (c.ℓ y - c.g (kerProjAlong c.ℓ c.hv y))| ≤
      (‖c.ℓ‖ + c.L * ‖kerProjAlong c.ℓ c.hv‖) * ‖x - y‖ := by
  have h1 : |c.ℓ x - c.ℓ y| ≤ ‖c.ℓ‖ * ‖x - y‖ := map_sub c.ℓ x y ▸ c.ℓ.le_opNorm _
  have h2 := (c.lipschitzWith_g.norm_sub_le (kerProjAlong c.ℓ c.hv x)
    (kerProjAlong c.ℓ c.hv y)).trans (mul_le_mul_of_nonneg_left
      (map_sub (kerProjAlong c.ℓ c.hv) x y ▸ (kerProjAlong c.ℓ c.hv).le_opNorm _) c.L.2)
  rw [sub_sub_sub_comm, add_mul, mul_assoc]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Moving along `v` by `t` raises the height above the graph by `t`. -/
theorem height_add_smul (x : E) (t : ℝ) :
    c.ℓ (x + t • c.v) - c.g (kerProjAlong c.ℓ c.hv (x + t • c.v)) =
      c.ℓ x - c.g (kerProjAlong c.ℓ c.hv x) + t := by
  rw [kerProjAlong_add_smul, map_add, map_smul, c.hv, smul_eq_mul, mul_one]
  ring

/-- A point of the chart's footprint at height in `(0, h)` above the graph lies in `interior Ω`
and in the chart's cylinder. -/
theorem mem_interior_of_height {z : E} (hz : ‖kerProjAlong c.ℓ c.hv (z - c.center)‖ < c.r)
    (h0 : 0 < c.ℓ z - c.g (kerProjAlong c.ℓ c.hv z))
    (hh : c.ℓ z - c.g (kerProjAlong c.ℓ c.hv z) < c.h) : z ∈ interior Ω ∩ c.cylinder c.r c.h :=
  (c.interior_inter_cylinder le_rfl le_rfl).superset
    ⟨⟨hz, abs_lt.2 ⟨by linarith, hh⟩⟩, sub_pos.1 h0⟩

/-- **The local cone.** Let `x ∈ closure Ω` lie in the subcylinder of radius `ρ` and height `η`
of a Lipschitz chart. If the height `H` and the aperture `θ` satisfy
`ρ + H θ ‖π‖ ≤ r`, `η + 2 H / ‖v‖ ≤ h` and `θ (‖ℓ‖ + L ‖π‖) ≤ 1 / (2 ‖v‖)`, then the finite cone
with vertex `x`, axis `v / ‖v‖`, height `H` and aperture `θ` lies in `interior Ω` and in the
chart's cylinder. -/
theorem finiteCone_subset {ρ η H θ : ℝ}
    (hρ : ρ + H * θ * ‖kerProjAlong c.ℓ c.hv‖ ≤ c.r) (hη : η + 2 * H * ‖c.v‖⁻¹ ≤ c.h)
    (hθ : θ * (‖c.ℓ‖ + c.L * ‖kerProjAlong c.ℓ c.hv‖) ≤ ‖c.v‖⁻¹ / 2) {x : E}
    (hx : x ∈ closure Ω) (hxc : x ∈ c.cylinder ρ η) :
    finiteCone x c.axis H θ ⊆ interior Ω ∩ c.cylinder c.r c.h := by
  intro y hy
  obtain ⟨t, ht, hy⟩ := mem_finiteCone_iff_dist_lt.1 hy
  rw [dist_eq_norm] at hy
  have ha : 0 < ‖c.v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (ne_zero_of_apply_eq_one c.hv))
  have hθ0 : 0 < θ := pos_of_mul_pos_right ((norm_nonneg _).trans_lt hy) ht.1.le
  have htP : ‖kerProjAlong c.ℓ c.hv‖ * (t * θ) ≤ H * θ * ‖kerProjAlong c.ℓ c.hv‖ := by
    rw [mul_comm]
    gcongr
    exact ht.2.le
  have hta : t * ‖c.v‖⁻¹ ≤ H * ‖c.v‖⁻¹ := by gcongr; exact ht.2.le
  have hP := le_trans (by have := ht.1; positivity) htP
  have hta0 := mul_pos ht.1 ha
  have hx0 : c.g (kerProjAlong c.ℓ c.hv x) ≤ c.ℓ x :=
    ((c.closure_inter_cylinder (by linarith) (by linarith)).subset ⟨hx, hxc⟩).2
  -- the heights of `y` and of `x + t • axis` differ by at most `t / (2 ‖v‖)`
  have hyx := (c.abs_height_sub_le y (x + t • c.axis)).trans (calc
    _ ≤ (‖c.ℓ‖ + c.L * ‖kerProjAlong c.ℓ c.hv‖) * (t * θ) := by gcongr
    _ = t * (θ * (‖c.ℓ‖ + c.L * ‖kerProjAlong c.ℓ c.hv‖)) := by ring
    _ ≤ t * (‖c.v‖⁻¹ / 2) := by have := ht.1; gcongr)
  rw [axis, smul_smul, height_add_smul] at hyx
  obtain ⟨h1, h2⟩ := abs_le.1 hyx
  refine c.mem_interior_of_height ?_ (by linarith) (by linarith [(abs_lt.1 hxc.2).2])
  calc ‖kerProjAlong c.ℓ c.hv (y - c.center)‖
      = ‖kerProjAlong c.ℓ c.hv (x - c.center) + kerProjAlong c.ℓ c.hv (y - (x + t • c.axis))‖ := by
        simp only [map_sub, map_add, map_smul, c.kerProjAlong_axis]
        congr 1
        module
    _ < ρ + ‖kerProjAlong c.ℓ c.hv‖ * (t * θ) := (norm_add_le _ _).trans_lt
        (add_lt_add_of_lt_of_le hxc.1 ((ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)))
    _ ≤ c.r := by linarith

/-- **The local cone, uniform constants on a subcylinder.** For `ρ < r` and `η < h` there are a
height `H > 0` and an aperture `θ > 0` such that every `x ∈ closure Ω` in the subcylinder of
radius `ρ` and height `η` is the vertex of the cone `finiteCone x (v / ‖v‖) H θ`, which lies in
`interior Ω` and in the chart's cylinder. -/
theorem exists_finiteCone_subset {ρ η : ℝ} (hρ : ρ < c.r) (hη : η < c.h) :
    ∃ H θ : ℝ, 0 < H ∧ 0 < θ ∧ ∀ x ∈ closure Ω ∩ c.cylinder ρ η,
      finiteCone x c.axis H θ ⊆ interior Ω ∩ c.cylinder c.r c.h := by
  set P := ‖kerProjAlong c.ℓ c.hv‖ with hP_def
  set a := ‖c.v‖⁻¹ with ha_def
  set K := ‖c.ℓ‖ + c.L * P with hK_def
  have ha : 0 < a := inv_pos.2 (norm_pos_iff.2 (ne_zero_of_apply_eq_one c.hv))
  have hK : 0 ≤ K := by have := c.L.val_nonneg; positivity
  set θ := a / (2 * (K + 1)) with hθ_def
  have hθ : 0 < θ := by positivity
  have hθK : θ * (2 * (K + 1)) = a := div_mul_cancel₀ _ (by positivity)
  set H := min ((c.r - ρ) / (θ * P + 1)) ((c.h - η) / (2 * a)) with hH_def
  have hθP : 0 < θ * P + 1 := by positivity
  have hH : 0 < H := lt_min (div_pos (by linarith) hθP) (div_pos (by linarith) (by positivity))
  have hH1 : H * (θ * P + 1) ≤ c.r - ρ := (le_div_iff₀ hθP).1 (min_le_left _ _)
  have hH2 : H * (2 * a) ≤ c.h - η := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨H, θ, hH, hθ, fun x hx ↦ c.finiteCone_subset ?_ ?_ ?_ hx.1 hx.2⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- **The local cone near a point of a chart.** Every point `x₀` of the chart's cylinder has a
ball `ball x₀ τ` such that every `x ∈ closure Ω ∩ ball x₀ τ` is the vertex of the cone
`finiteCone x (v / ‖v‖) H θ ⊆ interior Ω`, with `τ, H, θ > 0` independent of `x`. -/
theorem exists_local_cone {x₀ : E} (hx₀ : x₀ ∈ c.cylinder c.r c.h) :
    ∃ τ H θ : ℝ, 0 < τ ∧ 0 < H ∧ 0 < θ ∧
      ∀ x ∈ closure Ω ∩ ball x₀ τ, finiteCone x c.axis H θ ⊆ interior Ω := by
  set ρ := (‖kerProjAlong c.ℓ c.hv (x₀ - c.center)‖ + c.r) / 2
  set η := (|c.ℓ x₀ - c.g (kerProjAlong c.ℓ c.hv x₀)| + c.h) / 2
  have h1 := hx₀.1
  have h2 := hx₀.2
  have hx₀' : x₀ ∈ c.cylinder ρ η := ⟨by simp only [ρ]; linarith, by simp only [η]; linarith⟩
  obtain ⟨τ, hτ, hball⟩ := Metric.isOpen_iff.1 (c.isOpen_cylinder ρ η) x₀ hx₀'
  obtain ⟨H, θ, hH, hθ, hcone⟩ :=
    c.exists_finiteCone_subset (ρ := ρ) (η := η) (by simp only [ρ]; linarith)
      (by simp only [η]; linarith)
  exact ⟨τ, H, θ, hτ, hH, hθ, fun x hx ↦
    (hcone x ⟨hx.1, hball hx.2⟩).trans inter_subset_left⟩

end LipschitzChart

/-! ### Cone covers from an atlas -/

namespace LipschitzAtlas

/-- **Cone cover from an atlas.** A Lipschitz atlas of `Ω` (in a nontrivial space) gives finitely
many open pieces `R i` covering `closure Ω`, a unit axis `d i` for each piece and common
`H, θ > 0` such that every `x ∈ closure Ω ∩ R i` is the vertex of the cone
`finiteCone x (d i) H θ ⊆ interior Ω`. The pieces are the half-size cylinders of the charts and
a thickening of the compact interior piece. -/
theorem exists_cone_cover [Nontrivial E] (A : LipschitzAtlas Ω) :
    ∃ (R : Option A.ι → Set E) (d : Option A.ι → E) (H θ : ℝ), 0 < H ∧ 0 < θ ∧
      (∀ i, IsOpen (R i)) ∧ (∀ i, ‖d i‖ = 1) ∧ closure Ω ⊆ ⋃ i, R i ∧
      ∀ i, ∀ x ∈ closure Ω ∩ R i, finiteCone x (d i) H θ ⊆ interior Ω := by
  -- the interior piece: a uniform ball around each of its points lies in `interior Ω`
  obtain ⟨δ, hδ, hδK⟩ := A.isCompact_interiorPiece.exists_cthickening_subset_open isOpen_interior
    A.interiorPiece_subset
  -- the charts: uniform cones on the half-size cylinders
  choose H θ hH hθ hcone using fun i ↦ (A.lipschitzChart i).exists_finiteCone_subset
    (ρ := A.r / 2) (η := A.h / 2) ((half_lt_self A.r_pos).trans_eq (A.chart_r i).symm)
    ((half_lt_self A.h_pos).trans_eq (A.chart_h i).symm)
  obtain ⟨H₀, hH₀, hH₀le⟩ := exists_pos_forall_le H hH
  obtain ⟨θ₀, hθ₀, hθ₀le⟩ := exists_pos_forall_le θ hθ
  obtain ⟨d₀, hd₀⟩ := exists_norm_eq E zero_le_one
  refine ⟨fun o ↦ o.elim (thickening (δ / 2) A.interiorPiece)
      fun i ↦ (A.chart i).cylinder (A.r / 2) (A.h / 2),
    fun o ↦ o.elim d₀ fun i ↦ (A.lipschitzChart i).axis, min H₀ (δ / 4), min θ₀ 1,
    lt_min hH₀ (by positivity), lt_min hθ₀ one_pos,
    Option.forall.2 ⟨isOpen_thickening, fun i ↦ (A.chart i).isOpen_cylinder _ _⟩,
    Option.forall.2 ⟨hd₀, fun i ↦ (A.lipschitzChart i).norm_axis⟩, fun x hx ↦ ?_,
    Option.forall.2 ⟨fun x hx ↦ ?_, fun i x hx ↦ ?_⟩⟩
  · rw [iUnion_option]
    exact (A.closure_subset hx).imp_left (self_subset_thickening (half_pos hδ) _ ·)
  · -- a cone of height `≤ δ / 4` and aperture `≤ 1` lies in `ball x (δ / 2)`
    refine (finiteCone_subset_ball x d₀ _ _).trans fun y hy ↦ hδK ?_
    obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hx.2
    refine thickening_subset_cthickening _ _ (mem_thickening_iff.2 ⟨z, hz, ?_⟩)
    have h1 : min H₀ (δ / 4) * (‖d₀‖ + min θ₀ 1) ≤ δ / 4 * (1 + 1) := by
      rw [hd₀]
      gcongr <;> exact min_le_right _ _
    linarith [dist_triangle y x z, mem_ball.1 hy]
  · exact (finiteCone_mono ((min_le_left _ _).trans (hH₀le i))
      ((min_le_left _ _).trans (hθ₀le i))).trans ((hcone i x hx).trans inter_subset_left)

/-- **The cone condition from an atlas.** A set with a Lipschitz atlas (in a nontrivial space)
satisfies the cone condition with vertices in `closure Ω` and cones in `interior Ω`. -/
theorem exists_coneConditionOn [Nontrivial E] (A : LipschitzAtlas Ω) :
    ∃ H θ : ℝ, 0 < H ∧ 0 < θ ∧ ConeConditionOn (interior Ω) (closure Ω) H θ := by
  obtain ⟨R, d, H, θ, hH, hθ, -, hd, hcov, hcone⟩ := A.exists_cone_cover
  refine ⟨H, θ, hH, hθ, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
  exact ⟨d i, hd i, hcone i x ⟨hx, hi⟩⟩

end LipschitzAtlas

/-! ### Bounded sets with Lipschitz boundary -/

namespace HasLipschitzBoundary

variable [ProperSpace E] [Nontrivial E]

/-- **Cone cover of a bounded set with Lipschitz boundary.** For bounded `Ω` with Lipschitz
boundary in a nontrivial proper space (e.g. a finite-dimensional one) there are finitely many
open pieces `R i` covering `closure Ω`, with a Lebesgue number `δ > 0` (every ball of radius `δ`
around a point of `closure Ω` lies in one piece), a unit axis `d i` for each piece and common
`H, θ > 0` such that every `x ∈ closure Ω ∩ R i` is the vertex of the cone
`finiteCone x (d i) H θ ⊆ interior Ω`. -/
theorem exists_finiteCone_cover (hL : HasLipschitzBoundary Ω) (hb : IsBounded Ω) :
    ∃ (ι : Type) (_ : Fintype ι) (R : ι → Set E) (d : ι → E) (H θ δ : ℝ),
      0 < H ∧ 0 < θ ∧ 0 < δ ∧ (∀ i, IsOpen (R i)) ∧ (∀ i, ‖d i‖ = 1) ∧
      closure Ω ⊆ ⋃ i, R i ∧ (∀ x ∈ closure Ω, ∃ i, ball x δ ⊆ R i) ∧
      ∀ i, ∀ x ∈ closure Ω ∩ R i, finiteCone x (d i) H θ ⊆ interior Ω := by
  obtain ⟨A⟩ := hL.nonempty_atlas hb
  obtain ⟨R, d, H, θ, hH, hθ, hR, hd, hcov, hcone⟩ := A.exists_cone_cover
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hb.isCompact_closure hR hcov
  exact ⟨Option A.ι, inferInstance, R, d, H, θ, δ, hH, hθ, hδ, hR, hd, hcov, hleb, hcone⟩

/-- **Bounded sets with Lipschitz boundary satisfy the cone condition**, in the strong form:
every point of `closure Ω` is the vertex of a cone of height `H` and aperture `θ` (uniform)
inside `interior Ω`. -/
theorem exists_coneConditionOn_closure (hL : HasLipschitzBoundary Ω) (hb : IsBounded Ω) :
    ∃ H θ : ℝ, 0 < H ∧ 0 < θ ∧ ConeConditionOn (interior Ω) (closure Ω) H θ :=
  (hL.nonempty_atlas hb).some.exists_coneConditionOn

/-- **Bounded sets with Lipschitz boundary satisfy the cone condition.** No openness is
assumed. -/
theorem hasConeCondition (hL : HasLipschitzBoundary Ω) (hb : IsBounded Ω) :
    HasConeCondition Ω := by
  obtain ⟨H, θ, hH, hθ, hc⟩ := hL.exists_coneConditionOn_closure hb
  exact ⟨H, θ, hH, hθ, hc.mono interior_subset subset_closure le_rfl le_rfl⟩

/-- The closure of a bounded set with Lipschitz boundary satisfies the cone condition. -/
theorem hasConeCondition_closure (hL : HasLipschitzBoundary Ω) (hb : IsBounded Ω) :
    HasConeCondition (closure Ω) := by
  obtain ⟨H, θ, hH, hθ, hc⟩ := hL.exists_coneConditionOn_closure hb
  exact ⟨H, θ, hH, hθ, hc.mono (interior_subset.trans subset_closure) subset_rfl le_rfl le_rfl⟩

/-- The interior of a bounded set with Lipschitz boundary satisfies the cone condition. -/
theorem hasConeCondition_interior (hL : HasLipschitzBoundary Ω) (hb : IsBounded Ω) :
    HasConeCondition (interior Ω) := by
  obtain ⟨H, θ, hH, hθ, hc⟩ := hL.exists_coneConditionOn_closure hb
  exact ⟨H, θ, hH, hθ, hc.mono subset_rfl (interior_subset.trans subset_closure) le_rfl le_rfl⟩

end HasLipschitzBoundary

/-! ### The segment form of the old Sobolev layer -/

/-- **Finite cones contain the old segment cones.** If `x ∈ U` and
`finiteCone x d H θ ⊆ U` with `θ > 0`, then for `0 < ρ < H θ / 2`, every `k` with
`‖k - (2 ρ / θ) • d‖ ≤ ρ` and every `t ∈ [0, 1]`, the point `x + t • k` lies in `U`. -/
theorem add_smul_mem_of_finiteCone_subset {U : Set E} {x d : E} {H θ ρ t : ℝ} {k : E}
    (hθ : 0 < θ) (hsub : finiteCone x d H θ ⊆ U) (hx : x ∈ U) (hρ : ρ ∈ Ioo 0 (H * θ / 2))
    (hk : k ∈ closedBall ((2 / θ * ρ) • d) ρ) (ht : t ∈ Icc (0 : ℝ) 1) : x + t • k ∈ U := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · simpa using hx
  set s := 2 / θ * ρ with hs_def
  have hs : 0 < s := by have := hρ.1; positivity
  have hsH : s < H := by
    rw [hs_def, div_mul_eq_mul_div, div_lt_iff₀ hθ]
    linarith [hρ.2]
  refine hsub ⟨t * s, ⟨mul_pos ht0 hs, ?_⟩, s⁻¹ • k, ?_, ?_⟩
  · calc t * s ≤ 1 * s := mul_le_mul_of_nonneg_right ht.2 hs.le
      _ < H := by rwa [one_mul]
  · rw [mem_closedBall, dist_eq_norm] at hk
    rw [mem_ball, dist_eq_norm, show s⁻¹ • k - d = s⁻¹ • (k - s • d) by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul], norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
    calc s⁻¹ * ‖k - s • d‖ ≤ s⁻¹ * ρ := mul_le_mul_of_nonneg_left hk (inv_nonneg.2 hs.le)
      _ = θ / 2 := by rw [hs_def]; field_simp [hρ.1.ne']
      _ < θ := half_lt_self hθ
  · rw [smul_smul, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]

/-- **Cone cover of a bounded set with Lipschitz boundary, segment form** (the form of the old
Sobolev layer, with `w i = - d i`). For bounded `Ω` with Lipschitz boundary in a nontrivial proper
space there are finitely many open pieces `R i` covering `closure Ω` with a Lebesgue number
`δ > 0`, unit vectors `d i` and constants `Λ ≥ 0`, `r₀ > 0` such that for `0 < ρ < r₀`,
`x ∈ Ω ∩ R i`, `‖k - (Λ ρ) • d i‖ ≤ ρ` and `t ∈ [0, 1]`, the point `x + t • k` lies in `Ω`. -/
theorem HasLipschitzBoundary.exists_cone_cover [ProperSpace E] [Nontrivial E]
    (hL : HasLipschitzBoundary Ω) (hb : IsBounded Ω) :
    ∃ (ι : Type) (_ : Fintype ι) (R : ι → Set E) (d : ι → E) (Λ r₀ δ : ℝ),
      0 < r₀ ∧ 0 < δ ∧ 0 ≤ Λ ∧ (∀ i, IsOpen (R i)) ∧ (∀ i, ‖d i‖ = 1) ∧
      closure Ω ⊆ ⋃ i, R i ∧ (∀ x ∈ closure Ω, ∃ i, ball x δ ⊆ R i) ∧
      ∀ i, ∀ ρ ∈ Ioo 0 r₀, ∀ x ∈ Ω ∩ R i, ∀ k ∈ closedBall ((Λ * ρ) • d i) ρ,
        ∀ t ∈ Icc (0 : ℝ) 1, x + t • k ∈ Ω := by
  obtain ⟨ι, hι, R, d, H, θ, δ, hH, hθ, hδ, hR, hd, hcov, hleb, hcone⟩ :=
    hL.exists_finiteCone_cover hb
  refine ⟨ι, hι, R, d, 2 / θ, H * θ / 2, δ, by positivity, hδ, by positivity, hR, hd, hcov,
    hleb, fun i ρ hρ x hx k hk t ht ↦ ?_⟩
  exact add_smul_mem_of_finiteCone_subset hθ
    ((hcone i x ⟨subset_closure hx.1, hx.2⟩).trans interior_subset) hx.1 hρ hk ht

end PDEResLib
