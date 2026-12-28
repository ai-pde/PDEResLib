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
  rintro _ ⟨t, ht, w, hw, rfl⟩
  rw [mem_ball, dist_eq_norm] at hw
  set π := kerProjAlong c.ℓ c.hv with hπ_def
  set a := ‖c.v‖⁻¹ with ha_def
  set e := w - c.axis with he_def
  have ha : 0 < a := inv_pos.2 (norm_pos_iff.2 (ne_zero_of_apply_eq_one c.hv))
  have hP : 0 ≤ ‖π‖ := π.opNorm_nonneg
  have hL : (0 : ℝ) ≤ c.L := c.L.val_nonneg
  have hθ0 : 0 < θ := (norm_nonneg _).trans_lt hw
  have hH : 0 < H := ht.1.trans ht.2
  have hHθP : 0 ≤ H * θ * ‖π‖ := by positivity
  have hρr : ρ ≤ c.r := by linarith
  have hηh : η ≤ c.h := by nlinarith
  have hgx : c.g (π x) ≤ c.ℓ x := ((c.closure_inter_cylinder hρr hηh).subset ⟨hx, hxc⟩).2
  have hw' : w = c.axis + e := by rw [he_def, add_sub_cancel]
  have hπy : π (x + t • w) = π x + t • π e := by
    rw [hw', map_add, map_smul, map_add, c.kerProjAlong_axis, zero_add]
  have hℓy : c.ℓ (x + t • w) = c.ℓ x + t * (a + c.ℓ e) := by
    rw [hw', map_add, map_smul, map_add, c.apply_axis, smul_eq_mul]
  have hπe : ‖π e‖ ≤ ‖π‖ * θ := (π.le_opNorm e).trans (mul_le_mul_of_nonneg_left hw.le hP)
  have hℓe : |c.ℓ e| ≤ ‖c.ℓ‖ * θ := by
    rw [← Real.norm_eq_abs]
    exact (c.ℓ.le_opNorm e).trans (mul_le_mul_of_nonneg_left hw.le (norm_nonneg _))
  have hg : |c.g (π (x + t • w)) - c.g (π x)| ≤ c.L * (t * (‖π‖ * θ)) := by
    rw [← Real.dist_eq]
    refine (c.lipschitzWith_g.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [dist_eq_norm, hπy, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact mul_le_mul_of_nonneg_left hπe ht.1.le
  have htθ : t * (θ * (‖c.ℓ‖ + c.L * ‖π‖)) ≤ t * (a / 2) :=
    mul_le_mul_of_nonneg_left hθ ht.1.le
  have htℓ : |t * c.ℓ e| ≤ t * (‖c.ℓ‖ * θ) := by
    rw [abs_mul, abs_of_pos ht.1]
    exact mul_le_mul_of_nonneg_left hℓe ht.1.le
  have hxη := hxc.2
  rw [abs_lt] at hxη
  have h1 := abs_le.1 hg
  have h2 := abs_le.1 htℓ
  have hta : t * a ≤ H * a := mul_le_mul_of_nonneg_right ht.2.le ha.le
  -- the new point lies strictly above the graph, and inside the chart's cylinder
  have hlt : c.g (π (x + t • w)) < c.ℓ (x + t • w) := by
    rw [hℓy]
    nlinarith [mul_pos ht.1 ha]
  have hcyl : x + t • w ∈ c.cylinder c.r c.h := by
    refine ⟨?_, ?_⟩
    · have hxρ := hxc.1
      have : ‖π (x + t • w - c.center)‖ ≤ ‖π (x - c.center)‖ + t * (‖π‖ * θ) := by
        rw [show x + t • w - c.center = (x - c.center) + t • w by abel, map_add, map_smul]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, Real.norm_of_nonneg ht.1.le]
        refine mul_le_mul_of_nonneg_left ?_ ht.1.le
        rw [hw', map_add, c.kerProjAlong_axis, zero_add]
        exact hπe
      have : t * (‖π‖ * θ) ≤ H * θ * ‖π‖ := by
        rw [show H * θ * ‖π‖ = H * (‖π‖ * θ) by ring]
        exact mul_le_mul_of_nonneg_right ht.2.le (by positivity)
      change ‖π (x + t • w - c.center)‖ < c.r
      linarith
    · change |c.ℓ (x + t • w) - c.g (π (x + t • w))| < c.h
      rw [abs_lt, hℓy]
      constructor <;> nlinarith
  exact ⟨((c.interior_inter_cylinder le_rfl le_rfl).superset ⟨hcyl, hlt⟩).1, hcyl⟩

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
  have hc : ∀ i, ∃ H θ : ℝ, 0 < H ∧ 0 < θ ∧
      ∀ x ∈ closure Ω ∩ (A.chart i).cylinder (A.r / 2) (A.h / 2),
        finiteCone x (A.lipschitzChart i).axis H θ ⊆ interior Ω := fun i ↦ by
    have hr : (A.lipschitzChart i).r = A.r := A.chart_r i
    have hh : (A.lipschitzChart i).h = A.h := A.chart_h i
    obtain ⟨H, θ, hH, hθ, h⟩ := (A.lipschitzChart i).exists_finiteCone_subset
      (ρ := A.r / 2) (η := A.h / 2) (by rw [hr]; linarith [A.r_pos])
      (by rw [hh]; linarith [A.h_pos])
    exact ⟨H, θ, hH, hθ, fun x hx ↦ (h x hx).trans inter_subset_left⟩
  choose H θ hH hθ hcone using hc
  obtain ⟨H₀, hH₀, hH₀le⟩ := exists_pos_forall_le H hH
  obtain ⟨θ₀, hθ₀, hθ₀le⟩ := exists_pos_forall_le θ hθ
  obtain ⟨d₀, hd₀⟩ := exists_norm_eq E zero_le_one
  refine ⟨fun o ↦ o.elim (thickening (δ / 2) A.interiorPiece)
      fun i ↦ (A.chart i).cylinder (A.r / 2) (A.h / 2),
    fun o ↦ o.elim d₀ fun i ↦ (A.lipschitzChart i).axis, min H₀ (δ / 4), min θ₀ 1,
    lt_min hH₀ (by positivity), lt_min hθ₀ one_pos, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i)
    · exact isOpen_thickening
    · exact (A.chart i).isOpen_cylinder _ _
  · rintro (_ | i)
    · exact hd₀
    · exact (A.lipschitzChart i).norm_axis
  · intro x hx
    rcases A.closure_subset hx with hxK | hxc
    · exact mem_iUnion.2 ⟨none, self_subset_thickening (half_pos hδ) _ hxK⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hxc
      exact mem_iUnion.2 ⟨some i, hi⟩
  · rintro (_ | i) x ⟨hx, hxR⟩
    · -- a cone of height `≤ δ / 4` and aperture `≤ 1` lies in `ball x (δ / 2)`
      refine (finiteCone_subset_ball x d₀ _ _).trans fun y hy ↦ hδK ?_
      obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hxR
      refine thickening_subset_cthickening _ _ (mem_thickening_iff.2 ⟨z, hz, ?_⟩)
      rw [mem_ball, hd₀] at hy
      have h1 : min H₀ (δ / 4) * (1 + min θ₀ 1) ≤ δ / 4 * 2 :=
        mul_le_mul (min_le_right _ _) (by linarith [min_le_right θ₀ 1]) (by positivity)
          (by positivity)
      calc dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
        _ < δ := by linarith
    · exact (finiteCone_mono ((min_le_left _ _).trans (hH₀le i))
        ((min_le_left _ _).trans (hθ₀le i))).trans (hcone i x ⟨hx, hxR⟩)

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
