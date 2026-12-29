import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Atlas.Basic

/-!
# Bands above a graph and the band cover of a boundary layer

Let `E` be a real normed space, `ℓ : E →L[ℝ] ℝ` a functional with `ℓ v = 1`, `π = kerProjAlong ℓ hv`
the projection onto `ker ℓ` along `v`, and `g : ker ℓ → ℝ` a graph function. The **band** of radius
`ρ` around `z` between the heights `a < b` above the graph is

  `graphBand ℓ hv g z ρ a b = {x | π x ∈ ball (π z) ρ ∧ a < ℓ x - g (π x) < b}`.

For a cylinder chart of `Ω` the bands `c.band ρ 0 η` (`ρ ≤ r`, `η ≤ h`) lie in `Ω`, and for open
`Ω` they are the sets `Ω ∩ cylinder ρ η`. This file shows that the **boundary layer**
`Ω ∩ thickening δ (∂Ω)` (the points of `Ω` at distance `< δ` from `∂Ω`) lies in a finite union of
bands of depth `K δ`, with explicit `K` and range of `δ`.

## Main definitions

* `PDEResLib.graphBand ℓ hv g z ρ a b`, `GraphChart.band`: bands above a graph.
* `LipschitzChart.depthFactor`: `K = ‖ℓ‖ + L ‖π‖`; the height `ℓ x - g (π x)` is `K`-Lipschitz.
* `LipschitzAtlas.depthFactor`, `LipschitzAtlas.projNorm`, `LipschitzAtlas.layerWidth`: the
  maxima of `K` and `‖π‖` over the charts, and a width `δ₀ > 0` below which the cover works.

## Main results

* `abs_graphHeight_sub_le`, `ball_subset_graphBand`: a ball of radius `ε` around a point of a band
  lies in the band enlarged by `‖π‖ ε` in radius and `K ε` in height.
* `GraphChart.band_subset`, `GraphChart.inter_cylinder_eq_band`: bands of a chart lie in `Ω`.
* `LipschitzChart.mem_band_of_mem_frontier`, `LipschitzChart.exists_local_band`: the points of an
  open `Ω` within distance `δ` of a frontier point of the chart lie in the band of depth `K δ`.
* `LipschitzAtlas.inter_thickening_subset`, `HasLipschitzBoundary.exists_band_cover`: the band
  cover of the boundary layer, `Ω ∩ thickening δ (∂Ω) ⊆ ⋃ i, band_i r 0 (K δ)` for `δ ≤ δ₀`.
* `setOf_infDist_frontier_lt_subset`: for bounded `Ω` in a nontrivial space, the layer
  `{x ∈ Ω | infDist x ∂Ω < δ}` of the old layer is contained in `Ω ∩ thickening δ (∂Ω)`.

## Implementation notes

* Design: `Core/Domains/DESIGN.md`, wave D1C (band cover). The estimates on bands are in
  `Core/Traces/BoundaryLayer.lean` (wave D2E); this file stays geometric.
* The layer is `Ω ∩ thickening δ (frontier Ω)`, which is empty when `∂Ω` is empty; the old layer
  used `infDist`, which is `0` for an empty frontier.
* The old `BandData` (rigid motion, graph, radius, depth, margin) is a Lipschitz chart here: the
  margins of the old bands served the mollification inside the band, which the Core estimates
  replace by the Meyers–Serrin theorem on `Ω`.
-/

open Set Metric Bornology
open scoped NNReal

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Bands above a graph -/

section Band

variable (ℓ : E →L[ℝ] ℝ) {v : E} (hv : ℓ v = 1) (g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ)

/-- The **band** of radius `ρ` around `z` between the heights `a` and `b` above the graph of `g`
over `ker ℓ` along `v`: the points `x` with `π x ∈ ball (π z) ρ` and `a < ℓ x - g (π x) < b`,
`π = kerProjAlong ℓ hv`. -/
def graphBand (z : E) (ρ a b : ℝ) : Set E :=
  {x | kerProjAlong ℓ hv x ∈ ball (kerProjAlong ℓ hv z) ρ ∧
    ℓ x - g (kerProjAlong ℓ hv x) ∈ Ioo a b}

variable {ℓ hv g}

/-- Membership in the band `a < ℓ x - g < b` around a graph, over a ball of radius `ρ`. -/
theorem mem_graphBand {z x : E} {ρ a b : ℝ} :
    x ∈ graphBand ℓ hv g z ρ a b ↔ ‖kerProjAlong ℓ hv (x - z)‖ < ρ ∧
      a < ℓ x - g (kerProjAlong ℓ hv x) ∧ ℓ x - g (kerProjAlong ℓ hv x) < b := by
  simp only [graphBand, mem_ofPred_eq, mem_ball, dist_eq_norm, map_sub, mem_Ioo]

/-- A band of a continuous graph is open. -/
theorem isOpen_graphBand (hg : Continuous g) (z : E) (ρ a b : ℝ) :
    IsOpen (graphBand ℓ hv g z ρ a b) :=
  (isOpen_ball.preimage (kerProjAlong ℓ hv).continuous).inter
    (isOpen_Ioo.preimage (ℓ.continuous.sub (hg.comp (kerProjAlong ℓ hv).continuous)))

/-- Bands are monotone in the radius and the height interval. -/
theorem graphBand_mono {z : E} {ρ ρ' a a' b b' : ℝ} (hρ : ρ ≤ ρ') (ha : a' ≤ a) (hb : b ≤ b') :
    graphBand ℓ hv g z ρ a b ⊆ graphBand ℓ hv g z ρ' a' b' :=
  fun _ hx ↦ ⟨ball_subset_ball hρ hx.1, ha.trans_lt hx.2.1, hx.2.2.trans_le hb⟩

/-- A band between the heights `a ≥ -η` and `b ≤ η` lies in the cylinder of height `η`. -/
theorem graphBand_subset_graphCylinder {z : E} {ρ a b η : ℝ} (ha : -η ≤ a) (hb : b ≤ η) :
    graphBand ℓ hv g z ρ a b ⊆ graphCylinder ℓ hv g z ρ η := by
  intro x hx
  rw [mem_graphBand] at hx
  exact ⟨hx.1, abs_lt.2 ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩

/-- The cylinder of height `η` is the band between the heights `-η` and `η`. -/
theorem graphCylinder_eq_graphBand (z : E) (ρ η : ℝ) :
    graphCylinder ℓ hv g z ρ η = graphBand ℓ hv g z ρ (-η) η := by
  ext x
  rw [mem_graphBand, mem_graphCylinder, abs_lt]

/-- `ℓ` does not vanish when `ℓ v = 1`. -/
theorem norm_pos_of_apply_eq_one (hv : ℓ v = 1) : 0 < ‖ℓ‖ :=
  norm_pos_iff.2 fun h ↦ by simp [h] at hv

/-- The height `x ↦ ℓ x - g (π x)` above an `L`-Lipschitz graph is `(‖ℓ‖ + L ‖π‖)`-Lipschitz. -/
theorem abs_graphHeight_sub_le {L : ℝ≥0} (hg : LipschitzWith L g) (x y : E) :
    |(ℓ x - g (kerProjAlong ℓ hv x)) - (ℓ y - g (kerProjAlong ℓ hv y))| ≤
      (‖ℓ‖ + L * ‖kerProjAlong ℓ hv‖) * ‖x - y‖ := by
  have h1 : |ℓ x - ℓ y| ≤ ‖ℓ‖ * ‖x - y‖ := by
    rw [← map_sub, ← Real.norm_eq_abs]
    exact ℓ.le_opNorm _
  have h2 : |g (kerProjAlong ℓ hv x) - g (kerProjAlong ℓ hv y)| ≤
      L * (‖kerProjAlong ℓ hv‖ * ‖x - y‖) := by
    rw [← Real.dist_eq]
    refine (hg.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ L.val_nonneg)
    rw [dist_eq_norm, ← map_sub]
    exact (kerProjAlong ℓ hv).le_opNorm _
  calc |(ℓ x - g (kerProjAlong ℓ hv x)) - (ℓ y - g (kerProjAlong ℓ hv y))|
      = |(ℓ x - ℓ y) - (g (kerProjAlong ℓ hv x) - g (kerProjAlong ℓ hv y))| := by ring_nf
    _ ≤ |ℓ x - ℓ y| + |g (kerProjAlong ℓ hv x) - g (kerProjAlong ℓ hv y)| := abs_sub _ _
    _ ≤ _ := by nlinarith

/-- `‖π (x - z)‖ ≤ ‖π (y - z)‖ + ‖π‖ ‖x - y‖`. -/
theorem norm_kerProjAlong_sub_le (x y z : E) :
    ‖kerProjAlong ℓ hv (x - z)‖ ≤ ‖kerProjAlong ℓ hv (y - z)‖ + ‖kerProjAlong ℓ hv‖ * ‖x - y‖ :=
  calc ‖kerProjAlong ℓ hv (x - z)‖ = ‖kerProjAlong ℓ hv (y - z) + kerProjAlong ℓ hv (x - y)‖ := by
        rw [← map_add, sub_add_sub_cancel']
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl ((kerProjAlong ℓ hv).le_opNorm _))

/-- **Neighbourhoods of a band.** For an `L`-Lipschitz graph, the ball of radius `ε` around a point
of the band `graphBand z ρ a b` lies in the band of radius `ρ + ‖π‖ ε` between the heights
`a - K ε` and `b + K ε`, `K = ‖ℓ‖ + L ‖π‖`. -/
theorem ball_subset_graphBand {L : ℝ≥0} (hg : LipschitzWith L g) {z y : E} {ρ a b ε : ℝ}
    (hy : y ∈ graphBand ℓ hv g z ρ a b) :
    ball y ε ⊆ graphBand ℓ hv g z (ρ + ‖kerProjAlong ℓ hv‖ * ε)
      (a - (‖ℓ‖ + L * ‖kerProjAlong ℓ hv‖) * ε) (b + (‖ℓ‖ + L * ‖kerProjAlong ℓ hv‖) * ε) := by
  intro x hx
  rw [mem_ball, dist_eq_norm] at hx
  rw [mem_graphBand] at hy ⊢
  have hK : 0 ≤ ‖ℓ‖ + L * ‖kerProjAlong ℓ hv‖ := by positivity
  have h1 := abs_graphHeight_sub_le (hv := hv) hg x y
  have h2 : (‖ℓ‖ + L * ‖kerProjAlong ℓ hv‖) * ‖x - y‖ ≤ (‖ℓ‖ + L * ‖kerProjAlong ℓ hv‖) * ε :=
    mul_le_mul_of_nonneg_left hx.le hK
  have h3 : ‖kerProjAlong ℓ hv‖ * ‖x - y‖ ≤ ‖kerProjAlong ℓ hv‖ * ε :=
    mul_le_mul_of_nonneg_left hx.le (kerProjAlong ℓ hv).opNorm_nonneg
  obtain ⟨h4, h5⟩ := abs_le.1 h1
  refine ⟨(norm_kerProjAlong_sub_le x y z).trans_lt (by linarith [hy.1]), by linarith [hy.2.1],
    by linarith [hy.2.2]⟩

/-- Points within distance `δ` of a graph point `q` with `‖π (q - z)‖ < ρ` satisfy
`‖π (x - z)‖ < ρ + ‖π‖ δ` and `|ℓ x - g (π x)| < (‖ℓ‖ + L ‖π‖) δ`. -/
theorem norm_kerProjAlong_lt_and_abs_lt_of_dist_lt {L : ℝ≥0} (hg : LipschitzWith L g)
    {z q x : E} {ρ δ : ℝ} (hq : g (kerProjAlong ℓ hv q) = ℓ q)
    (hqz : ‖kerProjAlong ℓ hv (q - z)‖ < ρ) (hxq : dist x q < δ) :
    ‖kerProjAlong ℓ hv (x - z)‖ < ρ + ‖kerProjAlong ℓ hv‖ * δ ∧
      |ℓ x - g (kerProjAlong ℓ hv x)| < (‖ℓ‖ + L * ‖kerProjAlong ℓ hv‖) * δ := by
  rw [dist_eq_norm] at hxq
  have hK : 0 < ‖ℓ‖ + L * ‖kerProjAlong ℓ hv‖ := by
    have := norm_pos_of_apply_eq_one hv
    positivity
  refine ⟨(norm_kerProjAlong_sub_le x q z).trans_lt ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hxq.le (kerProjAlong ℓ hv).opNorm_nonneg
    linarith
  · have h1 := abs_graphHeight_sub_le (hv := hv) hg x q
    rw [← hq, sub_self, sub_zero] at h1
    exact h1.trans_lt (mul_lt_mul_of_pos_left hxq hK)

end Band

/-! ### Bands of a chart -/

namespace GraphChart

variable {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Set E} (c : GraphChart R Ω)

/-- The band of radius `ρ` between the heights `a` and `b` above the graph of the chart, around
its center. For `ρ ≤ r` and `0 ≤ a < b ≤ h` it lies in `Ω` (`band_subset`). -/
def band (ρ a b : ℝ) : Set E := graphBand c.ℓ c.hv c.g c.center ρ a b

/-- Membership in the band of a boundary chart. -/
theorem mem_band {x : E} {ρ a b : ℝ} :
    x ∈ c.band ρ a b ↔ ‖kerProjAlong c.ℓ c.hv (x - c.center)‖ < ρ ∧
      a < c.ℓ x - c.g (kerProjAlong c.ℓ c.hv x) ∧ c.ℓ x - c.g (kerProjAlong c.ℓ c.hv x) < b :=
  mem_graphBand

/-- The band of a boundary chart is open. -/
theorem isOpen_band (ρ a b : ℝ) : IsOpen (c.band ρ a b) :=
  isOpen_graphBand c.continuous_g _ _ _ _

/-- The bands grow with the radius and with the interval of heights. -/
theorem band_mono {ρ ρ' a a' b b' : ℝ} (hρ : ρ ≤ ρ') (ha : a' ≤ a) (hb : b ≤ b') :
    c.band ρ a b ⊆ c.band ρ' a' b' :=
  graphBand_mono hρ ha hb

/-- A band with heights in `[-η, η]` is contained in the cylinder of height `η`. -/
theorem band_subset_cylinder {ρ a b η : ℝ} (ha : -η ≤ a) (hb : b ≤ η) :
    c.band ρ a b ⊆ c.cylinder ρ η :=
  graphBand_subset_graphCylinder ha hb

/-- **Bands of a chart lie in `Ω`**: for `ρ ≤ r` and `0 ≤ a`, `b ≤ h`. -/
theorem band_subset {ρ a b : ℝ} (hρ : ρ ≤ c.r) (ha : 0 ≤ a) (hb : b ≤ c.h) :
    c.band ρ a b ⊆ Ω := by
  intro x hx
  have hxc : x ∈ c.cylinder ρ c.h := c.band_subset_cylinder (by linarith [c.h_pos]) hb hx
  rw [mem_band] at hx
  exact c.supergraph_subset_of_le hρ le_rfl ⟨hxc, by linarith [hx.2.1]⟩

/-- For open `Ω`, inside a subcylinder `Ω` is the band between the heights `0` and `η`. -/
theorem inter_cylinder_eq_band (hΩ : IsOpen Ω) {ρ η : ℝ} (hρ : ρ ≤ c.r) (hη : η ≤ c.h) :
    Ω ∩ c.cylinder ρ η = c.band ρ 0 η := by
  rw [c.inter_cylinder_eq_of_isOpen hΩ hρ hη]
  ext x
  rw [mem_band, mem_ofPred_eq, mem_cylinder, abs_lt]
  constructor
  · rintro ⟨⟨h1, -, h2⟩, h3⟩
    exact ⟨h1, by linarith, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, by linarith, h3⟩, by linarith⟩

end GraphChart

/-! ### Local bands at frontier points -/

namespace LipschitzChart

variable {Ω : Set E} (c : LipschitzChart Ω)

/-- The **depth factor** `K = ‖ℓ‖ + L ‖π‖` of a Lipschitz chart: the height `ℓ x - g (π x)` above
the graph is `K`-Lipschitz, so the points within distance `δ` of the graph are at height `< K δ`. -/
noncomputable def depthFactor : ℝ≥0 := ‖c.ℓ‖₊ + c.L * ‖kerProjAlong c.ℓ c.hv‖₊

/-- The value of the depth factor of a chart. -/
theorem coe_depthFactor :
    (c.depthFactor : ℝ) = ‖c.ℓ‖ + c.L * ‖kerProjAlong c.ℓ c.hv‖ := by
  simp [depthFactor]

/-- The depth factor of a chart is positive. -/
theorem depthFactor_pos : 0 < c.depthFactor := by
  rw [← NNReal.coe_pos, coe_depthFactor]
  have := norm_pos_of_apply_eq_one c.hv
  positivity

/-- **Points near a frontier point lie in a band.** Let `Ω` be open, `q` a frontier point in the
cylinder of radius `ρ₁` of the chart, and `x ∈ Ω` with `dist x q < δ`. If `ρ₁ + ‖π‖ δ ≤ ρ ≤ r`
and `K δ ≤ h`, then `x` lies in the band of radius `ρ` and depth `K δ`. -/
theorem mem_band_of_mem_frontier (hΩ : IsOpen Ω) {q x : E} {ρ₁ ρ δ : ℝ} (hq : q ∈ frontier Ω)
    (hqc : q ∈ c.cylinder ρ₁ c.h) (hρ : ρ₁ + ‖kerProjAlong c.ℓ c.hv‖ * δ ≤ ρ) (hρr : ρ ≤ c.r)
    (hδh : c.depthFactor * δ ≤ c.h) (hx : x ∈ Ω) (hxq : dist x q < δ) :
    x ∈ c.band ρ 0 (c.depthFactor * δ) := by
  have hδ : 0 ≤ δ := dist_nonneg.trans hxq.le
  have hρ₁ : ρ₁ ≤ c.r := by nlinarith [norm_nonneg (kerProjAlong c.ℓ c.hv)]
  have hgq : c.g (kerProjAlong c.ℓ c.hv q) = c.ℓ q :=
    c.apply_eq_of_mem_frontier hq (c.cylinder_mono hρ₁ le_rfl hqc)
  obtain ⟨h1, h2⟩ := norm_kerProjAlong_lt_and_abs_lt_of_dist_lt c.lipschitzWith_g hgq hqc.1 hxq
  rw [← coe_depthFactor] at h2
  have hxc : x ∈ c.cylinder ρ c.h := ⟨h1.trans_le hρ, h2.trans_le hδh⟩
  have hpos := ((c.toGraphChart.inter_cylinder_eq_of_isOpen hΩ hρr le_rfl).subset ⟨hx, hxc⟩).2
  exact (c.mem_band).2 ⟨hxc.1, by linarith, (abs_lt.1 h2).2⟩

/-- **Local band at a frontier point** (the old `exists_local_band`): for open `Ω` and a frontier
point `x₀` in the cylinder of a Lipschitz chart there is `τ > 0` with `K τ ≤ h` such that every
`x ∈ Ω` within distance `δ ≤ τ` of a frontier point `q` with `dist q x₀ < τ` lies in the band of
radius `r` and depth `K δ`. -/
theorem exists_local_band (hΩ : IsOpen Ω) {x₀ : E} (hx₀ : x₀ ∈ frontier Ω)
    (hx₀c : x₀ ∈ c.cylinder c.r c.h) :
    ∃ τ : ℝ, 0 < τ ∧ c.depthFactor * τ ≤ c.h ∧ ∀ δ ≤ τ, ∀ q ∈ frontier Ω, dist q x₀ < τ →
      ∀ x ∈ Ω, dist x q < δ → x ∈ c.band c.r 0 (c.depthFactor * δ) := by
  set P := ‖kerProjAlong c.ℓ c.hv‖
  set K : ℝ := (c.depthFactor : ℝ)
  set a := ‖kerProjAlong c.ℓ c.hv (x₀ - c.center)‖
  have hP : 0 ≤ P := (kerProjAlong c.ℓ c.hv).opNorm_nonneg
  have hK : 0 < K := c.depthFactor_pos
  have ha : a < c.r := hx₀c.1
  have hgx₀ : c.g (kerProjAlong c.ℓ c.hv x₀) = c.ℓ x₀ := c.apply_eq_of_mem_frontier hx₀ hx₀c
  set τ := min ((c.r - a) / (4 * (P + 1))) (c.h / (2 * K))
  have hτ : 0 < τ := lt_min (div_pos (by linarith) (by positivity)) (by have := c.h_pos; positivity)
  have hPτ : P * τ ≤ (c.r - a) / 4 := by
    calc P * τ ≤ (P + 1) * ((c.r - a) / (4 * (P + 1))) :=
          mul_le_mul (by linarith) (min_le_left _ _) hτ.le (by linarith)
      _ = (c.r - a) / 4 := by field_simp
  have hKτ : K * τ ≤ c.h / 2 := by
    calc K * τ ≤ K * (c.h / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
      _ = c.h / 2 := by field_simp
  refine ⟨τ, hτ, by linarith [c.h_pos], fun δ hδ q hq hqx₀ x hx hxq ↦ ?_⟩
  have hδ0 : 0 ≤ δ := dist_nonneg.trans hxq.le
  -- `q` lies in the cylinder of radius `(a + r) / 2`
  obtain ⟨h1, h2⟩ := norm_kerProjAlong_lt_and_abs_lt_of_dist_lt c.lipschitzWith_g hgx₀
    (show ‖kerProjAlong c.ℓ c.hv (x₀ - c.center)‖ < a + (c.r - a) / 4 by linarith) hqx₀
  rw [← coe_depthFactor] at h2
  have hqc : q ∈ c.cylinder ((a + c.r) / 2) c.h := ⟨by linarith, by linarith [c.h_pos]⟩
  refine c.mem_band_of_mem_frontier hΩ hq hqc ?_ le_rfl ?_ hx hxq
  · have := mul_le_mul_of_nonneg_left hδ hP
    linarith
  · have := mul_le_mul_of_nonneg_left hδ hK.le
    linarith [c.h_pos]

end LipschitzChart

/-! ### The band cover of the boundary layer -/

namespace LipschitzAtlas

variable {Ω : Set E} (A : LipschitzAtlas Ω)

/-- The largest depth factor `K_i = ‖ℓ_i‖ + L ‖π_i‖` of the charts of a Lipschitz atlas. -/
noncomputable def depthFactor : ℝ≥0 :=
  haveI := A.fintype
  Finset.univ.sup fun i ↦ (A.lipschitzChart i).depthFactor

/-- The largest operator norm `‖π_i‖` of the projections of the charts of a Lipschitz atlas. -/
noncomputable def projNorm : ℝ≥0 :=
  haveI := A.fintype
  Finset.univ.sup fun i ↦ ‖kerProjAlong (A.chart i).ℓ (A.chart i).hv‖₊

/-- A width `δ₀ = min (r / (2 (P + 1))) (h / (K + 1)) > 0` of boundary layers covered by the bands
of the atlas (`P = projNorm`, `K = depthFactor`). -/
noncomputable def layerWidth : ℝ :=
  min (A.r / (2 * (A.projNorm + 1))) (A.h / (A.depthFactor + 1))

/-- The depth factor of each chart is at most that of the atlas. -/
theorem depthFactor_le (i : A.ι) : (A.lipschitzChart i).depthFactor ≤ A.depthFactor :=
  Finset.le_sup (f := fun i ↦ (A.lipschitzChart i).depthFactor) (@Finset.mem_univ _ A.fintype i)

/-- The norm of the projection of each chart is at most the constant `projNorm` of the atlas. -/
theorem norm_kerProjAlong_le_projNorm (i : A.ι) :
    ‖kerProjAlong (A.chart i).ℓ (A.chart i).hv‖ ≤ A.projNorm :=
  NNReal.coe_le_coe.2 (Finset.le_sup (f := fun i ↦ ‖kerProjAlong (A.chart i).ℓ (A.chart i).hv‖₊)
    (@Finset.mem_univ _ A.fintype i))

/-- The width of the boundary layer is positive. -/
theorem layerWidth_pos : 0 < A.layerWidth :=
  lt_min (div_pos A.r_pos (by positivity)) (div_pos A.h_pos (by positivity))

/-- The layer width is small enough for the horizontal size of the charts. -/
theorem projNorm_mul_layerWidth_le : A.projNorm * A.layerWidth ≤ A.r / 2 := by
  have hP : (0 : ℝ) ≤ A.projNorm := A.projNorm.val_nonneg
  calc (A.projNorm : ℝ) * A.layerWidth ≤ (A.projNorm + 1) * (A.r / (2 * (A.projNorm + 1))) :=
        mul_le_mul (by linarith) (min_le_left _ _) A.layerWidth_pos.le (by linarith)
    _ = A.r / 2 := by field_simp

/-- The layer width is small enough for the height of the charts. -/
theorem depthFactor_mul_layerWidth_le : A.depthFactor * A.layerWidth ≤ A.h := by
  have hK : (0 : ℝ) ≤ A.depthFactor := A.depthFactor.val_nonneg
  calc (A.depthFactor : ℝ) * A.layerWidth ≤ (A.depthFactor + 1) * (A.h / (A.depthFactor + 1)) :=
        mul_le_mul (by linarith) (min_le_right _ _) A.layerWidth_pos.le (by linarith)
    _ = A.h := by field_simp

/-- **Band cover of the boundary layer**, explicit form: for open `Ω` and `δ` with `P δ ≤ r / 2`
and `K δ ≤ h` (`P = projNorm`, `K = depthFactor`), the points of `Ω` within distance `δ` of `∂Ω`
lie in the union of the bands of radius `r` and depth `K δ` of the charts. -/
theorem inter_thickening_subset (hΩ : IsOpen Ω) {δ : ℝ} (hδr : A.projNorm * δ ≤ A.r / 2)
    (hδh : A.depthFactor * δ ≤ A.h) :
    Ω ∩ thickening δ (frontier Ω) ⊆ ⋃ i, (A.chart i).band A.r 0 (A.depthFactor * δ) := by
  rintro x ⟨hx, hxδ⟩
  obtain ⟨q, hq, hxq⟩ := mem_thickening_iff.1 hxδ
  have hδ : 0 ≤ δ := dist_nonneg.trans hxq.le
  obtain ⟨i, hi⟩ := mem_iUnion.1 (A.frontier_subset hq)
  set c := A.lipschitzChart i
  have hr : c.r = A.r := A.chart_r i
  have hh : c.h = A.h := A.chart_h i
  have hqc : q ∈ c.cylinder (A.r / 2) c.h :=
    (A.chart i).cylinder_mono le_rfl (by rw [hh]; linarith [A.h_pos]) hi
  have hKi : (c.depthFactor : ℝ) ≤ A.depthFactor := by exact_mod_cast A.depthFactor_le i
  have hPi : ‖kerProjAlong c.ℓ c.hv‖ ≤ A.projNorm := A.norm_kerProjAlong_le_projNorm i
  have hmem := c.mem_band_of_mem_frontier hΩ hq hqc (ρ := A.r) (δ := δ)
    (by nlinarith [mul_le_mul_of_nonneg_right hPi hδ]) hr.ge
    (by rw [hh]; nlinarith [mul_le_mul_of_nonneg_right hKi hδ]) hx hxq
  exact mem_iUnion.2 ⟨i, (A.chart i).band_mono le_rfl le_rfl
    (mul_le_mul_of_nonneg_right hKi hδ) hmem⟩

/-- **Band cover of the boundary layer**: for open `Ω` and `δ ≤ layerWidth`, the points of `Ω`
within distance `δ` of `∂Ω` lie in the union of the bands of radius `r` and depth `K δ`. -/
theorem inter_thickening_subset_of_le (hΩ : IsOpen Ω) {δ : ℝ} (hδ : δ ≤ A.layerWidth) :
    Ω ∩ thickening δ (frontier Ω) ⊆ ⋃ i, (A.chart i).band A.r 0 (A.depthFactor * δ) := by
  rcases le_or_gt δ 0 with hδ0 | hδ0
  · simp [thickening_of_nonpos hδ0]
  exact A.inter_thickening_subset hΩ
    ((mul_le_mul_of_nonneg_left hδ A.projNorm.val_nonneg).trans A.projNorm_mul_layerWidth_le)
    ((mul_le_mul_of_nonneg_left hδ A.depthFactor.val_nonneg).trans A.depthFactor_mul_layerWidth_le)

end LipschitzAtlas

/-- **Finite band cover of the boundary layer** (the old `exists_band_cover`): a bounded open set
with Lipschitz boundary in a proper space has a Lipschitz atlas and a `δ₀ > 0` with `K δ₀ ≤ h`
such that for `δ ≤ δ₀` the points of `Ω` within distance `δ` of `∂Ω` lie in the union of the bands
of radius `r` and depth `K δ` of the charts. -/
theorem HasLipschitzBoundary.exists_band_cover [ProperSpace E] {Ω : Set E}
    (h : HasLipschitzBoundary Ω) (hΩ : IsOpen Ω) (hb : IsBounded Ω) :
    ∃ (A : LipschitzAtlas Ω) (δ₀ : ℝ), 0 < δ₀ ∧ A.depthFactor * δ₀ ≤ A.h ∧ ∀ δ ≤ δ₀,
      Ω ∩ thickening δ (frontier Ω) ⊆ ⋃ i, (A.chart i).band A.r 0 (A.depthFactor * δ) := by
  obtain ⟨A⟩ := h.nonempty_atlas hb
  exact ⟨A, A.layerWidth, A.layerWidth_pos, A.depthFactor_mul_layerWidth_le,
    fun δ hδ ↦ A.inter_thickening_subset_of_le hΩ hδ⟩

/-- For a bounded set in a nontrivial normed space, the layer `{x ∈ Ω | infDist x ∂Ω < δ}` (the
form of the old layer) lies in `Ω ∩ thickening δ (∂Ω)` (they are equal when `Ω` is nonempty). -/
theorem setOf_infDist_frontier_lt_subset [Nontrivial E] {Ω : Set E} (hb : IsBounded Ω) (δ : ℝ) :
    {x ∈ Ω | infDist x (frontier Ω) < δ} ⊆ Ω ∩ thickening δ (frontier Ω) := by
  rintro x ⟨hx, hxδ⟩
  have hne : (frontier Ω).Nonempty := nonempty_frontier_iff.2
    ⟨⟨x, hx⟩, fun h ↦ NormedSpace.unbounded_univ ℝ E (h ▸ hb)⟩
  exact ⟨hx, (mem_thickening_iff_infDist_lt hne).2 hxδ⟩

end PDEResLib
