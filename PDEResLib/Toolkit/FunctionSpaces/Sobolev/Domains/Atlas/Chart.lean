import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Graph.Basic

/-!
# Cylinder charts of graph boundaries

`IsLocalSupergraph` asks for the sandwich on *some* open neighbourhood `U` of a frontier point.
This file shrinks `U` to a *cylinder* and packages the result as data. With
`π = kerProjAlong ℓ hv` the projection onto `ker ℓ` along `v` (`ℓ v = 1`), the cylinder of radius
`ρ` and height `η` around `c` is

  `graphCylinder ℓ hv g c ρ η = {x | ‖π (x - c)‖ < ρ ∧ |ℓ x - g (π x)| < η}`,

where `‖π (x - c)‖` is the norm of `ker ℓ` as a subspace of `E`. Its height is measured from the
graph, not from the center.

## Main definitions

* `PDEResLib.graphCylinder ℓ hv g c ρ η`: the cylinder above.
* `PDEResLib.GraphChart R Ω`: a cylinder chart of class `R` (center on the graph, radius `r`,
  height `h`, sandwich on the cylinder).
* `PDEResLib.LipschitzChart Ω`: a graph chart with a Lipschitz constant `L` for its graph.
* `GraphChart.recenter`: the same graph, recentred at another graph point, with a smaller
  cylinder. `GraphChart.mono` changes the class; `GraphChart.replaceGraph` changes the graph
  function away from the footprint.

## Main results

* `GraphChart.interior_inter_cylinder`, `closure_inter_cylinder`, `frontier_inter_cylinder`:
  inside every subcylinder, `interior Ω`, `closure Ω` and `frontier Ω` are the strict supergraph,
  the closed supergraph and the graph.
* `LipschitzChart.norm_sub_center_lt`: a cylinder of radius `ρ` and height `η` lies in the ball of
  radius `ρ + (η + L ρ) ‖v‖` around the center.
* `IsLocalSupergraph.exists_chart`, `HasGraphBoundary.exists_chart`,
  `HasLipschitzBoundary.exists_chart`: at every frontier point there is a chart centred there,
  with cylinder inside any prescribed neighbourhood.
* `hasGraphBoundary_iff_forall_exists_chart`, `hasLipschitzBoundary_iff_forall_exists_chart`:
  the boundary conditions are equivalent to the existence of charts.

## Implementation notes

* Charts are data, not predicates (design note `Core/Domains/DESIGN.md` §2.2).
* No openness of `Ω` and no finite dimension is assumed in this file.
* The old layer's `CylinderChart` uses a rigid motion and the region *below* the graph; here the
  chart is intrinsic (`ℓ`, `v`) and `Ω` lies above the graph.
-/

open Set Filter Topology Metric
open scoped NNReal

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Graph cylinders -/

section Cylinder

variable (ℓ : E →L[ℝ] ℝ) {v : E} (hv : ℓ v = 1) (g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ)

/-- The cylinder of radius `ρ` and height `η` around `c` for the graph of `g` over `ker ℓ` along
`v`: the points `x` with `‖π (x - c)‖ < ρ` and `|ℓ x - g (π x)| < η`, `π = kerProjAlong ℓ hv`. -/
def graphCylinder (c : E) (ρ η : ℝ) : Set E :=
  {x | ‖kerProjAlong ℓ hv (x - c)‖ < ρ ∧ |ℓ x - g (kerProjAlong ℓ hv x)| < η}

variable {ℓ hv g}

/-- `x` belongs to `graphCylinder ℓ hv g c ρ η` if and only if the norm of `kerProjAlong ℓ hv (x -
c)` is strictly less than `ρ` and the absolute value of `ℓ x - g (kerProjAlong ℓ hv x)` is
strictly less than `η`. -/
theorem mem_graphCylinder {c x : E} {ρ η : ℝ} :
    x ∈ graphCylinder ℓ hv g c ρ η ↔
      ‖kerProjAlong ℓ hv (x - c)‖ < ρ ∧ |ℓ x - g (kerProjAlong ℓ hv x)| < η :=
  Iff.rfl

/-- A graph cylinder of a continuous function is open. -/
theorem isOpen_graphCylinder (hg : Continuous g) (c : E) (ρ η : ℝ) :
    IsOpen (graphCylinder ℓ hv g c ρ η) :=
  (isOpen_lt (continuous_norm.comp ((kerProjAlong ℓ hv).continuous.comp
      (continuous_id.sub continuous_const))) continuous_const).inter
    (isOpen_lt (continuous_abs.comp (ℓ.continuous.sub (hg.comp (kerProjAlong ℓ hv).continuous)))
      continuous_const)

/-- Graph cylinders are monotone in the radius and the height. -/
theorem graphCylinder_mono {c : E} {ρ ρ' η η' : ℝ} (hρ : ρ ≤ ρ') (hη : η ≤ η') :
    graphCylinder ℓ hv g c ρ η ⊆ graphCylinder ℓ hv g c ρ' η' :=
  fun _ hx ↦ ⟨hx.1.trans_le hρ, hx.2.trans_le hη⟩

/-- A graph point is in every cylinder around it. -/
theorem self_mem_graphCylinder {c : E} (hc : g (kerProjAlong ℓ hv c) = ℓ c) {ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) : c ∈ graphCylinder ℓ hv g c ρ η := by
  simp [graphCylinder, hc, hρ, hη]

/-- **Recentring.** A cylinder of radius `ρ'` around `y` lies in the cylinder of radius `ρ` around
`c` if `ρ' + ‖π (y - c)‖ ≤ ρ` (and the height does not increase). -/
theorem graphCylinder_subset_graphCylinder {c y : E} {ρ ρ' η η' : ℝ}
    (hρ : ρ' + ‖kerProjAlong ℓ hv (y - c)‖ ≤ ρ) (hη : η' ≤ η) :
    graphCylinder ℓ hv g y ρ' η' ⊆ graphCylinder ℓ hv g c ρ η := by
  refine fun x hx ↦ ⟨?_, hx.2.trans_le hη⟩
  calc ‖kerProjAlong ℓ hv (x - c)‖
      = ‖kerProjAlong ℓ hv (x - y) + kerProjAlong ℓ hv (y - c)‖ := by
        rw [← map_add, sub_add_sub_cancel]
    _ ≤ ‖kerProjAlong ℓ hv (x - y)‖ + ‖kerProjAlong ℓ hv (y - c)‖ := norm_add_le _ _
    _ < ρ := by linarith [hx.1]

/-- Cylinders of radius `ρ ≤ ρ'` only see `g` on the ball of radius `ρ'` around `π c`. -/
theorem graphCylinder_congr {g' : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ} {c : E} {ρ ρ' η : ℝ}
    (hgg' : ∀ y, ‖y - kerProjAlong ℓ hv c‖ < ρ' → g' y = g y) (hρ : ρ ≤ ρ') :
    graphCylinder ℓ hv g' c ρ η = graphCylinder ℓ hv g c ρ η := by
  ext x
  simp only [mem_graphCylinder, map_sub]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, hgg' _ (h1.trans_le hρ) ▸ h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (hgg' _ (h1.trans_le hρ)).symm ▸ h2⟩

/-- In a cylinder around a graph point `c`, `|ℓ x - ℓ c| < η + |g (π x) - g (π c)|`. -/
private theorem abs_apply_sub_lt {c x : E} {ρ η : ℝ} (hc : g (kerProjAlong ℓ hv c) = ℓ c)
    (hx : x ∈ graphCylinder ℓ hv g c ρ η) :
    |ℓ x - ℓ c| < η + |g (kerProjAlong ℓ hv x) - g (kerProjAlong ℓ hv c)| := by
  have : ℓ x - ℓ c = (ℓ x - g (kerProjAlong ℓ hv x)) +
      (g (kerProjAlong ℓ hv x) - g (kerProjAlong ℓ hv c)) := by rw [hc]; ring
  rw [this]
  exact (abs_add_le _ _).trans_lt (by linarith [hx.2])

/-- Splitting along `v`: `‖x - c‖ ≤ ‖π (x - c)‖ + |ℓ x - ℓ c| ‖v‖`. -/
theorem norm_sub_le_kerProjAlong_add_abs (c x : E) :
    ‖x - c‖ ≤ ‖kerProjAlong ℓ hv (x - c)‖ + |ℓ x - ℓ c| * ‖v‖ := by
  calc ‖x - c‖ = ‖(kerProjAlong ℓ hv (x - c) : E) + ℓ (x - c) • v‖ := by
        rw [coe_kerProjAlong_add_smul]
    _ ≤ _ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, ← Submodule.norm_coe, ℓ.map_sub]

/-- A cylinder of radius `ρ` and height `η` around a graph point `c` of an `L`-Lipschitz graph
lies in the ball of radius `ρ + (η + L ρ) ‖v‖` around `c`. -/
theorem norm_sub_lt_of_mem_graphCylinder {L : ℝ≥0} (hg : LipschitzWith L g) {c x : E}
    {ρ η : ℝ} (hc : g (kerProjAlong ℓ hv c) = ℓ c) (hx : x ∈ graphCylinder ℓ hv g c ρ η) :
    ‖x - c‖ < ρ + (η + L * ρ) * ‖v‖ := by
  have h1 := abs_apply_sub_lt hc hx
  have h2 : |g (kerProjAlong ℓ hv x) - g (kerProjAlong ℓ hv c)| ≤ L * ρ := by
    rw [← Real.dist_eq]
    refine (hg.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ L.val_nonneg)
    rw [dist_eq_norm, ← map_sub]
    exact hx.1.le
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 (ne_zero_of_apply_eq_one hv)
  calc ‖x - c‖ ≤ ‖kerProjAlong ℓ hv (x - c)‖ + |ℓ x - ℓ c| * ‖v‖ :=
        norm_sub_le_kerProjAlong_add_abs c x
    _ < ρ + (η + L * ρ) * ‖v‖ := by
      have : |ℓ x - ℓ c| * ‖v‖ ≤ (η + L * ρ) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (by linarith) hv0.le
      linarith [hx.1]

end Cylinder

/-! ### Graph charts -/

/-- A **cylinder chart of class `R`** for `Ω`: a graph `g ∈ R` over `ker ℓ` along `v`
(`ℓ v = 1`) through the `center`, a radius `r > 0` and a height `h > 0`, such that on the
cylinder `graphCylinder ℓ hv g center r h` the set `Ω` contains the strict supergraph and lies in
the closed supergraph. -/
structure GraphChart (R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop) (Ω : Set E) where
  /-- The center of the chart, a point of the graph. -/
  center : E
  /-- The functional whose kernel is the base hyperplane. -/
  ℓ : E →L[ℝ] ℝ
  /-- The transversal direction, pointing into `Ω`. -/
  v : E
  /-- The transversal direction is normalized by `ℓ v = 1`. -/
  hv : ℓ v = 1
  /-- The graph function on the hyperplane `ker ℓ`. -/
  g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ
  /-- The graph function is continuous. -/
  continuous_g : Continuous g
  /-- The graph function belongs to the class `R`. -/
  mem_class : R (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) g
  /-- The radius of the cylinder. -/
  r : ℝ
  /-- The height of the cylinder, measured from the graph. -/
  h : ℝ
  /-- The radius is positive. -/
  r_pos : 0 < r
  /-- The height is positive. -/
  h_pos : 0 < h
  /-- The center lies on the graph. -/
  graph_center : g (kerProjAlong ℓ hv center) = ℓ center
  /-- In the cylinder, the points strictly above the graph belong to `Ω`. -/
  supergraph_subset :
    {x ∈ graphCylinder ℓ hv g center r h | g (kerProjAlong ℓ hv x) < ℓ x} ⊆ Ω
  /-- In the cylinder, the points of `Ω` lie on or above the graph. -/
  subset_supergraph : Ω ∩ graphCylinder ℓ hv g center r h ⊆ {x | g (kerProjAlong ℓ hv x) ≤ ℓ x}

namespace GraphChart

variable {R R' : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Set E} (c : GraphChart R Ω)

/-- The cylinder of radius `ρ` and height `η` around the center of the chart. The chart's own
cylinder is `c.cylinder c.r c.h`. -/
def cylinder (ρ η : ℝ) : Set E := graphCylinder c.ℓ c.hv c.g c.center ρ η

/-- `x` belongs to `c.cylinder ρ η` if and only if the norm of `kerProjAlong c.ℓ c.hv (x -
c.center)` is strictly less than `ρ` and the absolute value of `c.ℓ x - c.g (kerProjAlong c.ℓ c.hv
x)` is strictly less than `η`. -/
theorem mem_cylinder {x : E} {ρ η : ℝ} :
    x ∈ c.cylinder ρ η ↔ ‖kerProjAlong c.ℓ c.hv (x - c.center)‖ < ρ ∧
      |c.ℓ x - c.g (kerProjAlong c.ℓ c.hv x)| < η :=
  Iff.rfl

/-- `c.cylinder ρ η` is open. -/
theorem isOpen_cylinder (ρ η : ℝ) : IsOpen (c.cylinder ρ η) :=
  isOpen_graphCylinder c.continuous_g _ _ _

/-- The cylinder of a chart, as an open set. -/
def openCylinder : TopologicalSpace.Opens E :=
  ⟨c.cylinder c.r c.h, c.isOpen_cylinder _ _⟩

/-- The open cylinder of a chart as a set. -/
@[simp]
theorem coe_openCylinder : (c.openCylinder : Set E) = c.cylinder c.r c.h :=
  rfl

/-- If `ρ ≤ ρ'` and `η ≤ η'`, then `c.cylinder ρ η` is contained in `c.cylinder ρ' η'`. -/
theorem cylinder_mono {ρ ρ' η η' : ℝ} (hρ : ρ ≤ ρ') (hη : η ≤ η') :
    c.cylinder ρ η ⊆ c.cylinder ρ' η' :=
  graphCylinder_mono hρ hη

/-- If `0 < ρ` and `0 < η`, then `c.center` belongs to `c.cylinder ρ η`. -/
theorem center_mem_cylinder {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) : c.center ∈ c.cylinder ρ η :=
  self_mem_graphCylinder c.graph_center hρ hη

/-- The sandwich holds on every subcylinder: the strict supergraph lies in `Ω`. -/
theorem supergraph_subset_of_le {ρ η : ℝ} (hρ : ρ ≤ c.r) (hη : η ≤ c.h) :
    {x ∈ c.cylinder ρ η | c.g (kerProjAlong c.ℓ c.hv x) < c.ℓ x} ⊆ Ω :=
  fun _ hx ↦ c.supergraph_subset ⟨c.cylinder_mono hρ hη hx.1, hx.2⟩

/-- The sandwich holds on every subcylinder: `Ω` lies in the closed supergraph. -/
theorem subset_supergraph_of_le {ρ η : ℝ} (hρ : ρ ≤ c.r) (hη : η ≤ c.h) :
    Ω ∩ c.cylinder ρ η ⊆ {x | c.g (kerProjAlong c.ℓ c.hv x) ≤ c.ℓ x} :=
  fun _ hx ↦ c.subset_supergraph ⟨hx.1, c.cylinder_mono hρ hη hx.2⟩

/-- Inside a subcylinder, `interior Ω` is the strict supergraph. -/
theorem interior_inter_cylinder {ρ η : ℝ} (hρ : ρ ≤ c.r) (hη : η ≤ c.h) :
    interior Ω ∩ c.cylinder ρ η = {x ∈ c.cylinder ρ η | c.g (kerProjAlong c.ℓ c.hv x) < c.ℓ x} :=
  interior_inter_eq_setOf_lt c.continuous_g (c.isOpen_cylinder ρ η)
    (c.supergraph_subset_of_le hρ hη) (c.subset_supergraph_of_le hρ hη)

/-- Inside a subcylinder, `closure Ω` is the closed supergraph. -/
theorem closure_inter_cylinder {ρ η : ℝ} (hρ : ρ ≤ c.r) (hη : η ≤ c.h) :
    closure Ω ∩ c.cylinder ρ η = {x ∈ c.cylinder ρ η | c.g (kerProjAlong c.ℓ c.hv x) ≤ c.ℓ x} :=
  closure_inter_eq_setOf_le c.continuous_g (c.isOpen_cylinder ρ η)
    (c.supergraph_subset_of_le hρ hη) (c.subset_supergraph_of_le hρ hη)

/-- Inside a subcylinder, `frontier Ω` is the graph. -/
theorem frontier_inter_cylinder {ρ η : ℝ} (hρ : ρ ≤ c.r) (hη : η ≤ c.h) :
    frontier Ω ∩ c.cylinder ρ η = {x ∈ c.cylinder ρ η | c.g (kerProjAlong c.ℓ c.hv x) = c.ℓ x} :=
  frontier_inter_eq c.continuous_g (c.isOpen_cylinder ρ η)
    (c.supergraph_subset_of_le hρ hη) (c.subset_supergraph_of_le hρ hη)

/-- For open `Ω`, inside a subcylinder `Ω` is the strict supergraph. -/
theorem inter_cylinder_eq_of_isOpen (hΩ : IsOpen Ω) {ρ η : ℝ} (hρ : ρ ≤ c.r) (hη : η ≤ c.h) :
    Ω ∩ c.cylinder ρ η = {x ∈ c.cylinder ρ η | c.g (kerProjAlong c.ℓ c.hv x) < c.ℓ x} :=
  inter_eq_setOf_lt_of_isOpen hΩ c.continuous_g (c.isOpen_cylinder ρ η)
    (c.supergraph_subset_of_le hρ hη) (c.subset_supergraph_of_le hρ hη)

/-- A frontier point in the chart's cylinder lies on the graph. -/
theorem apply_eq_of_mem_frontier {x : E} (hx : x ∈ frontier Ω) (hxc : x ∈ c.cylinder c.r c.h) :
    c.g (kerProjAlong c.ℓ c.hv x) = c.ℓ x :=
  ((c.frontier_inter_cylinder le_rfl le_rfl).subset ⟨hx, hxc⟩).2

/-- The center of a chart is a frontier point. -/
theorem center_mem_frontier : c.center ∈ frontier Ω := by
  have h := c.center_mem_cylinder c.r_pos c.h_pos
  exact ((c.frontier_inter_cylinder le_rfl le_rfl).superset ⟨h, c.graph_center⟩).1

/-- A chart gives the local supergraph condition at every point of its cylinder. -/
theorem isLocalSupergraph {x : E} (hx : x ∈ c.cylinder c.r c.h) : IsLocalSupergraph R Ω x :=
  ⟨c.ℓ, c.v, c.hv, c.g, c.cylinder c.r c.h, c.continuous_g, c.mem_class, c.isOpen_cylinder _ _,
    hx, c.supergraph_subset, c.subset_supergraph⟩

/-- A chart gives the local supergraph condition at its center. -/
theorem isLocalSupergraph_center : IsLocalSupergraph R Ω c.center :=
  c.isLocalSupergraph (c.center_mem_cylinder c.r_pos c.h_pos)

/-- The same chart, regarded in a larger class `R'`. -/
@[simps!]
def mono (hRR' : ∀ (H : Submodule ℝ E) (g : H → ℝ), Continuous g → R H g → R' H g) :
    GraphChart R' Ω :=
  { c with mem_class := hRR' _ _ c.continuous_g c.mem_class }

/-- If `∀ (H : Submodule ℝ E) (g : H → ℝ), Continuous g → R H g → R' H g`, then `(c.mono
hRR').cylinder ρ η` equals `c.cylinder ρ η`. -/
@[simp] theorem cylinder_mono_eq
    (hRR' : ∀ (H : Submodule ℝ E) (g : H → ℝ), Continuous g → R H g → R' H g) (ρ η : ℝ) :
    (c.mono hRR').cylinder ρ η = c.cylinder ρ η :=
  rfl

/-- **Recentring.** The chart with the same graph, recentred at a graph point `y`, with a radius
`ρ` and a height `η` such that the new cylinder lies in the old one. -/
@[simps]
def recenter (y : E) (hy : c.g (kerProjAlong c.ℓ c.hv y) = c.ℓ y) (ρ η : ℝ) (hρ0 : 0 < ρ)
    (hη0 : 0 < η) (hρ : ρ + ‖kerProjAlong c.ℓ c.hv (y - c.center)‖ ≤ c.r) (hη : η ≤ c.h) :
    GraphChart R Ω where
  center := y
  ℓ := c.ℓ
  v := c.v
  hv := c.hv
  g := c.g
  continuous_g := c.continuous_g
  mem_class := c.mem_class
  r := ρ
  h := η
  r_pos := hρ0
  h_pos := hη0
  graph_center := hy
  supergraph_subset := fun _ hx ↦
    c.supergraph_subset ⟨graphCylinder_subset_graphCylinder hρ hη hx.1, hx.2⟩
  subset_supergraph := fun _ hx ↦
    c.subset_supergraph ⟨hx.1, graphCylinder_subset_graphCylinder hρ hη hx.2⟩

/-- The cylinders of a recentred chart lie in those of the original chart. -/
theorem cylinder_recenter_subset {y : E} {hy : c.g (kerProjAlong c.ℓ c.hv y) = c.ℓ y}
    {ρ η : ℝ} {hρ0 : 0 < ρ} {hη0 : 0 < η}
    {hρ : ρ + ‖kerProjAlong c.ℓ c.hv (y - c.center)‖ ≤ c.r} {hη : η ≤ c.h} {ρ' η' : ℝ}
    (hρ' : ρ' + ‖kerProjAlong c.ℓ c.hv (y - c.center)‖ ≤ c.r) (hη' : η' ≤ c.h) :
    (c.recenter y hy ρ η hρ0 hη0 hρ hη).cylinder ρ' η' ⊆ c.cylinder c.r c.h :=
  graphCylinder_subset_graphCylinder hρ' hη'

/-- **Changing the graph away from the footprint.** A function `g'` of class `R'` which agrees
with `g` on the ball of radius `r` around `π center` gives a chart with the same cylinders. -/
@[simps]
def replaceGraph (g' : LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ) → ℝ) (hg' : Continuous g')
    (hR' : R' _ g') (hgg' : ∀ y, ‖y - kerProjAlong c.ℓ c.hv c.center‖ < c.r → g' y = c.g y) :
    GraphChart R' Ω where
  center := c.center
  ℓ := c.ℓ
  v := c.v
  hv := c.hv
  g := g'
  continuous_g := hg'
  mem_class := hR'
  r := c.r
  h := c.h
  r_pos := c.r_pos
  h_pos := c.h_pos
  graph_center := by
    rw [hgg' _ (by simpa using c.r_pos), c.graph_center]
  supergraph_subset := by
    rw [graphCylinder_congr hgg' le_rfl]
    intro x hx
    refine c.supergraph_subset ⟨hx.1, ?_⟩
    have := hgg' (kerProjAlong c.ℓ c.hv x) (by simpa [map_sub] using hx.1.1)
    simpa [this] using hx.2
  subset_supergraph := by
    rw [graphCylinder_congr hgg' le_rfl]
    intro x hx
    have := hgg' (kerProjAlong c.ℓ c.hv x) (by simpa [map_sub] using hx.2.1)
    simpa [this] using c.subset_supergraph hx

/-- Replacing the graph away from the footprint does not change the subcylinders. -/
theorem cylinder_replaceGraph {g' : LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ) → ℝ} {hg' : Continuous g'}
    {hR' : R' _ g'} {hgg' : ∀ y, ‖y - kerProjAlong c.ℓ c.hv c.center‖ < c.r → g' y = c.g y}
    {ρ : ℝ} (hρ : ρ ≤ c.r) (η : ℝ) :
    (c.replaceGraph g' hg' hR' hgg').cylinder ρ η = c.cylinder ρ η :=
  graphCylinder_congr hgg' hρ

end GraphChart

/-! ### Lipschitz charts -/

/-- A **Lipschitz chart** for `Ω`: a cylinder chart whose graph function is `L`-Lipschitz. -/
structure LipschitzChart (Ω : Set E) extends GraphChart (fun _ _ ↦ True) Ω where
  /-- The Lipschitz constant of the graph. -/
  L : ℝ≥0
  /-- The graph function is `L`-Lipschitz. -/
  lipschitzWith_g : LipschitzWith L g

namespace LipschitzChart

variable {Ω : Set E} (c : LipschitzChart Ω)

/-- A cylinder of radius `ρ` and height `η` lies in the ball of radius `ρ + (η + L ρ) ‖v‖` around
the center. -/
theorem norm_sub_center_lt {x : E} {ρ η : ℝ} (hx : x ∈ c.cylinder ρ η) :
    ‖x - c.center‖ < ρ + (η + c.L * ρ) * ‖c.v‖ :=
  norm_sub_lt_of_mem_graphCylinder c.lipschitzWith_g c.graph_center hx

/-- A cylinder of radius `ρ` and height `η` lies in the ball of radius `ρ + (η + L ρ) ‖v‖` around
the center. -/
theorem cylinder_subset_ball (ρ η : ℝ) :
    c.cylinder ρ η ⊆ ball c.center (ρ + (η + c.L * ρ) * ‖c.v‖) :=
  fun _ hx ↦ mem_ball_iff_norm.2 (c.norm_sub_center_lt hx)

/-- A chart whose graph is Lipschitz (for some constant) is a Lipschitz chart. -/
noncomputable def ofGraphChart (c : GraphChart (fun _ g ↦ ∃ L, LipschitzWith L g) Ω) :
    LipschitzChart Ω where
  toGraphChart := c.mono fun _ _ _ _ ↦ trivial
  L := c.mem_class.choose
  lipschitzWith_g := c.mem_class.choose_spec

/-- `(ofGraphChart c).toGraphChart` equals `c.mono fun _ _ _ _ ↦ trivial`. -/
@[simp] theorem toGraphChart_ofGraphChart
    (c : GraphChart (fun _ g ↦ ∃ L, LipschitzWith L g) Ω) :
    (ofGraphChart c).toGraphChart = c.mono fun _ _ _ _ ↦ trivial :=
  rfl

/-- A Lipschitz chart as a chart of the class of Lipschitz functions. -/
def toLipschitzClass : GraphChart (fun _ g ↦ ∃ L, LipschitzWith L g) Ω :=
  c.toGraphChart.replaceGraph c.g c.continuous_g ⟨c.L, c.lipschitzWith_g⟩ fun _ _ ↦ rfl

end LipschitzChart

/-! ### Existence of charts -/

section Existence

variable {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω V : Set E} {x₀ : E}

/-- **Existence of a chart.** If `Ω` is a local supergraph of class `R` at a frontier point
`x₀`, there is a chart of class `R` centred at `x₀` whose cylinder lies in any prescribed
neighbourhood `V` of `x₀`. -/
theorem IsLocalSupergraph.exists_chart (h : IsLocalSupergraph R Ω x₀) (hx₀ : x₀ ∈ frontier Ω)
    (hV : V ∈ 𝓝 x₀) : ∃ c : GraphChart R Ω, c.center = x₀ ∧ c.cylinder c.r c.h ⊆ V := by
  obtain ⟨ℓ, v, hv, g, U, hg, hR, hU, hx₀U, hsub, hsup⟩ := h
  set π := kerProjAlong ℓ hv
  have hgraph : g (π x₀) = ℓ x₀ :=
    ((frontier_inter_eq hg hU hsub hsup).subset ⟨hx₀, hx₀U⟩).2
  obtain ⟨ε, hε, hεUV⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds hx₀U) hV)
  set K := ‖v‖ + 1
  have hK : 0 < K := by positivity
  set η := ε / (4 * K)
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hgδ⟩ := Metric.continuous_iff.1 hg (π x₀) η hη
  set ρ := min δ (ε / 2)
  have hρ : 0 < ρ := lt_min hδ (by positivity)
  -- the cylinder of radius `ρ` and height `η` lies in the ball of radius `ε`
  have hcyl : graphCylinder ℓ hv g x₀ ρ η ⊆ ball x₀ ε := by
    intro x hx
    have h1 := abs_apply_sub_lt hgraph hx
    have h2 : |g (π x) - g (π x₀)| < η := by
      rw [← Real.dist_eq]
      refine hgδ _ ?_
      rw [dist_eq_norm, ← map_sub]
      exact hx.1.trans_le (min_le_left _ _)
    have h3 := norm_sub_le_kerProjAlong_add_abs (hv := hv) x₀ x
    have h4 : |ℓ x - ℓ x₀| * ‖v‖ ≤ 2 * η * K :=
      mul_le_mul (by linarith) (by simp [K]) (norm_nonneg _) (by positivity)
    have h5 : 2 * η * K = ε / 2 := by simp only [η]; field_simp; ring
    rw [mem_ball, dist_eq_norm]
    linarith [hx.1, min_le_right δ (ε / 2)]
  have hcylU : graphCylinder ℓ hv g x₀ ρ η ⊆ U ∩ V := hcyl.trans hεUV
  exact ⟨⟨x₀, ℓ, v, hv, g, hg, hR, ρ, η, hρ, hη, hgraph,
    fun x hx ↦ hsub ⟨(hcylU hx.1).1, hx.2⟩, fun x hx ↦ hsup ⟨hx.1, (hcylU hx.2).1⟩⟩, rfl,
    hcylU.trans inter_subset_right⟩

/-- **Existence of a chart.** At every frontier point of a set with graph boundary of class `R`
there is a chart of class `R` centred there, with cylinder inside any prescribed neighbourhood. -/
theorem HasGraphBoundary.exists_chart (h : HasGraphBoundary R Ω) (hx₀ : x₀ ∈ frontier Ω)
    (hV : V ∈ 𝓝 x₀) : ∃ c : GraphChart R Ω, c.center = x₀ ∧ c.cylinder c.r c.h ⊆ V :=
  (h x₀ hx₀).exists_chart hx₀ hV

/-- **Existence of a Lipschitz chart.** At every frontier point of a set with Lipschitz boundary
there is a Lipschitz chart centred there, with cylinder inside any prescribed neighbourhood. -/
theorem HasLipschitzBoundary.exists_chart (h : HasLipschitzBoundary Ω) (hx₀ : x₀ ∈ frontier Ω)
    (hV : V ∈ 𝓝 x₀) : ∃ c : LipschitzChart Ω, c.center = x₀ ∧ c.cylinder c.r c.h ⊆ V := by
  obtain ⟨c, hc, hcV⟩ := HasGraphBoundary.exists_chart h hx₀ hV
  exact ⟨LipschitzChart.ofGraphChart c, hc, hcV⟩

/-- A set has a graph boundary of class `R` if and only if there is a chart of class `R` centred at
every frontier point. -/
theorem hasGraphBoundary_iff_forall_exists_chart :
    HasGraphBoundary R Ω ↔ ∀ x₀ ∈ frontier Ω, ∃ c : GraphChart R Ω, c.center = x₀ := by
  refine ⟨fun h x₀ hx₀ ↦ ?_, fun h x₀ hx₀ ↦ ?_⟩
  · obtain ⟨c, hc, -⟩ := h.exists_chart hx₀ univ_mem
    exact ⟨c, hc⟩
  · obtain ⟨c, rfl⟩ := h x₀ hx₀
    exact c.isLocalSupergraph_center

/-- A set has Lipschitz boundary if and only if there is a Lipschitz chart centred at every
frontier point. -/
theorem hasLipschitzBoundary_iff_forall_exists_chart :
    HasLipschitzBoundary Ω ↔ ∀ x₀ ∈ frontier Ω, ∃ c : LipschitzChart Ω, c.center = x₀ := by
  refine ⟨fun h x₀ hx₀ ↦ ?_, fun h x₀ hx₀ ↦ ?_⟩
  · obtain ⟨c, hc, -⟩ := h.exists_chart hx₀ univ_mem
    exact ⟨c, hc⟩
  · obtain ⟨c, rfl⟩ := h x₀ hx₀
    exact c.toLipschitzClass.isLocalSupergraph_center

end Existence

end PDEResLib
