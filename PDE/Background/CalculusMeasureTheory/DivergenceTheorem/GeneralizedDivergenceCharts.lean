import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.OrderClosed
import PDE.Background.CalculusMeasureTheory.GraphHausdorffMeasure.RnGraphHausdorffMeasure

/-!
# Divergence theorem in ℝⁿ — cylinder charts and outward normals

First part of `GeneralizedDivergence` (split for file size; no statement was changed):
coordinates `horiz`/`vert`, subgraphs and cylinders, `CylinderChart`, `HasC1Boundary`,
the graph normal `unitNormal` and the geometric characterization `IsOutwardNormal`.

The area-formula vocabulary (`EM`, `EN`, `graphMap`, `graph`, `jac`, `area_formula`, …) is
imported from `GraphHausdorffMeasure/RnGraphHausdorffMeasure` (namespace
`GeneralizedGraphFull`) and re-exported below under `GeneralizedDivergenceStandalone`, so
that every name `GeneralizedDivergenceStandalone.X` of the former inlined copy still resolves.
-/

noncomputable section

namespace GeneralizedDivergenceStandalone

/- Re-export of the area formula for C¹ graphs (formerly inlined in this file). -/
export GeneralizedGraphFull (EM EN norm_toLp_sq norm_fst_le_norm_toLp abs_snd_le_norm_toLp
  norm_toLp_le graphMap graph jac graphMap_sub one_le_jac jac_pos continuousOn_jac
  norm_graphMap_sub_sq norm_le_norm_graphMap_sub graphMap_injective continuousOn_graphMap
  affGraphMap affGraphLin gram_det affGraphLinₗ affGraphLinₗ_apply affGraphLinₗ_injective
  affine_area tangentMap tangentMap_sub taylor_estimate biLipschitz_sandwich
  local_area_estimate closedCube convex_closedCube closedCube_subset_closedBall
  isCompact_closedCube volume_closedCube openCube openCube_subset_closedCube isOpen_openCube
  volume_openCube volume_frontier_closedCube interior_closedCube_subset dyadic_decomposition
  exists_lipschitzOnWith_graphMap graph_null_of_volume_null cube_area area_formula)

/-
=== GeneralizedDivergence.Setup ===

# Divergence theorem in ℝⁿ — setup (paper §2, "Understanding the theorem")

Ambient space and graph vocabulary are inherited from the completed
GeneralizedGraph project.  Throughout, `m` is the *boundary* dimension
and `n = m + 1` the ambient dimension:

* `EM m = EuclideanSpace ℝ (Fin m)` is the base ℝᵐ = ℝⁿ⁻¹;
* `EN m = WithLp 2 (EM m × ℝ)` is the ambient ℝᵐ⁺¹ = ℝⁿ, the ℓ²-product
  of the base with a vertical line, keeping the horizontal/vertical
  split `x = (x', xₙ)` visible in the type;
* `graphMap`, `graph`, `jac` are GeneralizedGraph's graph vocabulary.

This file adds the divergence-specific vocabulary from
`V2DivergenceProof.tex`, now in arbitrary dimension:

* `horiz`/`vert` — the coordinate split `x = (x', xₙ)`;
* `subgraphSet`, `cylinder` — the strict subgraph `{xₙ < g x'}` and the
  graph cylinder `{|x'| < r, |xₙ - g x'| < ht}` (paper proof step 2);
* `CylinderChart` — a local boundary description: after the rigid motion
  `T`, inside the cylinder, `Ω` is the strict subgraph of `g` and `∂Ω`
  is the graph (the paper's three displayed implications);
* `HasC1Boundary` — "Ω̄ has C¹ boundary" (paper's meaning of the
  hypothesis, made precise in proof step 2);
* `unitNormal` — the outward unit normal `(-∇g, 1)/√(1+|∇g|²)` of a
  graph (paper §2.2), and the predicate `IsOutwardNormal` for a normal
  field on `∂Ω`.

The outward normal is *characterized geometrically* (unit length,
orthogonal to the tangent cone of `∂Ω`, exits `Ω̄` forward and enters
`Ω` backward — paper §2.2's "perpendicular to the surface" and
"checking it points outward").  The two key facts proven here:

* `isOutwardNormalAt_chart` — the graph normal of any chart satisfies
  the characterization;
* `IsOutwardNormalAt.eq_chart_normal` — the characterization pins the
  vector down uniquely, so any outward normal field agrees with every
  chart's graph normal on the chart's patch.

Design note: this is the `n`-dimensional development the paper is
actually written for.  The ℝ³ special case lives in the companion
`DivergenceTheorem` project; every proof here is the same argument with
the planar base ℝ² replaced by `EM m` — the ℓ²-Pythagoras identity for
the product norm does all the dimension-independent work.
-/

section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology

variable {m : ℕ}

/-! ### Coordinates -/

/-- Horizontal part `x'` of `x = (x', xₙ) ∈ ℝⁿ`. -/
def horiz (x : (EN m)) : (EM m) := (WithLp.ofLp x).1

/-- Vertical part `xₙ` of `x = (x', xₙ) ∈ ℝⁿ`. -/
def vert (x : (EN m)) : ℝ := (WithLp.ofLp x).2

@[simp] lemma horiz_toLp (z : (EM m)) (a : ℝ) : horiz (WithLp.toLp 2 (z, a)) = z := rfl

@[simp] lemma vert_toLp (z : (EM m)) (a : ℝ) : vert (WithLp.toLp 2 (z, a)) = a := rfl

@[simp] lemma horiz_graphMap (g : (EM m) → ℝ) (z : (EM m)) : horiz (graphMap g z) = z := rfl

@[simp] lemma vert_graphMap (g : (EM m) → ℝ) (z : (EM m)) : vert (graphMap g z) = g z := rfl

@[simp] lemma toLp_horiz_vert (x : (EN m)) : WithLp.toLp 2 (horiz x, vert x) = x := rfl

@[simp] lemma horiz_add (x y : (EN m)) : horiz (x + y) = horiz x + horiz y := rfl

@[simp] lemma vert_add (x y : (EN m)) : vert (x + y) = vert x + vert y := rfl

@[simp] lemma horiz_sub (x y : (EN m)) : horiz (x - y) = horiz x - horiz y := rfl

@[simp] lemma vert_sub (x y : (EN m)) : vert (x - y) = vert x - vert y := rfl

@[simp] lemma horiz_smul (t : ℝ) (x : (EN m)) : horiz (t • x) = t • horiz x := rfl

@[simp] lemma vert_smul (t : ℝ) (x : (EN m)) : vert (t • x) = t * vert x := rfl

@[simp] lemma horiz_neg (x : (EN m)) : horiz (-x) = -horiz x := rfl

@[simp] lemma vert_neg (x : (EN m)) : vert (-x) = -vert x := rfl

/-- Extensionality for `(EN m)` in the `horiz`/`vert` coordinates. -/
lemma EN_ext {x y : (EN m)} (h1 : horiz x = horiz y) (h2 : vert x = vert y) :
    x = y := by
  have h : WithLp.ofLp x = WithLp.ofLp y := Prod.ext h1 h2
  exact congrArg (WithLp.toLp 2) h

lemma continuous_horiz : Continuous (horiz : EN m → EM m) :=
  continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (EM m) ℝ)

lemma continuous_vert : Continuous (vert : EN m → ℝ) :=
  continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (EM m) ℝ)

lemma continuous_graphMap {g : (EM m) → ℝ} (hg : Continuous g) :
    Continuous (graphMap g) :=
  (WithLp.prod_continuous_toLp 2 (EM m) ℝ).comp (continuous_id.prodMk hg)

/-- Pythagoras in the `horiz`/`vert` coordinates (GeneralizedGraph's
`norm_toLp_sq` re-read through the projections). -/
lemma norm_sq_eq (x : (EN m)) : ‖x‖ ^ 2 = ‖horiz x‖ ^ 2 + (vert x) ^ 2 := by
  conv_lhs => rw [← toLp_horiz_vert x]
  exact norm_toLp_sq _ _

/-- The real inner product in the `horiz`/`vert` coordinates. -/
lemma inner_eq (x y : (EN m)) :
    ⟪x, y⟫ = ⟪horiz x, horiz y⟫ + vert x * vert y := by
  rw [WithLp.prod_inner_apply (𝕜 := ℝ) x y]
  congr 1
  exact mul_comm _ _

/-! ### Subgraphs and cylinders (paper proof step 2) -/

/-- The strict subgraph `Σ_g = {x : xₙ < g x'}` — the region strictly
below the graph of `g`. -/
def subgraphSet (g : (EM m) → ℝ) : Set (EN m) := {x | vert x < g (horiz x)}

/-- The open graph cylinder `{x : |x'| < r and |xₙ - g x'| < ht}`
(the paper's neighborhood `U` from proof step 2, before the rigid
motion). -/
def cylinder (g : (EM m) → ℝ) (r ht : ℝ) : Set (EN m) :=
  {x | ‖horiz x‖ < r ∧ |vert x - g (horiz x)| < ht}

lemma isOpen_subgraphSet {g : (EM m) → ℝ} (hg : Continuous g) :
    IsOpen (subgraphSet g) :=
  isOpen_lt continuous_vert (hg.comp continuous_horiz)

lemma isOpen_cylinder {g : (EM m) → ℝ} (hg : Continuous g) (r ht : ℝ) :
    IsOpen (cylinder g r ht) := by
  have h1 : IsOpen {x : (EN m) | ‖horiz x‖ < r} :=
    isOpen_lt (continuous_norm.comp continuous_horiz) continuous_const
  have h2 : IsOpen {x : (EN m) | |vert x - g (horiz x)| < ht} :=
    isOpen_lt (continuous_vert.sub (hg.comp continuous_horiz)).abs continuous_const
  exact h1.inter h2

lemma graphMap_mem_cylinder {g : (EM m) → ℝ} {r ht : ℝ} (hht : 0 < ht) {z : (EM m)}
    (hz : z ∈ Metric.ball (0 : (EM m)) r) :
    graphMap g z ∈ cylinder g r ht := by
  refine ⟨by simpa [mem_ball_zero_iff] using hz, by simpa using hht⟩

/-- The graph piece inside a cylinder is the graph over the disk:
`{x ∈ cylinder : xₙ = g x'} = Φ_g '' B(0, r)` (for `0 < ht`). -/
lemma cylinder_inter_graph {g : (EM m) → ℝ} {r ht : ℝ} (hht : 0 < ht) :
    cylinder g r ht ∩ {x | vert x = g (horiz x)}
      = graph g (Metric.ball (0 : (EM m)) r) := by
  ext x
  constructor
  · rintro ⟨⟨hr, -⟩, hx⟩
    refine ⟨horiz x, by simpa [mem_ball_zero_iff] using hr, ?_⟩
    show WithLp.toLp 2 (horiz x, g (horiz x)) = x
    rw [← hx]
    exact toLp_horiz_vert x
  · rintro ⟨z, hz, rfl⟩
    exact ⟨graphMap_mem_cylinder hht hz, by simp⟩

/-! ### C¹ boundary charts (paper proof step 2) -/

/-- A cylinder chart for `Ω`: a rigid motion `T` and a globally-C¹
function `g` such that, inside the cylinder of radius `r` and height
`ht` around the graph, the three displayed implications of the paper's
proof step 2 hold — on the graph lies `∂Ω`, strictly below lies `Ω`,
strictly above lies the complement of `Ω`.

The chart's neighborhood in space is `c.U = T '' cylinder`. -/
structure CylinderChart (Ω : Set (EN m)) where
  /-- The rigid motion (rotation + translation + possibly a reflection). -/
  T : (EN m) ≃ᵃⁱ[ℝ] (EN m)
  /-- The boundary is locally the graph of `g`. -/
  g : (EM m) → ℝ
  /-- Radius of the cylinder. -/
  r : ℝ
  /-- Half-height of the cylinder. -/
  ht : ℝ
  hr : 0 < r
  hht : 0 < ht
  /-- `g` is C¹ on all of ℝⁿ⁻¹ (the paper's `g : ℝ^{n-1} → ℝ` C¹). -/
  hg : ContDiff ℝ 1 g
  /-- `xₙ = g x'  ⟹  T x ∈ ∂Ω` inside the cylinder. -/
  mem_frontier : ∀ x ∈ cylinder g r ht, vert x = g (horiz x) → T x ∈ frontier Ω
  /-- `xₙ < g x'  ⟹  T x ∈ Ω` inside the cylinder. -/
  mem_inside : ∀ x ∈ cylinder g r ht, vert x < g (horiz x) → T x ∈ Ω
  /-- `xₙ > g x'  ⟹  T x ∉ Ω` inside the cylinder. -/
  mem_outside : ∀ x ∈ cylinder g r ht, g (horiz x) < vert x → T x ∉ Ω

variable {Ω : Set (EN m)}

namespace CylinderChart

/-- The chart's neighborhood in space: the image of the cylinder under
the rigid motion. -/
def U (c : CylinderChart Ω) : Set (EN m) := c.T '' cylinder c.g c.r c.ht

lemma isOpen_U (c : CylinderChart Ω) : IsOpen c.U :=
  c.T.toHomeomorph.isOpen_image.mpr (isOpen_cylinder c.hg.continuous _ _)

/-- The rigid motion applied to a translated point:
`T(p + w) = T p + T₀ w`. -/
lemma map_add (c : CylinderChart Ω) (p w : (EN m)) :
    c.T (p + w) = c.T p + c.T.linearIsometryEquiv w := by
  simpa [add_comm] using c.T.map_vadd p w

lemma map_sub (c : CylinderChart Ω) (p w : (EN m)) :
    c.T (p - w) = c.T p - c.T.linearIsometryEquiv w := by
  rw [sub_eq_add_neg, sub_eq_add_neg, c.map_add p (-w), map_neg]

/-- The open upper region of a chart's cylinder is disjoint from the
closure of `Ω` (strengthens `mem_outside` from `Ω` to `Ω̄`, which is
what the frontier computation and the ray lemmas need). -/
lemma image_upper_disjoint_closure (c : CylinderChart Ω) :
    Disjoint (c.T '' (cylinder c.g c.r c.ht ∩ {x | c.g (horiz x) < vert x}))
      (closure Ω) := by
  set W := cylinder c.g c.r c.ht ∩ {x : (EN m) | c.g (horiz x) < vert x} with hW
  have hWopen : IsOpen W :=
    (isOpen_cylinder c.hg.continuous _ _).inter
      (isOpen_lt (c.hg.continuous.comp continuous_horiz) continuous_vert)
  have hTW : IsOpen (c.T '' W) := c.T.toHomeomorph.isOpen_image.mpr hWopen
  have hsub : Ω ⊆ (c.T '' W)ᶜ := by
    intro w hw
    rintro ⟨y, ⟨hyc, hyg⟩, rfl⟩
    exact c.mem_outside y hyc hyg hw
  have hcl : closure Ω ⊆ (c.T '' W)ᶜ :=
    closure_minimal hsub hTW.isClosed_compl
  exact Set.disjoint_left.mpr fun x hx hx' => hcl hx' hx

/-- Inside the chart, the boundary is exactly the (moved) graph over the
disk: `∂Ω ∩ c.U = T '' (Φ_g '' B(0, r))`.  The paper states only the
`⟸` implications; `⟹` follows because the three cases partition the
cylinder while `Ω`, `∂Ω`, exterior partition space (`Ω` open). -/
lemma frontier_inter_U (hΩ : IsOpen Ω) (c : CylinderChart Ω) :
    frontier Ω ∩ c.U = c.T '' graph c.g (Metric.ball (0 : (EM m)) c.r) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hxf, y, hy, rfl⟩
    rcases lt_trichotomy (vert y) (c.g (horiz y)) with h | h | h
    · exact absurd (c.mem_inside y hy h) (hΩ.frontier_eq ▸ hxf).2
    · rw [← cylinder_inter_graph c.hht]
      exact ⟨y, ⟨hy, h⟩, rfl⟩
    · exact absurd (frontier_subset_closure hxf)
        (Set.disjoint_left.mp c.image_upper_disjoint_closure ⟨y, ⟨hy, h⟩, rfl⟩)
  · rintro x ⟨y, hy, rfl⟩
    rw [← cylinder_inter_graph c.hht] at hy
    exact ⟨c.mem_frontier y hy.1 hy.2, Set.mem_image_of_mem _ hy.1⟩

/-- Inside the chart, `Ω` is exactly the (moved) strict subgraph part of
the cylinder: `Ω ∩ c.U = T '' (Σ_g ∩ cylinder)`. -/
lemma inter_U (hΩ : IsOpen Ω) (c : CylinderChart Ω) :
    Ω ∩ c.U = c.T '' (subgraphSet c.g ∩ cylinder c.g c.r c.ht) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hxΩ, y, hy, rfl⟩
    refine ⟨y, ⟨?_, hy⟩, rfl⟩
    rcases lt_trichotomy (vert y) (c.g (horiz y)) with h | h | h
    · exact h
    · exact absurd hxΩ (hΩ.frontier_eq ▸ c.mem_frontier y hy h).2
    · exact absurd hxΩ (c.mem_outside y hy h)
  · rintro x ⟨y, ⟨hlt, hy⟩, rfl⟩
    exact ⟨c.mem_inside y hy hlt, Set.mem_image_of_mem _ hy⟩

end CylinderChart

/-- **The C¹-boundary hypothesis** (paper: "Ω̄ has C¹ boundary", made
precise in proof step 2): every boundary point admits a cylinder
chart. -/
def HasC1Boundary (Ω : Set (EN m)) : Prop :=
  ∀ x₀ ∈ frontier Ω, ∃ c : CylinderChart Ω, x₀ ∈ c.U

/-- The boundary of a bounded set is compact (closed and bounded). -/
lemma isCompact_frontier (hb : Bornology.IsBounded Ω) :
    IsCompact (frontier Ω) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    (hb.closure.subset frontier_subset_closure)

/-! ### The outward unit normal (paper §2.2) -/

/-- The upward unit normal of the graph of `g` at the point above `z`:
`ν = (-∇g, 1)/√(1 + |∇g|²)`.  The normalizing factor is exactly
GeneralizedGraph's Jacobian `jac g z`. -/
def unitNormal (g : (EM m) → ℝ) (z : (EM m)) : (EN m) :=
  (jac g z)⁻¹ • (WithLp.toLp 2 (-gradient g z, 1) : (EN m))

lemma horiz_unitNormal (g : (EM m) → ℝ) (z : (EM m)) :
    horiz (unitNormal g z) = -((jac g z)⁻¹ • gradient g z) := by
  simp [unitNormal]

lemma vert_unitNormal (g : (EM m) → ℝ) (z : (EM m)) :
    vert (unitNormal g z) = (jac g z)⁻¹ := by
  simp [unitNormal]

/-- The gradient and the Fréchet derivative have the same norm (the
gradient is the Riesz representative). -/
lemma norm_gradient_eq (g : (EM m) → ℝ) (z : (EM m)) :
    ‖gradient g z‖ = ‖fderiv ℝ g z‖ := by
  rw [gradient]
  exact (InnerProductSpace.toDual ℝ (EM m)).symm.norm_map _

/-- `⟪∇g, w⟫ = Dg(w)` (the defining property of the gradient). -/
lemma inner_gradient_eq (g : (EM m) → ℝ) (z : (EM m)) (w : (EM m)) :
    ⟪gradient g z, w⟫ = fderiv ℝ g z w := by
  rw [gradient]
  exact InnerProductSpace.toDual_symm_apply

/-- `J² = 1 + ‖∇g‖²`. -/
lemma jac_sq (g : (EM m) → ℝ) (z : (EM m)) :
    jac g z ^ 2 = 1 + ‖gradient g z‖ ^ 2 := by
  rw [jac, Real.sq_sqrt (by positivity), norm_gradient_eq]

/-- The graph normal is a unit vector (paper §2.2, "divide by its
length"; no differentiability hypothesis is needed since `jac` and
`gradient` are built from the same junk-valued `fderiv`). -/
lemma norm_unitNormal (g : (EM m) → ℝ) (z : (EM m)) : ‖unitNormal g z‖ = 1 := by
  have hpos : 0 < jac g z := jac_pos z
  have hsq : ‖(WithLp.toLp 2 (-gradient g z, 1) : (EN m))‖ ^ 2 = jac g z ^ 2 := by
    rw [norm_toLp_sq, norm_neg, jac_sq]
    ring
  have hnorm : ‖(WithLp.toLp 2 (-gradient g z, 1) : (EN m))‖ = jac g z := by
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hpos.le] at h
  rw [unitNormal, norm_smul, hnorm, norm_inv, Real.norm_eq_abs,
    abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

/-- The inner product of the graph normal with a graph-tangent direction
`(w, Dg·w)` vanishes — the algebraic heart of "perpendicular to the
surface" (paper §2.2). -/
lemma inner_unitNormal_graphDir (g : (EM m) → ℝ) (z : (EM m)) (w : (EM m)) :
    ⟪unitNormal g z, (WithLp.toLp 2 (w, fderiv ℝ g z w) : (EN m))⟫ = 0 := by
  rw [inner_eq, horiz_unitNormal, vert_unitNormal]
  simp only [horiz_toLp, vert_toLp, inner_neg_left, real_inner_smul_left,
    inner_gradient_eq]
  ring

/-- **The geometric characterization of the outward unit normal at a
boundary point** (paper §2.2): unit length, orthogonal to every tangent
direction of `∂Ω` at `x`, leaving `Ω̄` in the forward direction and
entering `Ω` in the backward direction. -/
def IsOutwardNormalAt (Ω : Set (EN m)) (x v : (EN m)) : Prop :=
  ‖v‖ = 1 ∧
  (∀ y ∈ tangentConeAt ℝ (frontier Ω) x, ⟪v, y⟫ = 0) ∧
  (∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • v ∉ closure Ω) ∧
  (∀ᶠ t in 𝓝[>] (0 : ℝ), x - t • v ∈ Ω)

/-- A choice of outward unit normal at every boundary point.  The main
theorem is stated for an arbitrary such field. -/
def IsOutwardNormal (Ω : Set (EN m)) (ν : (EN m) → (EN m)) : Prop :=
  ∀ x ∈ frontier Ω, IsOutwardNormalAt Ω x (ν x)

section NormalTheory

variable (c : CylinderChart Ω) {z : (EM m)}

/-- The vertical overshoot (or undershoot) of the normal ray: for `ε = ±1`, the
point `Φz + t·(ε·ν)` stays in the cylinder and lies strictly above
(`ε = 1`) resp. strictly below (`ε = -1`) the graph for small `t > 0` —
the height difference has slope `ε²·J = J > 0` at `t = 0` (the paper's
"checking it points outward" Taylor computation). -/
private lemma eventually_ray_side (hz : z ∈ Metric.ball (0 : (EM m)) c.r)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      graphMap c.g z + t • (ε • unitNormal c.g z) ∈ cylinder c.g c.r c.ht ∧
      0 < ε * (vert (graphMap c.g z + t • (ε • unitNormal c.g z))
        - c.g (horiz (graphMap c.g z + t • (ε • unitNormal c.g z)))) := by
  have hdiff : DifferentiableAt ℝ c.g z := (c.hg.differentiable one_ne_zero) z
  have hJ : 0 < jac c.g z := jac_pos z
  set ν := unitNormal c.g z with hν
  set q : ℝ → (EN m) := fun t => graphMap c.g z + t • (ε • ν) with hq
  have hq0 : q 0 = graphMap c.g z := by simp [hq]
  have hqcont : Continuous q :=
    continuous_const.add (continuous_id.smul continuous_const)
  -- (1) eventually in the (open) cylinder
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), q t ∈ cylinder c.g c.r c.ht := by
    have h0 : graphMap c.g z ∈ cylinder c.g c.r c.ht :=
      graphMap_mem_cylinder c.hht hz
    have ht : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 (graphMap c.g z)) := by
      have := (hqcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      rwa [hq0] at this
    exact ht.eventually_mem
      ((isOpen_cylinder c.hg.continuous _ _).mem_nhds h0)
  -- (2) the signed height overshoot φ has derivative J > 0 at 0
  set φ : ℝ → ℝ := fun t => ε * (vert (q t) - c.g (horiz (q t))) with hφ
  have hφ0 : φ 0 = 0 := by simp [hφ, hq0]
  have hvert : ∀ t, vert (q t) = c.g z + t * (ε * (jac c.g z)⁻¹) := by
    intro t
    simp [hq, vert_unitNormal, hν]
  have hhoriz : ∀ t, horiz (q t)
      = z + t • (ε • -((jac c.g z)⁻¹ • gradient c.g z)) := by
    intro t
    simp [hq, horiz_unitNormal, hν]
  have hφd : HasDerivAt φ (jac c.g z) 0 := by
    set b : (EM m) := ε • -((jac c.g z)⁻¹ • gradient c.g z) with hb
    have hc : HasDerivAt (fun t : ℝ => z + t • b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add z
    have hf' : HasFDerivAt c.g (fderiv ℝ c.g z) (z + (0 : ℝ) • b) := by
      simpa using hdiff.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => c.g (horiz (q t)))
        (fderiv ℝ c.g z b) 0 := by
      have h := hf'.comp_hasDerivAt (0 : ℝ) hc
      refine HasDerivAt.congr_of_eventuallyEq h (Eventually.of_forall fun t => ?_)
      show c.g (horiz (q t)) = c.g (z + t • b)
      rw [hhoriz t]
    have hv : HasDerivAt (fun t : ℝ => vert (q t)) (ε * (jac c.g z)⁻¹) 0 := by
      refine HasDerivAt.congr_of_eventuallyEq ?_ (Eventually.of_forall hvert)
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ε * (jac c.g z)⁻¹)).const_add (c.g z)
    have hd := (hv.sub hcomp).const_mul ε
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hDg : fderiv ℝ c.g z b
        = -(ε * ((jac c.g z)⁻¹ * ‖gradient c.g z‖ ^ 2)) := by
      rw [hb, map_smul, map_neg, map_smul, ← inner_gradient_eq,
        real_inner_self_eq_norm_sq]
      simp only [smul_eq_mul]
      ring
    have harith : ε * (ε * (jac c.g z)⁻¹
        - -(ε * ((jac c.g z)⁻¹ * ‖gradient c.g z‖ ^ 2))) = jac c.g z := by
      have hJsq := jac_sq c.g z
      field_simp
      nlinarith [hJ, hJsq]
    rw [hDg] at hd
    rwa [harith] at hd
  -- positive slope at 0 with φ 0 = 0 forces positivity on the right
  have hslope : Tendsto (fun t => φ t / t) (𝓝[>] (0 : ℝ)) (𝓝 (jac c.g z)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hφd
    have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono _ fun t ht => ne_of_gt ht
    refine (h.mono_left hsub).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [slope_def_field, hφ0]
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < φ t := by
    filter_upwards [hslope.eventually_mem (Ioi_mem_nhds (half_lt_self hJ)),
      self_mem_nhdsWithin] with t hs ht
    have h1 : 0 < φ t / t := lt_trans (half_pos hJ) hs
    have h2 := mul_pos h1 (show (0:ℝ) < t from ht)
    rwa [div_mul_cancel₀ _ (ne_of_gt ht)] at h2
  filter_upwards [hmem, hpos] with t h1 h2 using ⟨h1, h2⟩

/-- Forward normal ray exits the closure of `Ω`. -/
private lemma eventually_ray_outside (hz : z ∈ Metric.ball (0 : (EM m)) c.r) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c.T (graphMap c.g z + t • unitNormal c.g z) ∉ closure Ω := by
  filter_upwards [eventually_ray_side c hz 1 (Or.inl rfl)] with t ht
  obtain ⟨hcyl, hup⟩ := ht
  simp only [one_smul, one_mul] at hcyl hup
  intro hcl
  exact Set.disjoint_left.mp c.image_upper_disjoint_closure
    ⟨_, ⟨hcyl, by simpa using sub_pos.mp hup⟩, rfl⟩ hcl

/-- Backward normal ray enters `Ω`. -/
private lemma eventually_ray_inside (hz : z ∈ Metric.ball (0 : (EM m)) c.r) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c.T (graphMap c.g z - t • unitNormal c.g z) ∈ Ω := by
  filter_upwards [eventually_ray_side c hz (-1) (Or.inr rfl)] with t ht
  obtain ⟨hcyl, hup⟩ := ht
  have heq : graphMap c.g z + t • ((-1 : ℝ) • unitNormal c.g z)
      = graphMap c.g z - t • unitNormal c.g z := by
    simp [sub_eq_add_neg]
  rw [heq] at hcyl hup
  refine c.mem_inside _ hcyl ?_
  nlinarith [hup]

/-- Every graph-tangent direction `T₀(w, Dg·w)` lies in the tangent cone
of `∂Ω` at the corresponding boundary point. -/
private lemma graphDir_mem_tangentCone (hz : z ∈ Metric.ball (0 : (EM m)) c.r)
    (w : (EM m)) :
    c.T.linearIsometryEquiv (WithLp.toLp 2 (w, fderiv ℝ c.g z w))
      ∈ tangentConeAt ℝ (frontier Ω) (c.T (graphMap c.g z)) := by
  have hdiff : DifferentiableAt ℝ c.g z := (c.hg.differentiable one_ne_zero) z
  set t : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹ with ht
  have htpos : ∀ n, 0 < t n := fun n => by positivity
  have ht0 : Tendsto t atTop (𝓝 0) := by
    rw [ht]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  set zn : ℕ → (EM m) := fun n => z + t n • w with hzn
  have hzn0 : Tendsto zn atTop (𝓝 z) := by
    have hc : Continuous fun s : ℝ => s • w := by fun_prop
    have h : Tendsto (fun n => t n • w) atTop (𝓝 (0 : EM m)) := by
      have h2 := (hc.tendsto 0).comp ht0
      rw [zero_smul] at h2
      exact h2
    simpa using tendsto_const_nhds.add h
  refine mem_tangentConeAt_of_seq atTop (fun n => (t n)⁻¹)
    (fun n => c.T.linearIsometryEquiv (graphMap c.g (zn n) - graphMap c.g z))
    ?_ ?_ ?_
  · -- d n → 0
    have hg : Tendsto (fun n => graphMap c.g (zn n)) atTop (𝓝 (graphMap c.g z)) :=
      ((continuous_graphMap c.hg.continuous).tendsto z).comp hzn0
    have h := hg.sub (tendsto_const_nhds (x := graphMap c.g z))
    rw [sub_self] at h
    have h2 := (c.T.linearIsometryEquiv.continuous.tendsto' 0 0 (map_zero _)).comp h
    exact h2
  · -- x + d n ∈ frontier Ω eventually
    have hball : ∀ᶠ n in atTop, zn n ∈ Metric.ball (0 : (EM m)) c.r :=
      hzn0.eventually_mem (Metric.isOpen_ball.mem_nhds hz)
    filter_upwards [hball] with n hn
    have heq : c.T (graphMap c.g z) + c.T.linearIsometryEquiv
        (graphMap c.g (zn n) - graphMap c.g z) = c.T (graphMap c.g (zn n)) := by
      rw [← c.map_add]
      congr 1
      abel
    rw [heq]
    exact c.mem_frontier _ (graphMap_mem_cylinder c.hht hn) (by simp)
  · -- (t n)⁻¹ • d n → T₀ (w, Dg w)
    have key : ∀ n, (t n)⁻¹ • (graphMap c.g (zn n) - graphMap c.g z)
        = (WithLp.toLp 2 ((t n)⁻¹ • (zn n - z), (c.g (zn n) - c.g z) / t n) : (EN m)) := by
      intro n
      rw [div_eq_inv_mul]
      rfl
    have hzsub : ∀ n, (t n)⁻¹ • (zn n - z) = w := by
      intro n
      rw [hzn]
      simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (htpos n).ne', one_smul]
    have hslope : Tendsto (fun n => (c.g (zn n) - c.g z) / t n) atTop
        (𝓝 (fderiv ℝ c.g z w)) := by
      have hd : HasDerivAt (fun s : ℝ => c.g (z + s • w)) (fderiv ℝ c.g z w) 0 := by
        have hc : HasDerivAt (fun s : ℝ => z + s • w) w 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
        have hf' : HasFDerivAt c.g (fderiv ℝ c.g z) (z + (0 : ℝ) • w) := by
          simpa using hdiff.hasFDerivAt
        exact hf'.comp_hasDerivAt (0 : ℝ) hc
      have hs := hasDerivAt_iff_tendsto_slope.mp hd
      have htne : Tendsto t atTop (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨ht0, Eventually.of_forall fun n => (htpos n).ne'⟩
      have h := hs.comp htne
      refine h.congr fun n => ?_
      simp [slope_def_field, hzn]
    have hcont : Continuous fun p : ℝ => (WithLp.toLp 2 (w, p) : (EN m)) :=
      (WithLp.prod_continuous_toLp 2 (EM m) ℝ).comp (continuous_const.prodMk continuous_id)
    have h := (c.T.linearIsometryEquiv.continuous.tendsto _).comp
      ((hcont.tendsto _).comp hslope)
    refine h.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [← map_smul, key n, hzsub n]

/-- Tangent vectors of `∂Ω` at a chart point are (moved) graph-tangent:
transported back through the rigid motion, their vertical component is
`Dg` of their horizontal component. -/
private lemma tangent_flat (hΩ : IsOpen Ω) (hz : z ∈ Metric.ball (0 : (EM m)) c.r)
    {y : (EN m)} (hy : y ∈ tangentConeAt ℝ (frontier Ω) (c.T (graphMap c.g z))) :
    vert (c.T.linearIsometryEquiv.symm y)
      = fderiv ℝ c.g z (horiz (c.T.linearIsometryEquiv.symm y)) := by
  have hdiff : DifferentiableAt ℝ c.g z := (c.hg.differentiable one_ne_zero) z
  obtain ⟨α, l, hl, cs, d, hd0, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hy
  set T₀ := c.T.linearIsometryEquiv with hT₀
  set d' : α → (EN m) := fun n => T₀.symm (d n) with hd'
  have hd'0 : Tendsto d' l (𝓝 0) := by
    have h := (T₀.symm.continuous.tendsto 0).comp hd0
    simp only [map_zero] at h
    convert h
    ext n
    rw [hd']
    rfl
  have hcd' : Tendsto (fun n => cs n • d' n) l (𝓝 (T₀.symm y)) := by
    have h := (T₀.symm.continuous.tendsto y).comp hcd
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, hd', map_smul]
  -- eventually the perturbed point sits on the graph piece of the chart
  have hgraph : ∀ᶠ n in l, vert (d' n) = c.g (z + horiz (d' n)) - c.g z := by
    have hcyl : ∀ᶠ n in l, graphMap c.g z + d' n ∈ cylinder c.g c.r c.ht := by
      have h0 : graphMap c.g z ∈ cylinder c.g c.r c.ht :=
        graphMap_mem_cylinder c.hht hz
      have htend : Tendsto (fun n => graphMap c.g z + d' n) l (𝓝 (graphMap c.g z)) := by
        simpa using (tendsto_const_nhds (x := graphMap c.g z)).add hd'0
      exact htend.eventually_mem
        ((isOpen_cylinder c.hg.continuous _ _).mem_nhds h0)
    filter_upwards [hds, hcyl] with n hn hcn
    have hTd : c.T (graphMap c.g z) + d n = c.T (graphMap c.g z + d' n) := by
      rw [c.map_add]
      simp only [hd', hT₀, LinearIsometryEquiv.apply_symm_apply]
    rw [hTd] at hn
    have hmem : c.T (graphMap c.g z + d' n) ∈ frontier Ω ∩ c.U :=
      ⟨hn, Set.mem_image_of_mem _ hcn⟩
    rw [c.frontier_inter_U hΩ] at hmem
    obtain ⟨p, hp, hEq⟩ := hmem
    have hpe : graphMap c.g z + d' n = p := (c.T.injective hEq).symm
    obtain ⟨ζ, -, rfl⟩ := hp
    have hh : z + horiz (d' n) = ζ := by
      have := congrArg horiz hpe
      simpa using this
    have hv : c.g z + vert (d' n) = c.g ζ := by
      have := congrArg vert hpe
      simpa using this
    rw [← hh] at hv
    linarith
  -- pass to the limit using differentiability of g at z
  have hw : Tendsto (fun n => cs n • horiz (d' n)) l (𝓝 (horiz (T₀.symm y))) := by
    have h := (continuous_horiz.tendsto _).comp hcd'
    refine h.congr fun n => ?_
    simp
  have hlittle : (fun w : (EM m) => c.g (z + w) - c.g z - fderiv ℝ c.g z w)
      =o[𝓝 0] fun w => w := by
    simpa using hasFDerivAt_iff_isLittleO_nhds_zero.mp hdiff.hasFDerivAt
  have hw0 : Tendsto (fun n => horiz (d' n)) l (𝓝 0) := by
    have h := (continuous_horiz.tendsto _).comp hd'0
    exact h
  have hro : Tendsto (fun n => cs n •
      (c.g (z + horiz (d' n)) - c.g z - fderiv ℝ c.g z (horiz (d' n)))) l (𝓝 0) := by
    have h1 : (fun n => c.g (z + horiz (d' n)) - c.g z - fderiv ℝ c.g z (horiz (d' n)))
        =o[l] fun n => horiz (d' n) := hlittle.comp_tendsto hw0
    have h2 := (Asymptotics.isBigO_refl cs l).smul_isLittleO h1
    have h3 : (fun n => cs n • horiz (d' n)) =O[l] fun _ => (1 : ℝ) :=
      hw.isBigO_one ℝ
    have h4 := h2.trans_isBigO h3
    rw [Asymptotics.isLittleO_one_iff] at h4
    exact h4
  have hDgw : Tendsto (fun n => fderiv ℝ c.g z (cs n • horiz (d' n))) l
      (𝓝 (fderiv ℝ c.g z (horiz (T₀.symm y)))) :=
    ((fderiv ℝ c.g z).continuous.tendsto _).comp hw
  have hv : Tendsto (fun n => cs n • vert (d' n)) l (𝓝 (vert (T₀.symm y))) := by
    have h := (continuous_vert.tendsto _).comp hcd'
    refine h.congr fun n => ?_
    simp
  have hv' : Tendsto (fun n => cs n • vert (d' n)) l
      (𝓝 (fderiv ℝ c.g z (horiz (T₀.symm y)))) := by
    have hsplit : (fun n => cs n • vert (d' n))
        =ᶠ[l] fun n => fderiv ℝ c.g z (cs n • horiz (d' n))
          + cs n • (c.g (z + horiz (d' n)) - c.g z - fderiv ℝ c.g z (horiz (d' n))) := by
      filter_upwards [hgraph] with n hn
      rw [hn]
      simp only [map_smul, smul_eq_mul]
      ring
    have h := hDgw.add hro
    rw [add_zero] at h
    exact Tendsto.congr' hsplit.symm h
  exact tendsto_nhds_unique hv hv'

/-- **The chart normal is an outward normal** (paper §2.2 in full): the
moved graph normal at any chart point satisfies the geometric
characterization. -/
theorem isOutwardNormalAt_chart (hΩ : IsOpen Ω) (c : CylinderChart Ω)
    {z : (EM m)} (hz : z ∈ Metric.ball (0 : (EM m)) c.r) :
    IsOutwardNormalAt Ω (c.T (graphMap c.g z))
      (c.T.linearIsometryEquiv (unitNormal c.g z)) := by
  refine ⟨by rw [c.T.linearIsometryEquiv.norm_map]; exact norm_unitNormal _ _,
    ?_, ?_, ?_⟩
  · -- orthogonal to the tangent cone
    intro y hy
    set T₀ := c.T.linearIsometryEquiv with hT₀
    have hflat := tangent_flat c hΩ hz hy
    have hy' : y = T₀ (WithLp.toLp 2 (horiz (T₀.symm y), vert (T₀.symm y))) := by
      rw [toLp_horiz_vert]
      simp
    rw [hy', T₀.inner_map_map, hflat]
    exact inner_unitNormal_graphDir c.g z _
  · -- forward ray exits Ω̄
    filter_upwards [eventually_ray_outside c hz] with t h
    rw [show c.T (graphMap c.g z) + t • c.T.linearIsometryEquiv (unitNormal c.g z)
        = c.T (graphMap c.g z + t • unitNormal c.g z) by rw [c.map_add, map_smul]]
    exact h
  · -- backward ray enters Ω
    filter_upwards [eventually_ray_inside c hz] with t h
    rw [show c.T (graphMap c.g z) - t • c.T.linearIsometryEquiv (unitNormal c.g z)
        = c.T (graphMap c.g z - t • unitNormal c.g z) by rw [c.map_sub, map_smul]]
    exact h

/-- **Uniqueness of the outward normal**: any vector satisfying the
geometric characterization at a chart point *is* the (moved) chart
normal.  The tangent-cone orthogonality forces `T₀⁻¹v = ±ν_g`; the
backward-ray condition kills the `−` sign (paper §2.2, "there are two
unit normals … we need to verify ours is the outward one"). -/
theorem IsOutwardNormalAt.eq_chart_normal (c : CylinderChart Ω)
    {z : (EM m)} (hz : z ∈ Metric.ball (0 : (EM m)) c.r) {v : (EN m)}
    (hv : IsOutwardNormalAt Ω (c.T (graphMap c.g z)) v) :
    v = c.T.linearIsometryEquiv (unitNormal c.g z) := by
  obtain ⟨hv1, hv2, -, hv4⟩ := hv
  have hJ : 0 < jac c.g z := jac_pos z
  set T₀ := c.T.linearIsometryEquiv with hT₀
  set w₀ := T₀.symm v with hw₀
  have hvw : v = T₀ w₀ := by simp [hw₀]
  -- orthogonality against all graph directions
  have horth : ∀ w' : (EM m),
      ⟪horiz w₀, w'⟫ + vert w₀ * fderiv ℝ c.g z w' = 0 := by
    intro w'
    have h := hv2 _ (graphDir_mem_tangentCone c hz w')
    rw [hvw, T₀.inner_map_map, inner_eq] at h
    simpa using h
  have hkey : horiz w₀ = -(vert w₀ • gradient c.g z) := by
    have hall : ∀ w' : (EM m), ⟪horiz w₀ + vert w₀ • gradient c.g z, w'⟫ = 0 := by
      intro w'
      rw [inner_add_left, real_inner_smul_left, inner_gradient_eq]
      exact horth w'
    have h0 : horiz w₀ + vert w₀ • gradient c.g z = 0 := by
      have h := hall (horiz w₀ + vert w₀ • gradient c.g z)
      exact inner_self_eq_zero.mp h
    linear_combination (norm := module) h0
  -- unit length pins |vert w₀| = J⁻¹
  have hnorm : ‖w₀‖ = 1 := by
    rw [hw₀, T₀.symm.norm_map]
    exact hv1
  have hvert_sq : (vert w₀) ^ 2 * jac c.g z ^ 2 = 1 := by
    have hns := norm_sq_eq w₀
    rw [hkey, norm_neg, norm_smul, hnorm, Real.norm_eq_abs] at hns
    have h : (1 : ℝ) ^ 2 = (vert w₀) ^ 2 * ‖gradient c.g z‖ ^ 2 + (vert w₀) ^ 2 := by
      rw [hns]
      rw [mul_pow, sq_abs]
    rw [jac_sq]
    nlinarith [h]
  have hvert : vert w₀ = (jac c.g z)⁻¹ ∨ vert w₀ = -(jac c.g z)⁻¹ := by
    have h : (vert w₀ * jac c.g z) ^ 2 = 1 ^ 2 := by
      rw [mul_pow]
      simpa using hvert_sq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h1 | h1
    · left
      field_simp at h1 ⊢
      linarith
    · right
      field_simp at h1 ⊢
      linarith
  rcases hvert with hpos | hneg
  · -- the positive sign: w₀ is the graph normal
    rw [hvw]
    congr 1
    refine EN_ext ?_ ?_
    · rw [hkey, hpos, horiz_unitNormal]
    · rw [hpos, vert_unitNormal]
  · -- the negative sign contradicts the backward-ray condition
    exfalso
    have hw₀eq : w₀ = -unitNormal c.g z := by
      refine EN_ext ?_ ?_
      · rw [hkey, hneg, horiz_neg, horiz_unitNormal]
        simp [neg_smul]
      · rw [hneg, vert_neg, vert_unitNormal]
    have hback : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        c.T (graphMap c.g z + t • unitNormal c.g z) ∈ Ω := by
      have h := hv4
      refine h.mono fun t ht => ?_
      have heq : c.T (graphMap c.g z) - t • v
          = c.T (graphMap c.g z + t • unitNormal c.g z) := by
        rw [hvw, hw₀eq, map_neg, smul_neg, sub_neg_eq_add, ← map_smul, ← c.map_add]
      rwa [heq] at ht
    obtain ⟨t, htin, htout⟩ := (hback.and (eventually_ray_outside c hz)).exists
    exact htout (subset_closure htin)

/-- A C¹ boundary admits an outward normal field (choose a chart at each
boundary point and take its graph normal). -/
lemma exists_isOutwardNormal (hΩ : IsOpen Ω) (hC1 : HasC1Boundary Ω) :
    ∃ ν : (EN m) → (EN m), IsOutwardNormal Ω ν := by
  have key : ∀ x ∈ frontier Ω, ∃ v, IsOutwardNormalAt Ω x v := by
    intro x hx
    obtain ⟨c, hc⟩ := hC1 x hx
    have hxg : x ∈ c.T '' graph c.g (Metric.ball (0 : (EM m)) c.r) := by
      rw [← c.frontier_inter_U hΩ]
      exact ⟨hx, hc⟩
    obtain ⟨p, hp, rfl⟩ := hxg
    obtain ⟨w, hw, rfl⟩ := hp
    exact ⟨_, isOutwardNormalAt_chart hΩ c hw⟩
  choose! ν hν using key
  exact ⟨ν, hν⟩

end NormalTheory

end

end GeneralizedDivergenceStandalone
