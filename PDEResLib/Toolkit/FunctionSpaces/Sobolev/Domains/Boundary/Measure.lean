import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Atlas.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Graph.GraphCoordinates
import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# The boundary measure

The surface measure on the frontier of a set `Ω` in a real normed space `E` of dimension `n` is
Mathlib's Euclidean Hausdorff measure of dimension `n - 1`, restricted to `frontier Ω`:
`boundaryMeasure Ω = μHE[n - 1].restrict (frontier Ω)`. On an inner product space this is the
usual surface measure; for another norm it is the Hausdorff measure of that norm, which is all
that the trace theorems (stated up to constants) use.

The main result compares it, on a cylinder chart, with Haar measure on the hyperplane. Let
`Φ y = y + g y • v` be the graph map of a chart (`graphAlong`) over `ker ℓ`, `π` the projection
onto `ker ℓ` along `v`, and `ν = μHE[n - 1]` on `ker ℓ`, an additive Haar measure there. Since
`Φ` is `(1 + L ‖v‖)`-Lipschitz for an `L`-Lipschitz `g`, and `π ∘ Φ = id`, the two-sided bound
`‖π‖^{-(n-1)} Φ_* ν ≤ boundaryMeasure Ω ≤ (1 + L ‖v‖)^{n-1} Φ_* ν` holds on the cylinder. It
follows from Mathlib's Hausdorff measure bounds for Lipschitz and antilipschitz maps; no area
formula is needed.

## Main definitions

* `PDEResLib.boundaryMeasure Ω`: the surface measure `μHE[finrank ℝ E - 1]` on `frontier Ω`.
* `PDEResLib.graphAlong ℓ v g`: the graph map `y ↦ y + g y • v` from `ker ℓ` to `E`.

## Main results

* `LipschitzWith.euclideanHausdorffMeasure_image_le`,
  `AntilipschitzWith.le_euclideanHausdorffMeasure_image`: the bounds for `μHE[d]`.
* `PDEResLib.isAddHaarMeasure_euclideanHausdorffMeasure_ker`: `μHE[finrank ℝ E - 1]` is an
  additive Haar measure on `ker ℓ` (`ℓ ≠ 0`).
* `GraphChart.inter_frontier_inter_cylinder_eq_image`, `GraphChart.image_ball_subset_frontier`,
  `GraphChart.boundaryMeasure_cylinder_eq`: on a subcylinder of a chart, the frontier is the image
  of a ball of `ker ℓ` under the graph map.
* **Chart comparison**: `LipschitzChart.boundaryMeasure_restrict_cylinder_le` (upper bound,
  constant `(1 + L ‖v‖)^{n-1}`) and `GraphChart.map_le_boundaryMeasure_restrict_cylinder` (lower
  bound, constant `‖π‖^{n-1}`), with the image forms `LipschitzChart.boundaryMeasure_image_le`,
  `GraphChart.le_boundaryMeasure_image`.
* `GraphAtlas.addHaar_frontier_eq_zero`: the frontier of a set with a (finite) atlas is null for
  every additive Haar measure (it is covered by finitely many null graphs).
  Hence `GraphAtlas.restrict_eq_restrict_interior`: `μ.restrict Ω = μ.restrict (interior Ω)`.
* `GraphChart.boundaryMeasure_cylinder_pos`, `HasGraphBoundary.boundaryMeasure_pos`: the boundary
  measure charges every neighbourhood of a frontier point (any graph boundary, e.g. Lipschitz).
* `LipschitzChart.boundaryMeasure_cylinder_lt_top`,
  `HasLipschitzBoundary.isLocallyFiniteMeasure_boundaryMeasure`,
  `HasLipschitzBoundary.isFiniteMeasure_boundaryMeasure` (bounded `Ω`): finiteness.
* `HasLipschitzBoundary.memLp_boundaryMeasure`: for bounded Lipschitz `Ω`, functions continuous on
  `frontier Ω` are in `Lᵖ(boundaryMeasure Ω)` for every `p`.

## Implementation notes

* Design: `Core/Design-Note/TRACES-DESIGN-2026-11-25.md`, decision D1 (option (a′)) and the user's
  decisions of 25 Nov 2026. `boundaryMeasure` is an `abbrev`, so the Mathlib API of `restrict` and
  of `μHE` applies directly. For `n = 1`, `μHE[0]` is the counting measure.
* The Euclidean normalisation of `μHE` (rather than the bare `μH`) makes `boundaryMeasure` the
  true surface measure on inner product spaces, as needed by the divergence identity later; the
  two differ by a positive constant factor.
* The comparison constants do not involve finite dimension; finite dimension is used only for
  the Haar property of `ν`.
-/

open MeasureTheory Measure Set Metric Module Filter Topology Bornology
open scoped NNReal ENNReal

namespace PDEResLib

/-! ### Hausdorff measure under Lipschitz and antilipschitz maps -/

section Hausdorff

variable {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A `K`-Lipschitz map increases `μHE[d]` by at most the factor `K ^ d`. -/
theorem _root_.LipschitzWith.euclideanHausdorffMeasure_image_le {K : ℝ≥0} {f : X → Y}
    (hf : LipschitzWith K f) (d : ℕ) (s : Set X) :
    μHE[d] (f '' s) ≤ (K : ℝ≥0∞) ^ d * μHE[d] s := by
  simp only [euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  have h := hf.hausdorffMeasure_image_le (d := (d : ℝ)) (Nat.cast_nonneg d) s
  rw [ENNReal.rpow_natCast] at h
  calc _ ≤ _ * ((K : ℝ≥0∞) ^ d * μH[(d : ℝ)] s) := mul_le_mul_right h _
    _ = _ := by ring

/-- A `K`-antilipschitz map decreases `μHE[d]` by at most the factor `K ^ d`. -/
theorem _root_.AntilipschitzWith.le_euclideanHausdorffMeasure_image {K : ℝ≥0} {f : X → Y}
    (hf : AntilipschitzWith K f) (d : ℕ) (s : Set X) :
    μHE[d] s ≤ (K : ℝ≥0∞) ^ d * μHE[d] (f '' s) := by
  simp only [euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  have h := hf.le_hausdorffMeasure_image (d := (d : ℝ)) (Nat.cast_nonneg d) s
  rw [ENNReal.rpow_natCast] at h
  calc _ ≤ _ * ((K : ℝ≥0∞) ^ d * μH[(d : ℝ)] (f '' s)) := mul_le_mul_right h _
    _ = _ := by ring

end Hausdorff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The boundary measure -/

section Def

variable [MeasurableSpace E] [BorelSpace E]

/-- The **surface measure** on the frontier of `Ω`: the `(n - 1)`-dimensional Euclidean
Hausdorff measure (`n = finrank ℝ E`) restricted to `frontier Ω`. -/
noncomputable abbrev boundaryMeasure (Ω : Set E) : Measure E :=
  (μHE[finrank ℝ E - 1] : Measure E).restrict (frontier Ω)

variable {Ω : Set E}

/-- `boundaryMeasure Ω s` equals `μHE[finrank ℝ E - 1] (s ∩ frontier Ω)`. -/
theorem boundaryMeasure_apply (s : Set E) :
    boundaryMeasure Ω s = μHE[finrank ℝ E - 1] (s ∩ frontier Ω) :=
  restrict_apply' isClosed_frontier.measurableSet

/-- The boundary measure is carried by the frontier. -/
theorem boundaryMeasure_compl_frontier : boundaryMeasure Ω (frontier Ω)ᶜ = 0 := by
  simp [boundaryMeasure_apply]

/-- For almost every `x` with respect to `boundaryMeasure Ω`, `x` belongs to the boundary of `Ω`.
-/
theorem ae_mem_frontier_boundaryMeasure : ∀ᵐ x ∂boundaryMeasure Ω, x ∈ frontier Ω :=
  ae_restrict_mem isClosed_frontier.measurableSet

/-- `Ω` and its complement have the same boundary measure. -/
@[simp]
theorem boundaryMeasure_compl : boundaryMeasure Ωᶜ = boundaryMeasure Ω := by
  simp only [boundaryMeasure, frontier_compl]

end Def

/-! ### The graph map -/

section Graph

variable (ℓ : E →L[ℝ] ℝ) (v : E) (g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ)

/-- The **graph map** `y ↦ y + g y • v` of `g : ker ℓ → ℝ` along `v`. -/
def graphAlong (y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) : E := (y : E) + g y • v

/-- `graphAlong ℓ v g y` equals `(y : E) + g y • v`. -/
theorem graphAlong_apply (y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) :
    graphAlong ℓ v g y = (y : E) + g y • v := rfl

variable {ℓ v g}

/-- If `ℓ v = 1`, then `kerProjAlong ℓ hv (graphAlong ℓ v g y)` equals `y`. -/
@[simp]
theorem kerProjAlong_graphAlong (hv : ℓ v = 1) (y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) :
    kerProjAlong ℓ hv (graphAlong ℓ v g y) = y :=
  kerProjAlong_coe_add_smul hv y (g y)

/-- If `ℓ v = 1`, then `ℓ (graphAlong ℓ v g y)` equals `g y`. -/
@[simp]
theorem apply_graphAlong (hv : ℓ v = 1) (y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) :
    ℓ (graphAlong ℓ v g y) = g y := by
  simp [graphAlong, hv]

/-- If `g` is continuous, then `graphAlong ℓ v g` is continuous. -/
theorem continuous_graphAlong (hg : Continuous g) : Continuous (graphAlong ℓ v g) :=
  continuous_subtype_val.add (hg.smul continuous_const)

/-- For an `L`-Lipschitz `g`, the graph map is `(1 + L ‖v‖)`-Lipschitz. -/
theorem lipschitzWith_graphAlong {L : ℝ≥0} (hg : LipschitzWith L g) :
    LipschitzWith (1 + L * ‖v‖₊) (graphAlong ℓ v g) := by
  refine LipschitzWith.of_dist_le_mul fun y y' ↦ ?_
  have h1 : |g y - g y'| ≤ L * dist y y' := by
    rw [← Real.dist_eq]
    exact hg.dist_le_mul y y'
  have h2 : dist (graphAlong ℓ v g y) (graphAlong ℓ v g y') =
      ‖((y : E) - y') + (g y - g y') • v‖ := by
    rw [dist_eq_norm]
    congr 1
    simp only [graphAlong, sub_smul]
    abel
  rw [h2]
  calc ‖((y : E) - y') + (g y - g y') • v‖ ≤ dist y y' + |g y - g y'| * ‖v‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, Real.norm_eq_abs, dist_eq_norm]
        rfl
    _ ≤ dist y y' + L * dist y y' * ‖v‖ := by gcongr
    _ = _ := by push_cast; ring

/-- The graph map is `‖π‖`-antilipschitz, `π` the projection onto `ker ℓ` along `v`, since
`π ∘ graphAlong = id`. -/
theorem antilipschitzWith_graphAlong (hv : ℓ v = 1) :
    AntilipschitzWith ‖kerProjAlong ℓ hv‖₊ (graphAlong ℓ v g) := by
  refine AntilipschitzWith.of_le_mul_dist fun y y' ↦ ?_
  calc dist y y' = dist (kerProjAlong ℓ hv (graphAlong ℓ v g y))
        (kerProjAlong ℓ hv (graphAlong ℓ v g y')) := by simp
    _ ≤ _ := (kerProjAlong ℓ hv).lipschitz.dist_le_mul _ _

end Graph

/-! ### Haar measure on the hyperplane -/

section Haar

variable [FiniteDimensional ℝ E] {ℓ : E →L[ℝ] ℝ} {v : E}

/-- The hyperplane `ker ℓ` (`ℓ v = 1`) has dimension `finrank ℝ E - 1`. -/
theorem finrank_ker_eq (hv : ℓ v = 1) :
    finrank ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) = finrank ℝ E - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (ℓ : E →ₗ[ℝ] ℝ)
  have hr : LinearMap.range (ℓ : E →ₗ[ℝ] ℝ) = ⊤ :=
    LinearMap.range_eq_top.2 fun t ↦ ⟨t • v, by simp [hv]⟩
  rw [hr, finrank_top, finrank_self] at h
  omega

variable [MeasurableSpace E] [BorelSpace E]

/-- `μHE[finrank ℝ E - 1]` is an additive Haar measure on the hyperplane `ker ℓ` (`ℓ v = 1`). -/
theorem isAddHaarMeasure_euclideanHausdorffMeasure_ker (hv : ℓ v = 1) :
    (μHE[finrank ℝ E - 1] : Measure (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))).IsAddHaarMeasure := by
  rw [← finrank_ker_eq hv]
  infer_instance

end Haar

/-! ### The frontier in a chart -/

section Chart

variable {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Set E}

/-- On a subcylinder of a chart (positive height), the frontier is the graph: `A ∩ ∂Ω` inside the
cylinder of radius `ρ` is the image under the graph map of the points of the ball of radius `ρ`
around `π center` in `ker ℓ` that are mapped into `A`. -/
theorem GraphChart.inter_frontier_inter_cylinder_eq_image (c : GraphChart R Ω) (A : Set E)
    {ρ η : ℝ} (hρ : ρ ≤ c.r) (hη0 : 0 < η) (hη : η ≤ c.h) :
    A ∩ frontier Ω ∩ c.cylinder ρ η = graphAlong c.ℓ c.v c.g ''
      (graphAlong c.ℓ c.v c.g ⁻¹' A ∩ ball (kerProjAlong c.ℓ c.hv c.center) ρ) := by
  have hfr := c.frontier_inter_cylinder hρ hη
  ext x
  constructor
  · rintro ⟨⟨hxA, hxf⟩, hxc⟩
    have hgx : c.g (kerProjAlong c.ℓ c.hv x) = c.ℓ x := (hfr.subset ⟨hxf, hxc⟩).2
    have hΦ : graphAlong c.ℓ c.v c.g (kerProjAlong c.ℓ c.hv x) = x := by
      rw [graphAlong_apply, hgx, coe_kerProjAlong_add_smul]
    refine ⟨kerProjAlong c.ℓ c.hv x, ⟨?_, ?_⟩, hΦ⟩
    · rw [mem_preimage, hΦ]
      exact hxA
    · rw [mem_ball_iff_norm, ← map_sub]
      exact hxc.1
  · rintro ⟨y, ⟨hyA, hyB⟩, rfl⟩
    have hyc : graphAlong c.ℓ c.v c.g y ∈ c.cylinder ρ η := by
      refine ⟨?_, ?_⟩
      · rw [map_sub, kerProjAlong_graphAlong, ← mem_ball_iff_norm]
        exact hyB
      · simp [apply_graphAlong c.hv, hη0]
    refine ⟨⟨hyA, (hfr.superset ⟨hyc, ?_⟩).1⟩, hyc⟩
    simp [apply_graphAlong c.hv]

/-- On a subcylinder of a chart, the graph over the ball lies in the frontier. -/
theorem GraphChart.image_ball_subset_frontier (c : GraphChart R Ω) {ρ η : ℝ} (hρ : ρ ≤ c.r)
    (hη0 : 0 < η) (hη : η ≤ c.h) :
    graphAlong c.ℓ c.v c.g '' ball (kerProjAlong c.ℓ c.hv c.center) ρ ⊆ frontier Ω := by
  rintro _ ⟨y, hy, rfl⟩
  have h := (c.inter_frontier_inter_cylinder_eq_image univ hρ hη0 hη).superset
    ⟨y, ⟨mem_univ _, hy⟩, rfl⟩
  exact h.1.2

end Chart

/-! ### Chart comparison -/

section Comparison

variable [MeasurableSpace E] [BorelSpace E] {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop}
  {Ω : Set E}

/-- **Chart comparison, upper bound (image form)**: for a Lipschitz chart with constant `L`, the
boundary measure of the graph of `g` over `S ⊆ ker ℓ` is at most `(1 + L ‖v‖)^{n-1}` times the
measure `μHE[n-1]` of `S`. -/
theorem LipschitzChart.boundaryMeasure_image_le (c : LipschitzChart Ω)
    (S : Set (LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ))) :
    boundaryMeasure Ω (graphAlong c.ℓ c.v c.g '' S) ≤
      ((1 + c.L * ‖c.v‖₊ : ℝ≥0) : ℝ≥0∞) ^ (finrank ℝ E - 1) * μHE[finrank ℝ E - 1] S := by
  rw [boundaryMeasure_apply]
  exact (measure_mono inter_subset_left).trans
    ((lipschitzWith_graphAlong c.lipschitzWith_g).euclideanHausdorffMeasure_image_le _ S)

/-- **Chart comparison, lower bound (image form)**: for a chart whose graph over `S ⊆ ker ℓ` lies
in `frontier Ω`, the measure `μHE[n-1]` of `S` is at most `‖π‖^{n-1}` times the boundary measure
of the graph. -/
theorem GraphChart.le_boundaryMeasure_image (c : GraphChart R Ω)
    {S : Set (LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ))}
    (hS : graphAlong c.ℓ c.v c.g '' S ⊆ frontier Ω) :
    μHE[finrank ℝ E - 1] S ≤ (‖kerProjAlong c.ℓ c.hv‖₊ : ℝ≥0∞) ^ (finrank ℝ E - 1) *
      boundaryMeasure Ω (graphAlong c.ℓ c.v c.g '' S) := by
  rw [boundaryMeasure_apply, inter_eq_left.2 hS]
  exact (antilipschitzWith_graphAlong c.hv).le_euclideanHausdorffMeasure_image _ S

/-- The two measures compared on a subcylinder agree on a measurable `A` with the two sides of
the image forms. -/
private theorem restrict_cylinder_apply (c : GraphChart R Ω) {A : Set E} (hA : MeasurableSet A)
    {ρ η : ℝ} (hρ : ρ ≤ c.r) (hη0 : 0 < η) (hη : η ≤ c.h) :
    (boundaryMeasure Ω).restrict (c.cylinder ρ η) A = boundaryMeasure Ω (graphAlong c.ℓ c.v c.g ''
      (graphAlong c.ℓ c.v c.g ⁻¹' A ∩ ball (kerProjAlong c.ℓ c.hv c.center) ρ)) := by
  rw [restrict_apply hA, ← c.inter_frontier_inter_cylinder_eq_image A hρ hη0 hη,
    boundaryMeasure_apply, boundaryMeasure_apply]
  congr 1
  ext x
  simp only [mem_inter_iff]
  tauto

/-- If `A` is measurable, then `(ν.restrict (ball (kerProjAlong c.ℓ c.hv c.center) ρ)).map
(graphAlong c.ℓ c.v c.g) A` equals `ν (graphAlong c.ℓ c.v c.g ⁻¹' A ∩ ball (kerProjAlong c.ℓ c.hv
c.center) ρ)`. -/
private theorem map_restrict_ball_apply (c : GraphChart R Ω) {A : Set E} (hA : MeasurableSet A)
    (ν : Measure (LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ))) (ρ : ℝ) :
    (ν.restrict (ball (kerProjAlong c.ℓ c.hv c.center) ρ)).map (graphAlong c.ℓ c.v c.g) A =
      ν (graphAlong c.ℓ c.v c.g ⁻¹' A ∩ ball (kerProjAlong c.ℓ c.hv c.center) ρ) := by
  rw [map_apply (continuous_graphAlong c.continuous_g).measurable hA,
    restrict_apply' measurableSet_ball]

/-- On a subcylinder of a chart, the boundary measure of the cylinder is that of the graph over
the ball of radius `ρ` around `π center`. -/
theorem GraphChart.boundaryMeasure_cylinder_eq (c : GraphChart R Ω) {ρ η : ℝ} (hρ : ρ ≤ c.r)
    (hη0 : 0 < η) (hη : η ≤ c.h) :
    boundaryMeasure Ω (c.cylinder ρ η) =
      boundaryMeasure Ω (graphAlong c.ℓ c.v c.g '' ball (kerProjAlong c.ℓ c.hv c.center) ρ) := by
  have h := c.inter_frontier_inter_cylinder_eq_image univ hρ hη0 hη
  rw [preimage_univ, univ_inter, univ_inter] at h
  rw [← h, boundaryMeasure_apply, boundaryMeasure_apply]
  congr 1
  ext x
  simp only [mem_inter_iff]
  tauto

/-- **Chart comparison, upper bound**: on a subcylinder of a Lipschitz chart (constant `L`), the
boundary measure is at most `(1 + L ‖v‖)^{n-1}` times the pushforward under the graph map of the
Haar measure `μHE[n-1]` of `ker ℓ` restricted to the ball of radius `ρ` around `π center`. -/
theorem LipschitzChart.boundaryMeasure_restrict_cylinder_le (c : LipschitzChart Ω) {ρ η : ℝ}
    (hρ : ρ ≤ c.r) (hη0 : 0 < η) (hη : η ≤ c.h) :
    (boundaryMeasure Ω).restrict (c.cylinder ρ η) ≤
      ((1 + c.L * ‖c.v‖₊ : ℝ≥0) : ℝ≥0∞) ^ (finrank ℝ E - 1) •
        ((μHE[finrank ℝ E - 1] : Measure (LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ))).restrict
          (ball (kerProjAlong c.ℓ c.hv c.center) ρ)).map (graphAlong c.ℓ c.v c.g) := by
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [restrict_cylinder_apply c.toGraphChart hA hρ hη0 hη, Measure.smul_apply, smul_eq_mul,
    map_restrict_ball_apply c.toGraphChart hA]
  exact c.boundaryMeasure_image_le _

/-- **Chart comparison, lower bound**: on a subcylinder of a chart, the pushforward under the graph
map of the Haar measure `μHE[n-1]` of `ker ℓ` restricted to the ball of radius `ρ` around
`π center` is at most `‖π‖^{n-1}` times the boundary measure. No regularity of `g` beyond
continuity is used. -/
theorem GraphChart.map_le_boundaryMeasure_restrict_cylinder (c : GraphChart R Ω) {ρ η : ℝ}
    (hρ : ρ ≤ c.r) (hη0 : 0 < η) (hη : η ≤ c.h) :
    ((μHE[finrank ℝ E - 1] : Measure (LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ))).restrict
        (ball (kerProjAlong c.ℓ c.hv c.center) ρ)).map (graphAlong c.ℓ c.v c.g) ≤
      (‖kerProjAlong c.ℓ c.hv‖₊ : ℝ≥0∞) ^ (finrank ℝ E - 1) •
        (boundaryMeasure Ω).restrict (c.cylinder ρ η) := by
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [map_restrict_ball_apply c hA, Measure.smul_apply, smul_eq_mul,
    restrict_cylinder_apply c hA hρ hη0 hη]
  exact c.le_boundaryMeasure_image ((image_mono inter_subset_right).trans
    (c.image_ball_subset_frontier hρ hη0 hη))

end Comparison

/-! ### The frontier is null -/

section NullFrontier

variable [MeasurableSpace E] [BorelSpace E] {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop}
  {Ω : Set E}

/-- **The frontier of a set with a (finite) atlas is null** for every additive Haar measure. -/
theorem GraphAtlas.addHaar_frontier_eq_zero [FiniteDimensional ℝ E] (A : GraphAtlas R Ω)
    (μ : Measure E) [μ.IsAddHaarMeasure] : μ (frontier Ω) = 0 := by
  haveI := A.fintype
  refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null fun i ↦
    addHaar_graph_eq_zero (A.chart i).hv μ (A.chart i).continuous_g.measurable)
  obtain ⟨i, hi⟩ := mem_iUnion.1 (A.frontier_subset hx)
  have hr : A.r / 2 ≤ (A.chart i).r := by rw [A.chart_r]; linarith [A.r_pos]
  have hh : A.h / 2 ≤ (A.chart i).h := by rw [A.chart_h]; linarith [A.h_pos]
  exact mem_iUnion.2 ⟨i, (((A.chart i).frontier_inter_cylinder hr hh).subset ⟨hx, hi⟩).2.symm⟩

end NullFrontier

section Interior

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Set E}

/-- On a set with an atlas, integrals over `Ω` and over `interior Ω` agree (for every additive
Haar measure). -/
theorem GraphAtlas.restrict_eq_restrict_interior {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop}
    (A : GraphAtlas R Ω) (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ.restrict Ω = μ.restrict (interior Ω) :=
  restrict_congr_set (ae_eq_set.2 ⟨measure_mono_null (show Ω \ interior Ω ⊆ frontier Ω from
    fun x hx ↦ ⟨subset_closure hx.1, hx.2⟩) (A.addHaar_frontier_eq_zero μ),
      by rw [sdiff_eq_empty.2 interior_subset, measure_empty]⟩)

end Interior

/-! ### Positivity and finiteness -/

section Consequences

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Set E}

/-- The boundary measure of a subcylinder of a chart (positive radius and height) is positive. -/
theorem GraphChart.boundaryMeasure_cylinder_pos (c : GraphChart R Ω) {ρ η : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ ≤ c.r) (hη0 : 0 < η) (hη : η ≤ c.h) : 0 < boundaryMeasure Ω (c.cylinder ρ η) := by
  haveI := isAddHaarMeasure_euclideanHausdorffMeasure_ker c.hv
  have hS := c.image_ball_subset_frontier hρ hη0 hη
  have h := c.le_boundaryMeasure_image hS
  rw [← c.boundaryMeasure_cylinder_eq hρ hη0 hη] at h
  refine pos_iff_ne_zero.2 fun h0 ↦ ?_
  rw [h0, mul_zero] at h
  exact (measure_ball_pos _ _ hρ0).ne' (le_antisymm h bot_le)

/-- **The boundary measure charges every neighbourhood of a frontier point** of a set with a graph
boundary (for instance a Lipschitz boundary). -/
theorem HasGraphBoundary.boundaryMeasure_pos (h : HasGraphBoundary R Ω) {x : E}
    (hx : x ∈ frontier Ω) {U : Set E} (hU : U ∈ 𝓝 x) : 0 < boundaryMeasure Ω U := by
  obtain ⟨c, -, hcU⟩ := h.exists_chart hx hU
  exact (c.boundaryMeasure_cylinder_pos c.r_pos le_rfl c.h_pos le_rfl).trans_le
    (measure_mono hcU)

/-- The boundary measure of a subcylinder of a Lipschitz chart is finite. -/
theorem LipschitzChart.boundaryMeasure_cylinder_lt_top (c : LipschitzChart Ω) {ρ η : ℝ}
    (hρ : ρ ≤ c.r) (hη0 : 0 < η) (hη : η ≤ c.h) : boundaryMeasure Ω (c.cylinder ρ η) < ∞ := by
  haveI := isAddHaarMeasure_euclideanHausdorffMeasure_ker c.hv
  rw [c.boundaryMeasure_cylinder_eq hρ hη0 hη]
  exact (c.boundaryMeasure_image_le _).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) measure_ball_lt_top)

/-- **The boundary measure of a Lipschitz domain is locally finite.** -/
theorem HasLipschitzBoundary.isLocallyFiniteMeasure_boundaryMeasure
    (h : HasLipschitzBoundary Ω) : IsLocallyFiniteMeasure (boundaryMeasure Ω) := by
  refine ⟨fun x ↦ ?_⟩
  by_cases hx : x ∈ frontier Ω
  · obtain ⟨c, rfl, -⟩ := h.exists_chart hx univ_mem
    exact ⟨_, (c.isOpen_cylinder c.r c.h).mem_nhds (c.center_mem_cylinder c.r_pos c.h_pos),
      c.boundaryMeasure_cylinder_lt_top le_rfl c.h_pos le_rfl⟩
  · refine ⟨(frontier Ω)ᶜ, isClosed_frontier.isOpen_compl.mem_nhds hx, ?_⟩
    rw [boundaryMeasure_compl_frontier]
    exact ENNReal.zero_lt_top

/-- **The boundary measure of a bounded Lipschitz domain is finite.** -/
theorem HasLipschitzBoundary.isFiniteMeasure_boundaryMeasure (h : HasLipschitzBoundary Ω)
    (hb : IsBounded Ω) : IsFiniteMeasure (boundaryMeasure Ω) := by
  obtain ⟨A⟩ := h.nonempty_atlas hb
  refine ⟨?_⟩
  have hfr : boundaryMeasure Ω univ = boundaryMeasure Ω (frontier Ω) := by
    rw [boundaryMeasure_apply, boundaryMeasure_apply, univ_inter, inter_self]
  rw [hfr]
  refine (measure_mono A.frontier_subset).trans_lt ((measure_iUnion_fintype_le _ _).trans_lt
    (ENNReal.sum_lt_top.2 fun i _ ↦ ?_))
  have hr : A.r / 2 ≤ (A.lipschitzChart i).r := by
    change A.r / 2 ≤ (A.chart i).r
    rw [A.chart_r]
    linarith [A.r_pos]
  have hh : A.h / 2 ≤ (A.lipschitzChart i).h := by
    change A.h / 2 ≤ (A.chart i).h
    rw [A.chart_h]
    linarith [A.h_pos]
  exact (A.lipschitzChart i).boundaryMeasure_cylinder_lt_top hr (half_pos A.h_pos) hh

/-- **Continuous functions are in `Lᵖ(∂Ω)`**: for a bounded Lipschitz domain `Ω`, a function
continuous on `frontier Ω` lies in `Lᵖ(boundaryMeasure Ω)` for every `p`. -/
theorem HasLipschitzBoundary.memLp_boundaryMeasure (h : HasLipschitzBoundary Ω)
    (hb : IsBounded Ω) {F : Type*} [NormedAddCommGroup F] {u : E → F}
    (hu : ContinuousOn u (frontier Ω)) (p : ℝ≥0∞) : MemLp u p (boundaryMeasure Ω) := by
  haveI := h.isFiniteMeasure_boundaryMeasure hb
  have hc : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hu
  exact MemLp.of_bound (hu.aestronglyMeasurable isClosed_frontier.measurableSet) C
    (ae_restrict_of_forall_mem isClosed_frontier.measurableSet hC)

end Consequences

end PDEResLib
