import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Graph.Flatten
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Atlas.PartitionOfUnity
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Lp
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Zero

/-!
# Extension by reflection across the charts of an atlas

Let `Ω` be a set in a finite-dimensional real normed space `E` with an atlas `A` of graph
charts (`GraphAtlas`, `Sobolev/Domains/Atlas/Basic.lean`). This file builds the classical
*extension by even reflection* of functions on `Ω` (Di Nezza–Palatucci–Valdinoci, *Hitchhiker's
guide to the fractional Sobolev spaces*, §5; Evans §5.4 for `W^{1,p}`) and proves its geometric
and `Lᵖ` properties. The Gagliardo seminorm estimates are in
`Sobolev/Fractional/Extension/Lipschitz.lean`, and the `W^{1,p}` estimates for `C¹` atlases
in `Sobolev/Extension/C1Domain.lean`.

For a chart `c`, with `π`, `ℓ`, `v`, `g` its projection, functional, transversal direction and
graph, the **fold** `c.fold` is the identity on `Ω` and the reflection
`reflectAlong c.ℓ c.hv c.g` across the graph (`Sobolev/Domains/Graph/Flatten.lean`) off `Ω`. On
the chart cylinder it is Lipschitz when `g` is (points on opposite sides of the graph are
compared through `norm_sub_reflectAlong_le`), and it pushes Haar measure forward to at most twice
Haar measure on `Ω` (the cylinder is symmetric under the reflection, and the graph is null).

With a fixed smooth partition of unity `ψ none + Σᵢ ψ (some i) = 1` on `closure Ω` subordinate to
`interior Ω` and the half-size chart cylinders (`GraphAtlas.partition`), the **extension operator**
is

  `A.extension G f x = Σ_o ψ o x • f (σ o x)`,  `σ none = id`, `σ (some i) = (A.chart i).fold`.

It is linear in `f : E → G` (no hypothesis on `f`), equals `f` on `Ω`, vanishes outside a fixed
compact set, respects equality a.e. on `Ω`, and is bounded `Lᵖ(Ω) → Lᵖ(E)`.

## Main definitions

* `PDEResLib.GraphChart.fold c`: the fold of a chart.
* `PDEResLib.GraphAtlas.partition A`: a smooth partition of unity subordinate to the atlas (a fixed
  choice).
* `PDEResLib.GraphAtlas.foldMap A`, `PDEResLib.GraphAtlas.foldDomain A`: the maps `σ o` and the
  open sets on which they are controlled (`interior Ω` and the full chart cylinders).
* `PDEResLib.GraphAtlas.atlasOperator A T : (E → G) →ₗ[ℝ] (E → G)`: the operator
  `f ↦ Σ_o ψ o • T o f` assembled from linear piece maps `T o`, with its general properties
  (`atlasOperator_apply_of_mem`, `support_atlasOperator_subset`,
  `aestronglyMeasurable_atlasOperator`, `eLpNorm_atlasOperator_le`, `memWkp_atlasOperator`).
* `PDEResLib.GraphAtlas.extension A G : (E → G) →ₗ[ℝ] (E → G)`: the extension operator, the atlas
  operator of the piece maps `f ↦ f ∘ σ o`. The higher-order extension
  `GraphAtlas.babichExtension` (`Sobolev/Extension/CkDomain.lean`) is another atlas operator.

## Main results

* `GraphChart.reflectAlong_mem_cylinder`: chart cylinders are symmetric under the reflection.
* `GraphChart.lipschitzOnWith_fold`, `GraphChart.measurable_fold`, `GraphChart.map_fold_le`:
  the fold is Lipschitz on the chart cylinder, measurable, and
  `(μ|cylinder).map fold ≤ 2 μ|Ω` for every additive Haar measure `μ`.
* `GraphAtlas.extension_apply_of_mem` (`A.extension G f = f` on `Ω`),
  `GraphAtlas.support_extension_subset`, `GraphAtlas.isCompact_iUnion_tsupport_partition`,
  `GraphAtlas.extension_ae_eq`, `GraphAtlas.aestronglyMeasurable_extension`,
  `GraphAtlas.eLpNorm_extension_le` (`‖A.extension G f‖_{Lᵖ(E)} ≤ N 2^{1/p} ‖f‖_{Lᵖ(Ω)}`,
  `N` the number of pieces, `1 ≤ p`).

## Implementation notes

* `Ω` need not be open: the interior piece is supported in `interior Ω`, and measure-theoretic
  statements only assume `MeasurableSet Ω`. The Lipschitz bound needs Lipschitz graphs
  (`LipschitzAtlas.lipschitzOnWith_foldMap`); everything else holds for any continuous graphs.
* The partition of unity is chosen once (`Classical.choose`), so that the operator is a
  definition; all its properties hold for every partition with the listed properties.
-/

open MeasureTheory Set Metric Function
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The fold of a chart -/

namespace GraphChart

variable {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Set E} (c : GraphChart R Ω)

open Classical in
/-- The **fold** of a chart: the identity on `Ω` and the reflection `reflectAlong c.ℓ c.hv c.g`
across the graph off `Ω`. On the chart cylinder it maps the complement of `Ω` into `Ω` up to the
(null) graph. -/
def fold (x : E) : E := if x ∈ Ω then x else reflectAlong c.ℓ c.hv c.g x

variable {c}

/-- The fold is the identity on `Ω`. -/
theorem fold_of_mem {x : E} (hx : x ∈ Ω) : c.fold x = x := by
  rw [fold, ite_eq_left hx]

/-- Off `Ω`, the fold is the reflection across the graph. -/
theorem fold_of_notMem {x : E} (hx : x ∉ Ω) : c.fold x = reflectAlong c.ℓ c.hv c.g x := by
  rw [fold, ite_eq_right hx]

/-- Chart cylinders are symmetric under the reflection across the graph. -/
theorem reflectAlong_mem_cylinder {x : E} {ρ η : ℝ} (hx : x ∈ c.cylinder ρ η) :
    reflectAlong c.ℓ c.hv c.g x ∈ c.cylinder ρ η := by
  rw [mem_cylinder] at hx ⊢
  rw [map_sub, kerProjAlong_reflectAlong, ← map_sub, apply_reflectAlong]
  refine ⟨hx.1, ?_⟩
  rw [show 2 * c.g (kerProjAlong c.ℓ c.hv x) - c.ℓ x - c.g (kerProjAlong c.ℓ c.hv x) =
    -(c.ℓ x - c.g (kerProjAlong c.ℓ c.hv x)) by ring, abs_neg]
  exact hx.2

/-- In the chart cylinder, points of `Ω` lie on or above the graph. -/
theorem apply_le_of_mem {x : E} (hx : x ∈ Ω) (hxc : x ∈ c.cylinder c.r c.h) :
    c.g (kerProjAlong c.ℓ c.hv x) ≤ c.ℓ x :=
  c.subset_supergraph ⟨hx, hxc⟩

/-- In the chart cylinder, points off `Ω` lie on or below the graph. -/
theorem le_apply_of_notMem {x : E} (hx : x ∉ Ω) (hxc : x ∈ c.cylinder c.r c.h) :
    c.ℓ x ≤ c.g (kerProjAlong c.ℓ c.hv x) :=
  not_lt.1 fun h ↦ hx (c.supergraph_subset ⟨hxc, h⟩)

/-- **The fold is Lipschitz on the chart cylinder** for an `L`-Lipschitz graph, with constant
`max 1 (‖π‖ + ‖v‖ (‖ℓ‖ + 2 L ‖π‖))`: the reflection is Lipschitz with the second constant, and
points on opposite sides of the graph are compared by `norm_sub_reflectAlong_le`. -/
theorem lipschitzOnWith_fold {L : ℝ≥0} (hg : LipschitzWith L c.g) :
    LipschitzOnWith (max 1 (‖kerProjAlong c.ℓ c.hv‖₊ +
      ‖c.v‖₊ * (‖c.ℓ‖₊ + 2 * L * ‖kerProjAlong c.ℓ c.hv‖₊))) c.fold (c.cylinder c.r c.h) := by
  set K : ℝ≥0 := ‖kerProjAlong c.ℓ c.hv‖₊ + ‖c.v‖₊ * (‖c.ℓ‖₊ + 2 * L * ‖kerProjAlong c.ℓ c.hv‖₊)
  have hK : (K : ℝ) = ‖kerProjAlong c.ℓ c.hv‖ + ‖c.v‖ * (‖c.ℓ‖ + 2 * L *
      ‖kerProjAlong c.ℓ c.hv‖) := by
    simp only [K]; push_cast; rfl
  have hR := lipschitzWith_reflectAlong c.ℓ c.hv hg
  have h1 : (1 : ℝ) ≤ (max 1 K : ℝ≥0) := by exact_mod_cast le_max_left 1 K
  have hK' : (K : ℝ) ≤ (max 1 K : ℝ≥0) := by exact_mod_cast le_max_right 1 K
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hxΩ : x ∈ Ω <;> by_cases hyΩ : y ∈ Ω
  · rw [fold_of_mem hxΩ, fold_of_mem hyΩ]
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  · rw [fold_of_mem hxΩ, fold_of_notMem hyΩ]
    refine (norm_sub_reflectAlong_le c.ℓ c.hv hg (apply_le_of_mem hxΩ hx)
      (le_apply_of_notMem hyΩ hy)).trans ?_
    rw [← hK]
    exact mul_le_mul_of_nonneg_right hK' (norm_nonneg _)
  · rw [fold_of_notMem hxΩ, fold_of_mem hyΩ, norm_sub_rev, norm_sub_rev x y]
    refine (norm_sub_reflectAlong_le c.ℓ c.hv hg (apply_le_of_mem hyΩ hy)
      (le_apply_of_notMem hxΩ hx)).trans ?_
    rw [← hK]
    exact mul_le_mul_of_nonneg_right hK' (norm_nonneg _)
  · rw [fold_of_notMem hxΩ, fold_of_notMem hyΩ, ← dist_eq_norm, ← dist_eq_norm]
    exact (hR.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right hK' dist_nonneg)

variable [MeasurableSpace E] [BorelSpace E]

/-- The fold is measurable for measurable `Ω`. -/
theorem measurable_fold [SecondCountableTopology E] (hΩ : MeasurableSet Ω) :
    Measurable c.fold :=
  Measurable.ite hΩ measurable_id (measurable_reflectAlong c.ℓ c.hv c.continuous_g.measurable)

/-- **The fold is two-sheeted**: for an additive Haar measure `μ` and a measurable `Ω`, the fold
pushes `μ` restricted to the chart cylinder forward to at most `2 μ` restricted to `Ω`. Off the
(null) graph, the cylinder points outside `Ω` lie strictly below the graph, and their reflections
lie strictly above it in the cylinder, hence in `Ω`. -/
theorem map_fold_le [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hΩ : MeasurableSet Ω) :
    (μ.restrict (c.cylinder c.r c.h)).map c.fold ≤ (2 : ℝ≥0∞) • μ.restrict Ω := by
  classical
  have hR := measurePreserving_reflectAlong c.ℓ c.hv μ c.continuous_g.measurable
  have hnull : μ {x | x ∈ c.cylinder c.r c.h ∧ x ∉ Ω ∧ reflectAlong c.ℓ c.hv c.g x ∉ Ω} = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (addHaar_graph_eq_zero c.hv μ
      c.continuous_g.measurable)
    obtain ⟨hxc, hxΩ, hRx⟩ := hx
    refine le_antisymm (le_apply_of_notMem hxΩ hxc) (not_lt.1 fun h ↦ hRx ?_)
    exact c.supergraph_subset ⟨reflectAlong_mem_cylinder hxc,
      (lt_apply_reflectAlong_iff c.ℓ c.hv).2 h⟩
  have h := map_ite_le_two_smul hΩ hR hnull
  have e : c.fold = fun x ↦ if x ∈ Ω then x else reflectAlong c.ℓ c.hv c.g x := by
    funext x
    by_cases hx : x ∈ Ω
    · rw [fold_of_mem hx, ite_eq_left hx]
    · rw [fold_of_notMem hx, ite_eq_right hx]
  rwa [e]

end GraphChart

/-! ### The partition of unity and the fold maps of an atlas -/

namespace GraphAtlas

variable [FiniteDimensional ℝ E] {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Set E}
  (A : GraphAtlas R Ω)

/-- A **smooth partition of unity subordinate to the atlas**, chosen once and for all
(`GraphAtlas.exists_smooth_partition`): `C^∞` functions with compact supports and values in
`[0, 1]`, summing to `1` on `closure Ω`, with `tsupport (A.partition none) ⊆ interior Ω` and
`tsupport (A.partition (some i))` inside the half-size cylinder of the chart `i`. -/
def partition : Option A.ι → E → ℝ :=
  (A.exists_smooth_partition isOpen_univ (subset_univ _)).choose

/-- The defining properties of the partition of unity subordinate to the atlas. -/
private theorem partition_spec :
    (∀ o, ContDiff ℝ ∞ (A.partition o)) ∧ (∀ o, HasCompactSupport (A.partition o)) ∧
      (∀ o x, A.partition o x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ closure Ω, ∑ o, A.partition o x = 1) ∧
      tsupport (A.partition none) ⊆ interior Ω ∧
      ∀ i, tsupport (A.partition (some i)) ⊆ (A.chart i).cylinder (A.r / 2) (A.h / 2) ∩ univ :=
  (A.exists_smooth_partition isOpen_univ (subset_univ _)).choose_spec

/-- The functions of the partition are smooth. -/
theorem contDiff_partition (o : Option A.ι) : ContDiff ℝ ∞ (A.partition o) :=
  (partition_spec A).1 o

/-- The functions of the partition have compact supports. -/
theorem hasCompactSupport_partition (o : Option A.ι) : HasCompactSupport (A.partition o) :=
  (partition_spec A).2.1 o

/-- The functions of the partition take values in `[0, 1]`. -/
theorem partition_mem_Icc (o : Option A.ι) (x : E) : A.partition o x ∈ Icc (0 : ℝ) 1 :=
  (partition_spec A).2.2.1 o x

/-- The functions of the partition are bounded by `1`. -/
theorem norm_partition_le_one (o : Option A.ι) (x : E) : ‖A.partition o x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (A.partition_mem_Icc o x).1]
  exact (A.partition_mem_Icc o x).2

/-- The partition sums to `1` on `closure Ω`. -/
theorem sum_partition {x : E} (hx : x ∈ closure Ω) : ∑ o, A.partition o x = 1 :=
  (partition_spec A).2.2.2.1 x hx

/-- The interior piece is supported in `interior Ω`. -/
theorem tsupport_partition_none : tsupport (A.partition none) ⊆ interior Ω :=
  (partition_spec A).2.2.2.2.1

/-- The piece of the chart `i` is supported in its half-size cylinder. -/
theorem tsupport_partition_some (i : A.ι) :
    tsupport (A.partition (some i)) ⊆ (A.chart i).cylinder (A.r / 2) (A.h / 2) :=
  fun _ hx ↦ ((partition_spec A).2.2.2.2.2 i hx).1

/-- The union of the supports of the partition is compact. -/
theorem isCompact_iUnion_tsupport_partition : IsCompact (⋃ o, tsupport (A.partition o)) :=
  isCompact_iUnion fun o ↦ A.hasCompactSupport_partition o

/-- The **fold maps** of the atlas: the identity for the interior piece and the fold of the chart
`i` for the piece `some i`. -/
def foldMap : Option A.ι → E → E
  | none => id
  | some i => (A.chart i).fold

/-- The **fold domains** of the atlas, on which the fold maps are controlled: `interior Ω` for
the interior piece and the full cylinder of the chart `i` for the piece `some i`. -/
def foldDomain : Option A.ι → Set E
  | none => interior Ω
  | some i => (A.chart i).cylinder A.r A.h

omit [FiniteDimensional ℝ E] in
/-- The fold maps are the identity on `Ω`. -/
theorem foldMap_of_mem (o : Option A.ι) {x : E} (hx : x ∈ Ω) : A.foldMap o x = x := by
  cases o with
  | none => rfl
  | some i => exact GraphChart.fold_of_mem hx

omit [FiniteDimensional ℝ E] in
/-- The fold domains are open. -/
theorem isOpen_foldDomain (o : Option A.ι) : IsOpen (A.foldDomain o) := by
  cases o with
  | none => exact isOpen_interior
  | some i => exact (A.chart i).isOpen_cylinder _ _

/-- The fold domain of a piece, as an open set. -/
def foldDomainOpens (o : Option A.ι) : TopologicalSpace.Opens E :=
  ⟨A.foldDomain o, A.isOpen_foldDomain o⟩

omit [FiniteDimensional ℝ E] in
/-- The fold domain of a boundary chart is its open cylinder. -/
theorem foldDomainOpens_some (i : A.ι) :
    A.foldDomainOpens (some i) = (A.chart i).openCylinder := by
  ext x
  change x ∈ (A.chart i).cylinder A.r A.h ↔ x ∈ (A.chart i).cylinder (A.chart i).r (A.chart i).h
  rw [A.chart_r, A.chart_h]

/-- Each function of the partition is supported in its fold domain. -/
theorem tsupport_partition_subset_foldDomain (o : Option A.ι) :
    tsupport (A.partition o) ⊆ A.foldDomain o := by
  cases o with
  | none => exact A.tsupport_partition_none
  | some i =>
    exact (A.tsupport_partition_some i).trans
      ((A.chart i).cylinder_mono (half_le_self A.r_pos.le) (half_le_self A.h_pos.le))

/-- Each function of the partition vanishes outside its fold domain. -/
theorem partition_eq_zero_of_notMem (o : Option A.ι) {x : E} (hx : x ∉ A.foldDomain o) :
    A.partition o x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx (A.tsupport_partition_subset_foldDomain o h)

/-! ### Atlas operators -/

section AtlasOperator

variable {G : Type*} [AddCommGroup G] [Module ℝ G]

/-- The **atlas operator** assembled from linear piece maps `T o`:
`A.atlasOperator T f x = Σ_o ψ o x • T o f x`, with `ψ = A.partition`. The extension by reflection
(`GraphAtlas.extension`, `T o f = f ∘ σ o`) and the higher-order extension
(`GraphAtlas.babichExtension`, `Sobolev/Extension/CkDomain.lean`) are atlas operators. -/
def atlasOperator (T : Option A.ι → (E → G) →ₗ[ℝ] (E → G)) : (E → G) →ₗ[ℝ] (E → G) where
  toFun f x := ∑ o, A.partition o x • T o f x
  map_add' f g := by
    funext x
    simp only [map_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    funext x
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun o _ ↦ smul_comm _ _ _

/-- The atlas operator is the sum over the charts of the partition function times the local
operator. -/
theorem atlasOperator_apply (T : Option A.ι → (E → G) →ₗ[ℝ] (E → G)) (f : E → G) (x : E) :
    A.atlasOperator T f x = ∑ o, A.partition o x • T o f x :=
  rfl

/-- An atlas operator agrees with `f` at `x ∈ Ω` if every piece map whose partition function is
nonzero near `x` fixes `f` at `x`. -/
theorem atlasOperator_apply_of_mem {T : Option A.ι → (E → G) →ₗ[ℝ] (E → G)} (f : E → G) {x : E}
    (hx : x ∈ Ω) (hT : ∀ o, x ∈ tsupport (A.partition o) → T o f x = f x) :
    A.atlasOperator T f x = f x := by
  rw [atlasOperator_apply]
  have h : ∀ o, A.partition o x • T o f x = A.partition o x • f x := fun o ↦ by
    by_cases hxo : x ∈ tsupport (A.partition o)
    · rw [hT o hxo]
    · rw [image_eq_zero_of_notMem_tsupport hxo, zero_smul, zero_smul]
  simp only [h]
  rw [← Finset.sum_smul, A.sum_partition (subset_closure hx), one_smul]

/-- An atlas operator vanishes outside the union of the supports of the partition, a compact set
independent of `f` (`isCompact_iUnion_tsupport_partition`). -/
theorem support_atlasOperator_subset (T : Option A.ι → (E → G) →ₗ[ℝ] (E → G)) (f : E → G) :
    support (A.atlasOperator T f) ⊆ ⋃ o, tsupport (A.partition o) := by
  intro x hx
  by_contra h
  refine hx ?_
  rw [atlasOperator_apply]
  refine Finset.sum_eq_zero fun o _ ↦ ?_
  rw [image_eq_zero_of_notMem_tsupport fun ho ↦ h (mem_iUnion.2 ⟨o, ho⟩), zero_smul]

/-- A function times a function of the partition is the indicator of its fold domain. -/
theorem partition_smul_eq_indicator (o : Option A.ι) (g : E → G) :
    (fun x ↦ A.partition o x • g x) =
      (A.foldDomain o).indicator fun x ↦ A.partition o x • g x := by
  funext x
  by_cases hx : x ∈ A.foldDomain o
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, A.partition_eq_zero_of_notMem o hx, zero_smul]

end AtlasOperator

section AtlasOperatorMeasure

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {G : Type*} [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- A function a.e. strongly measurable on a fold domain, times the corresponding function of the
partition, is a.e. strongly measurable on `E`. -/
theorem aestronglyMeasurable_partition_smul (o : Option A.ι) {g : E → G}
    (hg : AEStronglyMeasurable g (μ.restrict (A.foldDomain o))) :
    AEStronglyMeasurable (fun x ↦ A.partition o x • g x) μ := by
  rw [A.partition_smul_eq_indicator o g, aestronglyMeasurable_indicator_iff
    (A.isOpen_foldDomain o).measurableSet]
  exact (A.contDiff_partition o).continuous.aestronglyMeasurable.smul hg

/-- `‖ψ o • g‖_{Lᵖ(E)} ≤ ‖g‖_{Lᵖ(fold domain of o)}`. -/
theorem eLpNorm_partition_smul_le (o : Option A.ι) (g : E → G) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ A.partition o x • g x) p μ ≤ eLpNorm g p (μ.restrict (A.foldDomain o)) := by
  by_cases hg : AEStronglyMeasurable g (μ.restrict (A.foldDomain o))
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hg]
    exact le_top
  rw [A.partition_smul_eq_indicator o g, eLpNorm_indicator_eq_eLpNorm_restrict
    (A.isOpen_foldDomain o).measurableSet.nullMeasurableSet]
  refine eLpNorm_mono
    ((A.contDiff_partition o).continuous.aestronglyMeasurable.smul hg) fun x ↦ ?_
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (A.norm_partition_le_one o x)

/-- An atlas operator applied to `f` is a.e. strongly measurable if each piece `T o f` is on its
fold domain. -/
theorem aestronglyMeasurable_atlasOperator {T : Option A.ι → (E → G) →ₗ[ℝ] (E → G)} {f : E → G}
    (hT : ∀ o, AEStronglyMeasurable (T o f) (μ.restrict (A.foldDomain o))) :
    AEStronglyMeasurable (A.atlasOperator T f) μ := by
  have h := Finset.aestronglyMeasurable_sum (μ := μ) Finset.univ
    fun o _ ↦ A.aestronglyMeasurable_partition_smul o (hT o)
  convert h using 1
  funext x
  rw [atlasOperator_apply, Finset.sum_apply]

/-- **`Lᵖ` bound for an atlas operator** (`1 ≤ p`): if each piece `T o f` has `Lᵖ` norm at most
`B` on its fold domain, then
`‖A.atlasOperator T f‖_{Lᵖ(E)} ≤ N B`, `N` the number of pieces. -/
theorem eLpNorm_atlasOperator_le {T : Option A.ι → (E → G) →ₗ[ℝ] (E → G)} {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : E → G} {B : ℝ≥0∞}
    (hB : ∀ o, eLpNorm (T o f) p (μ.restrict (A.foldDomain o)) ≤ B) :
    eLpNorm (A.atlasOperator T f) p μ ≤ Fintype.card (Option A.ι) * B := by
  have e : A.atlasOperator T f = ∑ o, fun x ↦ A.partition o x • T o f x := by
    funext x
    rw [atlasOperator_apply, Finset.sum_apply]
  rw [e]
  refine (eLpNorm_sum_le hp).trans ?_
  refine (Finset.sum_le_sum fun o _ ↦ (A.eLpNorm_partition_smul_le o _ p).trans (hB o)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **An atlas operator maps into `W^{n,p}(E)`** if each piece `T o f` is in `W^{n,p}` of its fold
domain: the pieces are cut off by the partition of unity, extended by zero and summed. -/
theorem memWkp_atlasOperator [μ.IsAddHaarMeasure] [CompleteSpace G]
    {T : Option A.ι → (E → G) →ₗ[ℝ] (E → G)} {f : E → G} {p : ℝ≥0∞} {n : ℕ}
    (hT : ∀ o, MemWkp μ (A.foldDomainOpens o) p n (T o f)) :
    MemWkp μ ⊤ p n (A.atlasOperator T f) := by
  have e : A.atlasOperator T f = ∑ o, (A.foldDomain o).indicator
      fun x ↦ A.partition o x • T o f x := by
    funext x
    rw [atlasOperator_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun o _ ↦ congrFun (A.partition_smul_eq_indicator o _) x
  rw [e]
  refine Finset.sum_induction _ (fun g ↦ MemWkp μ ⊤ p n g) (fun _ _ ha hb ↦ ha.add hb)
    memWkp_zero fun o _ ↦ ?_
  have h1 : ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (_root_.le_top : ((n : ℕ) : ℕ∞) ≤ ⊤)
  exact (hT o).memWkp_indicator_contDiffOn_smul ((A.contDiff_partition o).contDiffOn.of_le h1)
    (A.hasCompactSupport_partition o) (A.tsupport_partition_subset_foldDomain o) ⊤

end AtlasOperatorMeasure

/-! ### The extension operator -/

variable (G : Type*) [AddCommGroup G] [Module ℝ G]

/-- The **extension operator by reflection** of the atlas:
`A.extension G f x = Σ_o ψ o x • f (σ o x)`, with `ψ = A.partition` and `σ = A.foldMap` (the
atlas operator of the piece maps `f ↦ f ∘ σ o`). -/
def extension : (E → G) →ₗ[ℝ] (E → G) :=
  A.atlasOperator fun o ↦ LinearMap.funLeft ℝ G (A.foldMap o)

variable {G}

/-- The extension is the sum over the charts of the partition function times the folded function. -/
theorem extension_apply (f : E → G) (x : E) :
    A.extension G f x = ∑ o, A.partition o x • f (A.foldMap o x) :=
  rfl

/-- **The extension agrees with `f` on `Ω`** (everywhere, not only almost everywhere). -/
theorem extension_apply_of_mem (f : E → G) {x : E} (hx : x ∈ Ω) : A.extension G f x = f x :=
  A.atlasOperator_apply_of_mem f hx fun o _ ↦ congrArg f (A.foldMap_of_mem o hx)

/-- The extension vanishes outside the union of the supports of the partition, a compact set
independent of `f` (`isCompact_iUnion_tsupport_partition`). -/
theorem support_extension_subset (f : E → G) :
    support (A.extension G f) ⊆ ⋃ o, tsupport (A.partition o) :=
  A.support_atlasOperator_subset _ f

/-! ### Measure theory of the fold maps -/

section Measure

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The fold maps are measurable for measurable `Ω`. -/
theorem measurable_foldMap (hΩ : MeasurableSet Ω) (o : Option A.ι) : Measurable (A.foldMap o) := by
  cases o with
  | none => exact measurable_id
  | some i => exact GraphChart.measurable_fold hΩ

/-- The fold maps push `μ` restricted to the fold domains forward to at most `2 μ|Ω`. -/
theorem map_foldMap_le (hΩ : MeasurableSet Ω) (o : Option A.ι) :
    (μ.restrict (A.foldDomain o)).map (A.foldMap o) ≤ (2 : ℝ≥0∞) • μ.restrict Ω := by
  cases o with
  | none =>
    refine (Measure.map_id.trans_le (Measure.restrict_mono interior_subset le_rfl)).trans ?_
    exact Measure.le_iff.2 fun t _ ↦ by
      rw [smul_apply, smul_eq_mul]
      exact le_mul_of_one_le_left zero_le one_le_two
  | some i =>
    change (μ.restrict ((A.chart i).cylinder A.r A.h)).map (A.chart i).fold ≤ _
    rw [← A.chart_r i, ← A.chart_h i]
    exact (A.chart i).map_fold_le μ hΩ

/-- The fold maps are quasi-measure-preserving from the fold domains to `Ω`. -/
theorem quasiMeasurePreserving_foldMap (hΩ : MeasurableSet Ω) (o : Option A.ι) :
    QuasiMeasurePreserving (A.foldMap o) (μ.restrict (A.foldDomain o))
      (μ.restrict Ω) :=
  ⟨(A.measurable_foldMap hΩ o).aemeasurable,
    absolutelyContinuous_map_of_map_le (A.map_foldMap_le μ hΩ o)⟩

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The extension respects equality a.e. on `Ω`**. -/
theorem extension_ae_eq (hΩ : MeasurableSet Ω) {f g : E → G} (h : f =ᵐ[μ.restrict Ω] g) :
    A.extension G f =ᵐ[μ] A.extension G g := by
  have hpiece : ∀ o, ∀ᵐ x ∂μ, x ∈ A.foldDomain o → f (A.foldMap o x) = g (A.foldMap o x) :=
    fun o ↦ (ae_restrict_iff' (A.isOpen_foldDomain o).measurableSet).1
      ((A.quasiMeasurePreserving_foldMap μ hΩ o).ae h)
  filter_upwards [ae_all_iff.2 hpiece] with x hx
  rw [extension_apply, extension_apply]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  by_cases hxo : x ∈ A.foldDomain o
  · rw [hx o hxo]
  · rw [A.partition_eq_zero_of_notMem o hxo, zero_smul, zero_smul]

/-- Each piece of the extension is a.e. strongly measurable. -/
theorem aestronglyMeasurable_piece (hΩ : MeasurableSet Ω) (o : Option A.ι) {f : E → G}
    (hf : AEStronglyMeasurable f (μ.restrict Ω)) :
    AEStronglyMeasurable (fun x ↦ A.partition o x • f (A.foldMap o x)) μ :=
  A.aestronglyMeasurable_partition_smul o
    (hf.comp_of_map_le (A.measurable_foldMap hΩ o).aemeasurable (A.map_foldMap_le μ hΩ o))

/-- The extension of an a.e. strongly measurable function on `Ω` is a.e. strongly measurable. -/
theorem aestronglyMeasurable_extension (hΩ : MeasurableSet Ω) {f : E → G}
    (hf : AEStronglyMeasurable f (μ.restrict Ω)) : AEStronglyMeasurable (A.extension G f) μ :=
  A.aestronglyMeasurable_atlasOperator (T := fun o ↦ LinearMap.funLeft ℝ G (A.foldMap o)) fun o ↦
    hf.comp_of_map_le (A.measurable_foldMap hΩ o).aemeasurable (A.map_foldMap_le μ hΩ o)

/-- The `Lᵖ` norm of a piece: `‖ψ o • (f ∘ σ o)‖_{Lᵖ(E)} ≤ 2^{1/p} ‖f‖_{Lᵖ(Ω)}`. -/
theorem eLpNorm_piece_le (hΩ : MeasurableSet Ω) (o : Option A.ι) {f : E → G}
    (hf : AEStronglyMeasurable f (μ.restrict Ω)) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ A.partition o x • f (A.foldMap o x)) p μ ≤
      2 ^ (1 / p).toReal * eLpNorm f p (μ.restrict Ω) :=
  (A.eLpNorm_partition_smul_le o _ p).trans (eLpNorm_comp_le_of_map_le hf
    (A.measurable_foldMap hΩ o).aemeasurable (A.map_foldMap_le μ hΩ o) p)

/-- **The extension is bounded `Lᵖ(Ω) → Lᵖ(E)`** (`1 ≤ p`):
`‖A.extension G f‖_{Lᵖ(E)} ≤ N 2^{1/p} ‖f‖_{Lᵖ(Ω)}`, `N` the number of pieces. -/
theorem eLpNorm_extension_le (hΩ : MeasurableSet Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → G}
    (hf : AEStronglyMeasurable f (μ.restrict Ω)) :
    eLpNorm (A.extension G f) p μ ≤
      Fintype.card (Option A.ι) * 2 ^ (1 / p).toReal * eLpNorm f p (μ.restrict Ω) :=
  (A.eLpNorm_atlasOperator_le (T := fun o ↦ LinearMap.funLeft ℝ G (A.foldMap o)) hp
    fun o ↦ eLpNorm_comp_le_of_map_le hf (A.measurable_foldMap hΩ o).aemeasurable
      (A.map_foldMap_le μ hΩ o) p).trans_eq (mul_assoc _ _ _).symm

end Measure

end GraphAtlas

/-- **The fold maps of a Lipschitz atlas are Lipschitz on the fold domains.** -/
theorem LipschitzAtlas.lipschitzOnWith_foldMap {Ω : Set E}
    (A : LipschitzAtlas Ω) (o : Option A.ι) :
    ∃ Λ : ℝ≥0, LipschitzOnWith Λ (A.foldMap o) (A.foldDomain o) := by
  cases o with
  | none => exact ⟨1, LipschitzWith.id.lipschitzOnWith⟩
  | some i =>
    have h := GraphChart.lipschitzOnWith_fold (c := A.chart i) (A.lipschitzWith i)
    rw [A.chart_r i, A.chart_h i] at h
    exact ⟨_, h⟩

end PDEResLib
