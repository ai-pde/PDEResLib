import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Extension.HigherOrder
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Atlas.Reflection
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.DiffeoHigher
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Zero

/-!
# Extension of `W^{k,p}` from bounded `C^k` domains

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
Banach space and `k : ℕ`. For a bounded open set `Ω` with `C^k` boundary (`HasCkBoundary k`) and
an open `V ⊇ closure Ω` there is **one** linear operator `T` on functions `E → F` with `T f = f`
on `Ω`, `T f = 0` off a fixed compact `K ⊆ V`, bounded `Lᵖ(Ω) → Lᵖ(E)` with a constant
independent of `p`, and mapping `W^{n,p}(Ω; F)` to `W^{n,p}(E; F)` for **every** `n ≤ k` and
every `1 ≤ p ≤ ∞` (Evans §5.4, Thm 1 and the remark after it; Stein, *Singular integrals*, VI.3
for the higher-order reflection).

This is the base file for the extension from `C^k` domains: the `W^{1,p}` extension from `C¹`
domains (`Sobolev/Extension/C1Domain.lean`, `Sobolev/Extension/C1DomainSpace.lean`) is
the case `k = n = 1`.

## Main definitions

* `PDEResLib.GraphChart.openCylinder c` and `PDEResLib.GraphChart.flatCylinder c`: the cylinder
  of a chart and its image under the shear `S x = x - g (π x) • v`, as open sets.
* `PDEResLib.GraphChart.babichPiece c k f`: in a chart, flatten by the shear `S`, apply the
  higher-order reflection of order `k`, and unflatten: `babichExtension (f ∘ S⁻¹) ∘ S`.
* `PDEResLib.GraphAtlas.babichExtension A k : (E → F) →ₗ[ℝ] (E → F)`:
  `f ↦ ψ_none f + Σᵢ ψᵢ (babichPiece (chart i) k f)` with the partition of unity of the atlas.

## Main results

* `PDEResLib.GraphChart.memWkp_babichPiece`: for a `C^k` graph and `n ≤ k`, the chart piece maps
  `W^{n,p}(Ω ∩ cylinder)` to `W^{n,p}(cylinder)`; `PDEResLib.GraphChart.babichPiece_of_mem`: it
  agrees with `f` on `Ω ∩ cylinder`; `PDEResLib.GraphChart.eLpNorm_babichPiece_le`: the `Lᵖ`
  bound with constant `babichConst k = 1 + Σⱼ |cⱼ| (j + 2)`.
* `PDEResLib.GraphAtlas.memWkp_babichExtension`, `PDEResLib.GraphAtlas.eLpNorm_babichExtension_le`,
  `PDEResLib.GraphAtlas.babichExtension_apply_of_mem`, `PDEResLib.GraphAtlas.babichExtension_ae_eq`.
* `PDEResLib.HasCkBoundary.exists_extension_memWkp`: **the extension theorem**, function form.

The bundled form is in `Sobolev/Extension/CkDomainSpace.lean`.

## Proof

In a chart, the shear `S` (a `C^k` diffeomorphism preserving Haar measure, `contDiff_shearAlong`)
maps the cylinder onto a flat cylinder symmetric under the scaled reflections `Rⱼ` of
`Sobolev/Extension/HigherOrder.lean`, and `Ω ∩ cylinder` onto its upper half. The chart
piece is in `W^{n,p}` by `MemWkp.babichExtension` and the chain rule for `C^n` changes of
variables on bounded sets (`MemWkp.comp_contDiff_of_isBounded`); each `ψ_o (piece_o f)` is
compactly supported in its fold domain and extends by zero
(`MemWkp.memWkp_indicator_contDiffOn_smul`).
-/

open MeasureTheory Set Filter Topology TopologicalSpace Bornology Metric Function
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop}

/-! ### Flattening a chart -/

section Flatten

variable {ℓ : E →L[ℝ] ℝ} {v : E} (hv : ℓ v = 1) {g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ}
include hv

/-- The shear `x ↦ x - (g (π x) - c) • v` is of class `C^k` for `g` of class `C^k`. -/
theorem contDiff_shearAlong {k : WithTop ℕ∞} (hg : ContDiff ℝ k g) (c : ℝ) :
    ContDiff ℝ k (shearAlong ℓ hv g c) := by
  have : (shearAlong ℓ hv g c : E → E) = fun x ↦ x - (g (kerProjAlong ℓ hv x) - c) • v :=
    funext fun x ↦ shearAlong_apply ℓ hv g c x
  rw [this]
  exact contDiff_id.sub (((hg.comp (kerProjAlong ℓ hv).contDiff).sub contDiff_const).smul
    contDiff_const)

/-- The inverse shear is of class `C^k` for `g` of class `C^k`. -/
theorem contDiff_shearAlong_symm {k : WithTop ℕ∞} (hg : ContDiff ℝ k g) (c : ℝ) :
    ContDiff ℝ k (shearAlong ℓ hv g c).symm := by
  have : ((shearAlong ℓ hv g c).symm : E → E) = fun x ↦ x + (g (kerProjAlong ℓ hv x) - c) • v :=
    funext fun x ↦ shearAlong_symm_apply ℓ hv g c x
  rw [this]
  exact contDiff_id.add (((hg.comp (kerProjAlong ℓ hv).contDiff).sub contDiff_const).smul
    contDiff_const)

omit hv in
/-- In finite dimension, flat cylinders are bounded. -/
theorem isBounded_graphCylinder_zero (hv : ℓ v = 1) (c : E) (ρ η : ℝ) :
    IsBounded (graphCylinder ℓ hv 0 c ρ η) := by
  refine (isBounded_closedBall (x := c) (r := ρ + (η + |ℓ c|) * ‖v‖)).subset fun x hx ↦ ?_
  rw [mem_graphCylinder, Pi.zero_apply, sub_zero] at hx
  rw [mem_closedBall, dist_eq_norm]
  refine (norm_sub_le_kerProjAlong_add_abs (hv := hv) c x).trans ?_
  have h : |ℓ x - ℓ c| ≤ η + |ℓ c| := (abs_sub _ _).trans (by linarith [hx.2])
  have := mul_le_mul_of_nonneg_right h (norm_nonneg v)
  linarith [hx.1]

end Flatten

/-- The cylinder of a chart, as an open set. -/
def GraphChart.openCylinder {S : Set E} (c : GraphChart R S) : Opens E :=
  ⟨c.cylinder c.r c.h, c.isOpen_cylinder _ _⟩

/-- The open cylinder of a chart as a set. -/
@[simp]
theorem GraphChart.coe_openCylinder {S : Set E} (c : GraphChart R S) :
    (c.openCylinder : Set E) = c.cylinder c.r c.h :=
  rfl

/-! ### Linearity of the higher-order reflection -/

section Linear

variable {ℓ : E →L[ℝ] ℝ} {v : E} {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- The Babich extension is additive. -/
theorem babichExtension_add (k : ℕ) (f g : E → F) :
    babichExtension ℓ v k (f + g) = babichExtension ℓ v k f + babichExtension ℓ v k g := by
  funext x
  by_cases hx : 0 < ℓ x
  · simp [babichExtension, hx]
  · simp [babichExtension, hx, smul_add, Finset.sum_add_distrib]

/-- The Babich extension is homogeneous. -/
theorem babichExtension_smul (k : ℕ) (a : ℝ) (f : E → F) :
    babichExtension ℓ v k (a • f) = a • babichExtension ℓ v k f := by
  funext x
  by_cases hx : 0 < ℓ x
  · simp [babichExtension, hx]
  · simp [babichExtension, hx, Finset.smul_sum, smul_comm a]

end Linear

/-! ### The chart pieces -/

/-- The image of a restriction of `μ` under a `μ`-preserving map is at most `1 • μ`. -/
theorem map_restrict_le_one_smul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : Set X} {Φ : X → X} (hΦ : MeasurePreserving Φ μ μ) :
    (μ.restrict A).map Φ ≤ (1 : ℝ≥0∞) • μ := by
  rw [one_smul]
  exact (Measure.map_mono Measure.restrict_le_self hΦ.measurable).trans_eq hΦ.map_eq

section Chart

/-- The **chart piece** of the higher-order reflection of order `k`: flatten by the shear
`S x = x - g (π x) • v`, reflect, unflatten: `babichExtension (f ∘ S⁻¹) ∘ S`. -/
def GraphChart.babichPiece {S : Set E} (c : GraphChart R S) {F : Type*} [AddCommGroup F]
    [Module ℝ F] (k : ℕ) (f : E → F) : E → F :=
  babichExtension c.ℓ c.v k (f ∘ (shearAlong c.ℓ c.hv c.g 0).symm) ∘ shearAlong c.ℓ c.hv c.g 0

/-- The flat cylinder of a chart: the image of its cylinder under the shear. -/
def GraphChart.flatCylinder {S : Set E} (c : GraphChart R S) : Opens E :=
  ⟨graphCylinder c.ℓ c.hv 0 c.center c.r c.h, isOpen_graphCylinder continuous_const _ _ _⟩

/-- The Babich extension in one chart is additive. -/
theorem GraphChart.babichPiece_add {S : Set E} (c : GraphChart R S) {F : Type*}
    [AddCommGroup F] [Module ℝ F] (k : ℕ) (f g : E → F) :
    c.babichPiece k (f + g) = c.babichPiece k f + c.babichPiece k g := by
  rw [GraphChart.babichPiece, show (f + g) ∘ (shearAlong c.ℓ c.hv c.g 0).symm =
    f ∘ (shearAlong c.ℓ c.hv c.g 0).symm + g ∘ (shearAlong c.ℓ c.hv c.g 0).symm from rfl,
    babichExtension_add]
  rfl

/-- The Babich extension in one chart is homogeneous. -/
theorem GraphChart.babichPiece_smul {S : Set E} (c : GraphChart R S) {F : Type*}
    [AddCommGroup F] [Module ℝ F] (k : ℕ) (a : ℝ) (f : E → F) :
    c.babichPiece k (a • f) = a • c.babichPiece k f := by
  rw [GraphChart.babichPiece, show (a • f) ∘ (shearAlong c.ℓ c.hv c.g 0).symm =
    a • (f ∘ (shearAlong c.ℓ c.hv c.g 0).symm) from rfl, babichExtension_smul]
  rfl

variable {Ω : Opens E} (c : GraphChart R (Ω : Set E))

/-- The shear of a chart maps the open cylinder into the flat cylinder. -/
theorem GraphChart.mapsTo_shearAlong :
    MapsTo (shearAlong c.ℓ c.hv c.g 0) c.openCylinder c.flatCylinder := fun x hx ↦ by
  obtain ⟨h₁, h₂⟩ := hx
  refine ⟨?_, ?_⟩
  · rw [map_sub, kerProjAlong_shearAlong, ← map_sub]
    exact h₁
  · rw [Pi.zero_apply, sub_zero, apply_shearAlong, add_zero]
    exact h₂

/-- The inverse shear maps the upper half of the flat cylinder into the domain. -/
theorem GraphChart.mapsTo_shearAlong_symm :
    MapsTo (shearAlong c.ℓ c.hv c.g 0).symm (c.flatCylinder ⊓ openHalfSpace c.ℓ : Opens E)
      (Ω ⊓ c.openCylinder : Opens E) := fun z hz ↦ by
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hz
  rw [Pi.zero_apply, sub_zero] at h₂
  have h₃ : 0 < c.ℓ z := h₃
  have hℓ := apply_shearAlong_symm c.ℓ c.hv (g := c.g) (c := 0) z
  rw [sub_zero] at hℓ
  have hcyl : (shearAlong c.ℓ c.hv c.g 0).symm z ∈ c.cylinder c.r c.h := by
    refine ⟨?_, ?_⟩
    · rwa [map_sub, kerProjAlong_shearAlong_symm, ← map_sub]
    · rwa [hℓ, kerProjAlong_shearAlong_symm, add_sub_cancel_right]
  refine ⟨c.supergraph_subset ⟨hcyl, ?_⟩, hcyl⟩
  rw [hℓ, kerProjAlong_shearAlong_symm]
  linarith

/-- A vertical scaling with factor at most `1` preserves the flat cylinder. -/
theorem GraphChart.mapsTo_flatScale {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    MapsTo (flatScale c.ℓ c.v a) c.flatCylinder c.flatCylinder := fun z hz ↦ by
  obtain ⟨h₁, h₂⟩ := hz
  refine ⟨?_, ?_⟩
  · rwa [map_sub, kerProjAlong_flatScale c.hv, ← map_sub]
  · rw [Pi.zero_apply, sub_zero] at h₂ ⊢
    rw [apply_flatScale c.hv, abs_neg, abs_mul, abs_of_pos ha]
    calc a * |c.ℓ z| ≤ 1 * |c.ℓ z| := by gcongr
      _ < c.h := by rwa [one_mul]

/-- On `Ω ∩ cylinder` the chart piece is `f` itself. -/
theorem GraphChart.babichPiece_of_mem {F : Type*} [AddCommGroup F] [Module ℝ F] (k : ℕ)
    (f : E → F) {x : E} (hxΩ : x ∈ (Ω : Set E)) (hxc : x ∈ c.cylinder c.r c.h) :
    c.babichPiece k f x = f x := by
  have hlt : c.g (kerProjAlong c.ℓ c.hv x) < c.ℓ x :=
    ((c.inter_cylinder_eq_of_isOpen Ω.isOpen le_rfl le_rfl).subset ⟨hxΩ, hxc⟩).2
  have hpos : 0 < c.ℓ (shearAlong c.ℓ c.hv c.g 0 x) := by
    rw [apply_shearAlong, add_zero]
    linarith
  simp only [GraphChart.babichPiece, Function.comp_apply, babichExtension_of_pos _ _ hpos,
    Equiv.symm_apply_apply]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The chart piece maps `W^{n,p}(Ω ∩ cylinder)` to `W^{n,p}(cylinder)`** for a `C^k` graph,
`n ≤ k` and `1 ≤ p ≤ ∞`. -/
theorem GraphChart.memWkp_babichPiece {k n : ℕ} (hg : ContDiff ℝ k c.g) (hn : n ≤ k)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → F} (hf : MemWkp μ (Ω ⊓ c.openCylinder) p n f) :
    MemWkp μ c.openCylinder p n (c.babichPiece k f) := by
  have hgn : ContDiff ℝ n c.g := hg.of_le (by exact_mod_cast hn)
  have hSm := measurePreserving_shearAlong c.ℓ c.hv μ (g := c.g) (c := 0)
    c.continuous_g.measurable
  have hS'm := measurePreserving_shearAlong_symm c.ℓ c.hv μ (g := c.g) (c := 0)
    c.continuous_g.measurable
  have h₁ : MemWkp μ (c.flatCylinder ⊓ openHalfSpace c.ℓ) p n
      (f ∘ (shearAlong c.ℓ c.hv c.g 0).symm) :=
    hf.comp_contDiff_of_isBounded (contDiff_shearAlong_symm c.hv hgn 0)
      ((isBounded_graphCylinder_zero c.hv _ _ _).subset inter_subset_left)
      c.mapsTo_shearAlong_symm ENNReal.one_ne_top (map_restrict_le_one_smul hS'm)
  have h₂ := h₁.babichExtension c.hv hn
    (fun j ↦ c.mapsTo_flatScale (babichScale_pos j) (babichScale_le_one j)) hp
  exact h₂.comp_contDiff_of_isBounded (contDiff_shearAlong c.hv hgn 0)
    (c.isBounded_cylinder _ _) c.mapsTo_shearAlong ENNReal.one_ne_top
    (map_restrict_le_one_smul hSm)

omit [CompleteSpace F] in
/-- **`Lᵖ` bound for the chart piece** (`1 ≤ p`):
`‖babichPiece c k f‖_{Lᵖ(cylinder)} ≤ babichConst k ‖f‖_{Lᵖ(Ω ∩ cylinder)}`. -/
theorem GraphChart.eLpNorm_babichPiece_le (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → F}
    (hf : AEStronglyMeasurable f (μ.restrict (Ω ⊓ c.openCylinder : Opens E))) :
    AEStronglyMeasurable (c.babichPiece k f) (μ.restrict c.openCylinder) ∧
      eLpNorm (c.babichPiece k f) p (μ.restrict c.openCylinder) ≤
        ENNReal.ofReal (babichConst k) *
          eLpNorm f p (μ.restrict (Ω ⊓ c.openCylinder : Opens E)) := by
  set S := shearAlong c.ℓ c.hv c.g 0
  have hSm := measurePreserving_shearAlong c.ℓ c.hv μ (g := c.g) (c := 0)
    c.continuous_g.measurable
  have hS'm := measurePreserving_shearAlong_symm c.ℓ c.hv μ (g := c.g) (c := 0)
    c.continuous_g.measurable
  have hZp := (c.flatCylinder ⊓ openHalfSpace c.ℓ).isOpen.measurableSet
  have hdom' : (μ.restrict (c.flatCylinder ⊓ openHalfSpace c.ℓ : Opens E)).map S.symm ≤
      (1 : ℝ≥0∞) • μ.restrict (Ω ⊓ c.openCylinder : Opens E) :=
    map_restrict_le_smul_restrict_of_mapsTo hZp (Ω ⊓ c.openCylinder).isOpen.measurableSet
      hS'm.measurable.aemeasurable c.mapsTo_shearAlong_symm (map_restrict_le_one_smul hS'm)
  have hdom : (μ.restrict c.openCylinder).map S ≤ (1 : ℝ≥0∞) • μ.restrict c.flatCylinder :=
    map_restrict_le_smul_restrict_of_mapsTo c.openCylinder.isOpen.measurableSet
      c.flatCylinder.isOpen.measurableSet hSm.measurable.aemeasurable c.mapsTo_shearAlong
      (map_restrict_le_one_smul hSm)
  have hw := hf.comp_of_map_le hS'm.measurable.aemeasurable hdom'
  obtain ⟨hm, hb⟩ := eLpNorm_babichExtension_le c.hv (k := k)
    (fun j ↦ c.mapsTo_flatScale (babichScale_pos j) (babichScale_le_one j)) hp hw
  refine ⟨hm.comp_of_map_le hSm.measurable.aemeasurable hdom, ?_⟩
  refine (eLpNorm_comp_le_of_map_le hm hSm.measurable.aemeasurable hdom p).trans ?_
  rw [ENNReal.one_rpow, one_mul]
  refine hb.trans ?_
  gcongr
  refine (eLpNorm_comp_le_of_map_le hf hS'm.measurable.aemeasurable hdom' p).trans ?_
  rw [ENNReal.one_rpow, one_mul]

end Chart

/-! ### The extension operator of a `C^k` atlas -/

section Atlas

variable [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens E}

/-- The pieces of the higher-order extension of an atlas: `f` itself for the interior piece and
the chart piece `babichPiece (chart i) k f` for the piece `some i`. -/
def GraphAtlas.babichPieceMap (A : GraphAtlas R (Ω : Set E)) (k : ℕ) :
    Option A.ι → (E → F) → E → F
  | none => id
  | some i => (A.chart i).babichPiece k

variable (F) in
/-- The **higher-order extension operator** of order `k` of an atlas:
`f ↦ Σ_o ψ_o (piece_o f)`, `ψ` the partition of unity of the atlas (the atlas operator
`GraphAtlas.atlasOperator` of the piece maps `babichPieceMap k o`). -/
def GraphAtlas.babichExtension (A : GraphAtlas R (Ω : Set E)) (k : ℕ) :
    (E → F) →ₗ[ℝ] (E → F) :=
  A.atlasOperator fun o ↦
    { toFun := A.babichPieceMap k o
      map_add' := fun f g ↦ by
        cases o with
        | none => rfl
        | some i => exact (A.chart i).babichPiece_add k f g
      map_smul' := fun a f ↦ by
        cases o with
        | none => rfl
        | some i => exact (A.chart i).babichPiece_smul k a f }

/-- The Babich extension is the sum over the charts of the partition function times the local
extension. -/
theorem GraphAtlas.babichExtension_apply (A : GraphAtlas R (Ω : Set E)) (k : ℕ) (f : E → F)
    (x : E) : A.babichExtension F k f x = ∑ o, A.partition o x • A.babichPieceMap k o f x :=
  rfl

/-- **The higher-order extension agrees with `f` on `Ω`** (everywhere). -/
theorem GraphAtlas.babichExtension_apply_of_mem (A : GraphAtlas R (Ω : Set E)) (k : ℕ)
    (f : E → F) {x : E} (hx : x ∈ (Ω : Set E)) : A.babichExtension F k f x = f x := by
  refine A.atlasOperator_apply_of_mem f hx fun o hxs ↦ ?_
  cases o with
  | none => rfl
  | some i =>
    have hxc := A.tsupport_partition_subset_foldDomain (some i) hxs
    change x ∈ (A.chart i).cylinder A.r A.h at hxc
    rw [← A.chart_r i, ← A.chart_h i] at hxc
    exact (A.chart i).babichPiece_of_mem k f hx hxc

/-- The higher-order extension vanishes outside the union of the supports of the partition. -/
theorem GraphAtlas.support_babichExtension_subset (A : GraphAtlas R (Ω : Set E)) (k : ℕ)
    (f : E → F) : support (A.babichExtension F k f) ⊆ ⋃ o, tsupport (A.partition o) :=
  A.support_atlasOperator_subset _ f

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The fold domain of a piece, as an open set. -/
private def foldDomainOpens (A : GraphAtlas R (Ω : Set E)) (o : Option A.ι) : Opens E :=
  ⟨A.foldDomain o, A.isOpen_foldDomain o⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The fold domain of a boundary chart is its open cylinder. -/
private theorem foldDomainOpens_some (A : GraphAtlas R (Ω : Set E)) (i : A.ι) :
    foldDomainOpens A (some i) = (A.chart i).openCylinder := by
  ext x
  change x ∈ (A.chart i).cylinder A.r A.h ↔ x ∈ (A.chart i).cylinder (A.chart i).r (A.chart i).h
  rw [A.chart_r, A.chart_h]

/-- `Lᵖ` bound for a piece on its fold domain. -/
private theorem eLpNorm_babichPieceMap_le (A : GraphAtlas R (Ω : Set E)) (k : ℕ) (o : Option A.ι)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → F} (hf : AEStronglyMeasurable f (μ.restrict Ω)) :
    AEStronglyMeasurable (A.babichPieceMap k o f) (μ.restrict (A.foldDomain o)) ∧
      eLpNorm (A.babichPieceMap k o f) p (μ.restrict (A.foldDomain o)) ≤
        ENNReal.ofReal (babichConst k) * eLpNorm f p (μ.restrict Ω) := by
  cases o with
  | none =>
    have e : A.foldDomain none = (Ω : Set E) := Ω.isOpen.interior_eq
    rw [e]
    exact ⟨hf, le_mul_of_one_le_left bot_le
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_babichConst k))⟩
  | some i =>
    have e : A.foldDomain (some i) = ((A.chart i).openCylinder : Set E) :=
      congrArg (fun U : Opens E ↦ (U : Set E)) (foldDomainOpens_some A i)
    rw [e]
    obtain ⟨h₁, h₂⟩ := (A.chart i).eLpNorm_babichPiece_le k hp
      (hf.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
    refine ⟨h₁, h₂.trans ?_⟩
    gcongr
    exact inf_le_left

/-- **`Lᵖ` bound for the higher-order extension** (`1 ≤ p`):
`‖A.babichExtension F k f‖_{Lᵖ(E)} ≤ N babichConst k ‖f‖_{Lᵖ(Ω)}`, `N` the number of pieces,
and the extension is a.e. strongly measurable. -/
theorem GraphAtlas.eLpNorm_babichExtension_le (A : GraphAtlas R (Ω : Set E)) (k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → F} (hf : AEStronglyMeasurable f (μ.restrict Ω)) :
    AEStronglyMeasurable (A.babichExtension F k f) μ ∧
      eLpNorm (A.babichExtension F k f) p μ ≤
        Fintype.card (Option A.ι) * ENNReal.ofReal (babichConst k) *
          eLpNorm f p (μ.restrict Ω) := by
  have h := fun o ↦ eLpNorm_babichPieceMap_le (μ := μ) A k o hp hf
  refine ⟨A.aestronglyMeasurable_atlasOperator fun o ↦ (h o).1, ?_⟩
  rw [mul_assoc]
  exact A.eLpNorm_atlasOperator_le hp fun o ↦ (h o).2

/-- **The higher-order extension respects equality a.e. on `Ω`**. -/
theorem GraphAtlas.babichExtension_ae_eq (A : GraphAtlas R (Ω : Set E)) (k : ℕ) {f g : E → F}
    (h : f =ᵐ[μ.restrict Ω] g) : A.babichExtension F k f =ᵐ[μ] A.babichExtension F k g := by
  have h0 : f - g =ᵐ[μ.restrict Ω] 0 := by
    filter_upwards [h] with x hx
    rw [Pi.sub_apply, hx, sub_self, Pi.zero_apply]
  have hm : AEStronglyMeasurable (f - g) (μ.restrict Ω) :=
    aestronglyMeasurable_zero.congr h0.symm
  obtain ⟨h₁, h₂⟩ := A.eLpNorm_babichExtension_le k le_rfl hm
  rw [eLpNorm_congr_ae h0, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero,
    eLpNorm_eq_zero_iff one_ne_zero, map_sub] at h₂
  filter_upwards [h₂] with x hx
  rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hx
  exact hx

variable [CompleteSpace F]

/-- **The higher-order extension of a `C^k` atlas maps `W^{n,p}(Ω)` to `W^{n,p}(E)`** for
`n ≤ k` and `1 ≤ p ≤ ∞`. -/
theorem GraphAtlas.memWkp_babichExtension (A : GraphAtlas R (Ω : Set E)) {k n : ℕ}
    (hA : ∀ i, ContDiff ℝ k (A.chart i).g) (hn : n ≤ k) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → F}
    (hf : MemWkp μ Ω p n f) : MemWkp μ ⊤ p n (A.babichExtension F k f) := by
  have e : A.babichExtension F k f = ∑ o, (A.foldDomain o).indicator
      (fun x ↦ A.partition o x • A.babichPieceMap k o f x) := by
    funext x
    rw [A.babichExtension_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    exact congrFun (A.partition_smul_eq_indicator o _) x
  rw [e]
  refine Finset.sum_induction _ (fun g ↦ MemWkp μ ⊤ p n g) (fun _ _ ha hb ↦ ha.add hb)
    memWkp_zero fun o _ ↦ ?_
  have hfo : MemWkp μ (foldDomainOpens A o) p n (A.babichPieceMap k o f) := by
    cases o with
    | none =>
      exact hf.mono_set (show foldDomainOpens A none ≤ Ω from fun x hx ↦ interior_subset hx)
    | some i =>
      rw [foldDomainOpens_some]
      exact (A.chart i).memWkp_babichPiece (hA i) hn hp (hf.mono_set inf_le_left)
  have h1 : ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (_root_.le_top : ((n : ℕ) : ℕ∞) ≤ ⊤)
  exact hfo.memWkp_indicator_contDiffOn_smul ((A.contDiff_partition o).contDiffOn.of_le h1)
    (A.hasCompactSupport_partition o) (A.tsupport_partition_subset_foldDomain o) ⊤

end Atlas

/-! ### The extension theorem -/

section Extension

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E}

/-- **Extension of `W^{k,p}` from bounded `C^k` domains**, function form. For `k : ℕ`, a bounded
open `Ω` with `C^k` boundary and an open `V ⊇ closure Ω`, there are a linear operator
`T : (E → F) →ₗ[ℝ] (E → F)` and a compact `K ⊆ V` such that `T f = f` on `Ω`, `T f = 0` off `K`,
`T` respects equality a.e. on `Ω`, `T` is bounded `Lᵖ(Ω) → Lᵖ(E)` with a constant `C`
independent of `p ≥ 1`, and `T` maps `W^{n,p}(Ω; F)` to `W^{n,p}(E; F)` for **every** `n ≤ k`
and `1 ≤ p ≤ ∞`. -/
theorem HasCkBoundary.exists_extension_memWkp {k : ℕ} (hC : HasCkBoundary k (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {V : Set E} (hV : IsOpen V) (hΩV : closure (Ω : Set E) ⊆ V) :
    ∃ (T : (E → F) →ₗ[ℝ] (E → F)) (K : Set E), IsCompact K ∧ K ⊆ V ∧
      (∀ f, ∀ x ∈ Ω, T f x = f x) ∧ (∀ f, ∀ x ∉ K, T f x = 0) ∧
      (∀ f g, f =ᵐ[μ.restrict Ω] g → T f =ᵐ[μ] T g) ∧
      (∃ C : ℝ≥0, ∀ p, 1 ≤ p → ∀ f, AEStronglyMeasurable f (μ.restrict Ω) →
        AEStronglyMeasurable (T f) μ ∧ eLpNorm (T f) p μ ≤ C * eLpNorm f p (μ.restrict Ω)) ∧
      ∀ p, 1 ≤ p → ∀ n ≤ k, ∀ f, MemWkp μ Ω p n f → MemWkp μ ⊤ p n (T f) := by
  obtain ⟨A⟩ := hC.nonempty_ckAtlas hb
  have hA : ∀ i, ContDiff ℝ k (A.chart i).g := fun i ↦ (A.chart i).mem_class
  obtain ⟨χ, hχ, hχc, hχV, hχ1, hχI⟩ :=
    exists_contDiff_eqOn_one_tsupport_subset_mem_Icc hb.isCompact_closure hV hΩV
  set B := A.toGraphAtlas.babichExtension F k
  let T : (E → F) →ₗ[ℝ] (E → F) :=
    { toFun := fun f x ↦ χ x • B f x
      map_add' := fun f g ↦ by
        funext x
        simp only [map_add, Pi.add_apply, smul_add]
      map_smul' := fun a f ↦ by
        funext x
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
        exact smul_comm _ _ _ }
  have hT : ∀ f x, T f x = χ x • B f x := fun _ _ ↦ rfl
  refine ⟨T, tsupport χ, hχc, hχV, fun f x hx ↦ ?_, fun f x hx ↦ ?_, fun f g hfg ↦ ?_,
    ⟨(Fintype.card (Option A.ι) : ℝ≥0) * (babichConst k).toNNReal, fun p hp f hf ↦ ⟨?_, ?_⟩⟩,
    fun p hp n hn f hf ↦ ?_⟩
  · rw [hT, A.toGraphAtlas.babichExtension_apply_of_mem k f hx, hχ1 (subset_closure hx),
      Pi.one_apply, one_smul]
  · rw [hT, image_eq_zero_of_notMem_tsupport hx, zero_smul]
  · filter_upwards [A.toGraphAtlas.babichExtension_ae_eq (μ := μ) k hfg] with x hx
    rw [hT, hT, hx]
  · exact hχ.continuous.aestronglyMeasurable.smul
      (A.toGraphAtlas.eLpNorm_babichExtension_le k hp hf).1
  · calc eLpNorm (T f) p μ ≤ eLpNorm (B f) p μ := eLpNorm_mono
          (hχ.continuous.aestronglyMeasurable.smul
            (A.toGraphAtlas.eLpNorm_babichExtension_le k hp hf).1) fun x ↦ by
          rw [hT, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχI x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hχI x).2
      _ ≤ _ := (A.toGraphAtlas.eLpNorm_babichExtension_le k hp hf).2
      _ = _ := by
          rw [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.ofReal]
  · have h1 : ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast (_root_.le_top : ((n : ℕ) : ℕ∞) ≤ ⊤)
    exact (A.toGraphAtlas.memWkp_babichExtension hA hn hp hf).contDiff_smul_of_hasCompactSupport
      (hχ.of_le h1) hχc

end Extension

end PDEResLib
