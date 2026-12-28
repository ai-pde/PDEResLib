import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Extension.CkDomain
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Extension.HalfSpace

/-!
# Extension of `W^{1,p}` from bounded `C¹` domains

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
Banach space and `1 ≤ p ≤ ∞`. For a bounded open set `Ω` with `C¹` boundary
(`HasCkBoundary 1`, `Sobolev/Domains/Graph/Defs.lean`) and an open `V ⊇ closure Ω`, there is a
linear operator `T` on functions `E → F` with `T f = f` on `Ω`, `T f = 0` off a fixed compact
`K ⊆ V`, mapping `W^{1,p}(Ω; F)` to `W^{1,p}(E; F)` for every `p ≥ 1` (Evans §5.4, Thm 1, there
for `C¹` domains in `ℝⁿ`, scalar functions and `p < ∞`).

This file is the case `k = n = 1` of `Sobolev/Extension/CkDomain.lean`: the higher-order
reflection of order `1` is the even reflection (`babichExtension_one`), so in a chart the
reflection across the graph agrees a.e. with the chart piece of order `1`
(`GraphChart.comp_fold_ae_eq_babichPiece_one`), and the results below are corollaries of the
`C^k` ones.

## Main results

* `PDEResLib.GraphChart.memWkp_comp_fold`: for a chart with a `C¹` graph and
  `f ∈ W^{1,p}(Ω ∩ cylinder)`, `f ∘ fold ∈ W^{1,p}(cylinder)`.
* `PDEResLib.GraphAtlas.memWkp_extension`: for an atlas with `C¹` graphs, the extension operator
  by reflection (`GraphAtlas.extension`, `Sobolev/Domains/Atlas/Reflection.lean`) maps `W^{1,p}(Ω)`
  to `W^{1,p}(E)`.
* `PDEResLib.HasCkBoundary.exists_extension_memWkp_one`: **the extension theorem**, function
  form, for all `1 ≤ p ≤ ∞` at once, with support in a given `V ⊇ closure Ω`.

The bundled form (a continuous linear map `W^{1,p}(Ω; F) →L[ℝ] W^{1,p}(E; F)`) is
`WkpSpace.exists_extension_of_hasCkBoundary` in `Sobolev/Extension/C1DomainSpace.lean`.

## Implementation notes

The reflection across a merely Lipschitz graph is bi-Lipschitz, and the same proof would give
the extension on Lipschitz domains once `W^{1,p}` is known to be invariant under bi-Lipschitz
changes of variables (Rademacher, Lusin (N) and an a.e. change-of-variables formula; not in
Core, see `Sobolev/Domains/DESIGN.md` §3).
-/

open MeasureTheory Set Filter TopologicalSpace Bornology
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Flattening a chart -/

section Flatten

variable {ℓ : E →L[ℝ] ℝ} {v : E} (hv : ℓ v = 1) {g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ}
include hv

/-- **The reflection across a graph is a flattened flat reflection**:
`S⁻¹ (R (S x)) = reflectAlong ℓ hv g x`, `S = shearAlong ℓ hv g 0`, `R = flatReflect ℓ v`. -/
theorem shearAlong_symm_flatReflect_shearAlong (x : E) :
    (shearAlong ℓ hv g 0).symm (flatReflect ℓ v (shearAlong ℓ hv g 0 x)) =
      reflectAlong ℓ hv g x := by
  have hπ : kerProjAlong ℓ hv (flatReflect ℓ v (shearAlong ℓ hv g 0 x)) = kerProjAlong ℓ hv x := by
    rw [coe_flatReflect_eq_reflectAlong hv, kerProjAlong_reflectAlong, kerProjAlong_shearAlong]
  rw [shearAlong_symm_apply, hπ, flatReflect_apply, apply_shearAlong, shearAlong_apply,
    reflectAlong_apply]
  module

end Flatten

/-- **The higher-order reflection of order `1` is the even reflection.** -/
theorem babichExtension_one {ℓ : E →L[ℝ] ℝ} {v : E} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (f : E → F) : babichExtension ℓ v 1 f = evenExtension ℓ v f := by
  funext x
  by_cases hx : 0 < ℓ x
  · rw [babichExtension_of_pos 1 f hx, evenExtension_of_pos f hx]
  · rw [evenExtension_of_nonpos f (not_lt.1 hx), babichExtension, ite_eq_right hx]
    simp [babichCoeff_one, babichScale_zero, flatScale_one]

/-! ### The chart lemma -/

section Chart

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Opens E}

omit [CompleteSpace F] in
/-- **In a chart, the fold is the reflection of order `1`**: off the (null) graph,
`f ∘ fold = (evenExtension (f ∘ S⁻¹)) ∘ S = babichPiece c 1 f` on the cylinder, since the
reflection across the graph is `S⁻¹ ∘ R ∘ S` (`shearAlong_symm_flatReflect_shearAlong`). -/
theorem GraphChart.comp_fold_ae_eq_babichPiece_one (c : GraphChart R (Ω : Set E)) (f : E → F) :
    f ∘ c.fold =ᵐ[μ.restrict c.openCylinder] c.babichPiece 1 f := by
  set π := kerProjAlong c.ℓ c.hv
  set S := shearAlong c.ℓ c.hv c.g 0
  have hℓS : ∀ x, c.ℓ (S x) = c.ℓ x - c.g (π x) := fun x ↦ by
    rw [apply_shearAlong, add_zero]
  have hnull := addHaar_graph_eq_zero c.hv μ c.continuous_g.measurable
  filter_upwards [ae_restrict_mem c.openCylinder.isOpen.measurableSet,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hnull)] with x hxc hxg
  have hxg : c.ℓ x ≠ c.g (π x) := hxg
  simp only [GraphChart.babichPiece, babichExtension_one, Function.comp_apply]
  by_cases hxΩ : x ∈ (Ω : Set E)
  · have hlt : c.g (π x) < c.ℓ x :=
      lt_of_le_of_ne (c.subset_supergraph ⟨hxΩ, hxc⟩) (Ne.symm hxg)
    rw [evenExtension_of_pos _ (by rw [hℓS]; linarith), Function.comp_apply,
      Equiv.symm_apply_apply, GraphChart.fold_of_mem hxΩ]
  · have hlt : c.ℓ x < c.g (π x) :=
      lt_of_le_of_ne (GraphChart.le_apply_of_notMem hxΩ hxc) hxg
    rw [evenExtension_of_nonpos _ (by rw [hℓS]; linarith), Function.comp_apply,
      shearAlong_symm_flatReflect_shearAlong c.hv, GraphChart.fold_of_notMem hxΩ]

/-- **Folding `W^{1,p}` functions in a `C¹` chart.** For a chart of the open set `Ω` with a `C¹`
graph and `f ∈ W^{1,p}(Ω ∩ cylinder)` (`1 ≤ p ≤ ∞`), the composition with the fold (the identity
on `Ω`, the reflection across the graph off `Ω`) is in `W^{1,p}(cylinder)`. -/
theorem GraphChart.memWkp_comp_fold (c : GraphChart R (Ω : Set E)) (hg : ContDiff ℝ 1 c.g)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → F} (hf : MemWkp μ (Ω ⊓ c.openCylinder) p 1 f) :
    MemWkp μ c.openCylinder p 1 (f ∘ c.fold) :=
  (c.memWkp_babichPiece (k := 1) (by exact_mod_cast hg) le_rfl hp hf).congr_ae
    (c.comp_fold_ae_eq_babichPiece_one f).symm

end Chart

/-! ### The extension operator of a `C¹` atlas -/

section Atlas

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Opens E}

/-- **The extension operator of a `C¹` atlas maps `W^{1,p}(Ω)` to `W^{1,p}(E)`** (`1 ≤ p ≤ ∞`):
for an atlas of the open set `Ω` whose graphs are `C¹`, `A.extension F f ∈ W^{1,p}(E; F)` for
every `f ∈ W^{1,p}(Ω; F)`. It agrees a.e. with the higher-order extension of order `1`. -/
theorem GraphAtlas.memWkp_extension (A : GraphAtlas R (Ω : Set E))
    (hA : ∀ i, ContDiff ℝ 1 (A.chart i).g) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → F}
    (hf : MemWkp μ Ω p 1 f) : MemWkp μ ⊤ p 1 (A.extension F f) := by
  refine (A.memWkp_babichExtension (k := 1) (fun i ↦ by exact_mod_cast hA i) le_rfl hp
    hf).congr_ae ?_
  have h : ∀ i, ∀ᵐ x ∂μ, x ∈ A.foldDomain (some i) →
      (A.chart i).babichPiece 1 f x = f ((A.chart i).fold x) := fun i ↦ by
    have h := (A.chart i).comp_fold_ae_eq_babichPiece_one (μ := μ) f
    rw [EventuallyEq, ae_restrict_iff' (A.chart i).openCylinder.isOpen.measurableSet] at h
    filter_upwards [h] with x hx hxc
    refine (hx ?_).symm
    change x ∈ (A.chart i).cylinder A.r A.h at hxc
    rwa [← A.chart_r i, ← A.chart_h i] at hxc
  rw [restrict_top_eq]
  filter_upwards [ae_all_iff.2 h] with x hx
  rw [A.babichExtension_apply, A.extension_apply]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  cases o with
  | none => rfl
  | some i =>
    by_cases hxc : x ∈ A.foldDomain (some i)
    · rw [GraphAtlas.babichPieceMap, hx i hxc]
      rfl
    · rw [A.partition_eq_zero_of_notMem _ hxc, zero_smul, zero_smul]

end Atlas

/-! ### The extension theorem -/

section Extension

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E}

/-- **Extension of `W^{1,p}` from bounded `C¹` domains** (Evans §5.4, Thm 1), function form. For
a bounded open `Ω` with `C¹` boundary and an open `V ⊇ closure Ω`, there are a linear operator
`T : (E → F) →ₗ[ℝ] (E → F)` and a compact `K ⊆ V` such that `T f = f` on `Ω`, `T f = 0` off `K`,
`T` respects equality a.e. on `Ω`, and, for **every** `1 ≤ p ≤ ∞`, `T` is bounded
`Lᵖ(Ω) → Lᵖ(E)` and maps `W^{1,p}(Ω; F)` to `W^{1,p}(E; F)`. The case `k = 1` of
`HasCkBoundary.exists_extension_memWkp`. -/
theorem HasCkBoundary.exists_extension_memWkp_one (hC : HasCkBoundary 1 (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {V : Set E} (hV : IsOpen V) (hΩV : closure (Ω : Set E) ⊆ V) :
    ∃ (T : (E → F) →ₗ[ℝ] (E → F)) (K : Set E), IsCompact K ∧ K ⊆ V ∧
      (∀ f, ∀ x ∈ Ω, T f x = f x) ∧ (∀ f, ∀ x ∉ K, T f x = 0) ∧
      (∀ f g, f =ᵐ[μ.restrict Ω] g → T f =ᵐ[μ] T g) ∧
      (∃ C : ℝ≥0, ∀ p, 1 ≤ p → ∀ f, AEStronglyMeasurable f (μ.restrict Ω) →
        AEStronglyMeasurable (T f) μ ∧ eLpNorm (T f) p μ ≤ C * eLpNorm f p (μ.restrict Ω)) ∧
      ∀ p, 1 ≤ p → ∀ f, MemWkp μ Ω p 1 f → MemWkp μ ⊤ p 1 (T f) := by
  have hC1 : HasCkBoundary ((1 : ℕ) : ℕ∞) (Ω : Set E) := by exact_mod_cast hC
  obtain ⟨T, K, hK, hKV, hTΩ, hTK, hTae, hTb, hTW⟩ :=
    hC1.exists_extension_memWkp μ F hb hV hΩV
  exact ⟨T, K, hK, hKV, hTΩ, hTK, hTae, hTb, fun p hp f hf ↦ hTW p hp 1 le_rfl f hf⟩

end Extension

end PDEResLib
