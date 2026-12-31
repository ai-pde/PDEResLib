import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Extension.C1Domain
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Lipschitz
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Examples.Basic

/-!
# Extension of `W^{1,p}` from bounded Lipschitz domains

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
Banach space and `1 ≤ p ≤ ∞`. For a bounded open set `Ω` with Lipschitz boundary
(`HasLipschitzBoundary`, `Sobolev/Domains/Graph/Defs.lean`) and an open `V ⊇ closure Ω`, there is a
linear operator `T` on functions `E → F` with `T f = f` on `Ω`, `T f = 0` off a fixed compact
`K ⊆ V`, bounded `Lᵖ(Ω) → Lᵖ(E)` with a constant independent of `p`, and mapping `W^{1,p}(Ω; F)`
to `W^{1,p}(E; F)` for every `p ≥ 1` (Stein, *Singular integrals*, VI.3, there for all `W^{k,p}`
by a different operator; for `W^{1,p}` by reflection: Evans–Gariepy, *Measure theory and fine
properties of functions*, §4.4, Thm 1).

The operator is the extension by reflection of a Lipschitz atlas, `GraphAtlas.extension`
(`Sobolev/Domains/Atlas/Reflection.lean`): `T f = χ Σ_o ψ_o (f ∘ σ_o)`, with `σ_o` the folds across
the Lipschitz graphs of the charts. Since a domain with `C¹` boundary has Lipschitz boundary
(`HasCkBoundary.hasLipschitzBoundary`), the `C¹` extension theorems of
`Sobolev/Extension/C1Domain.lean` are special cases.

## Main results

* `PDEResLib.GraphChart.memWkp_babichPiece_one_of_lipschitzWith`,
  `PDEResLib.GraphChart.memWkp_comp_fold_of_lipschitzWith`: for a chart with a Lipschitz graph and
  `f ∈ W^{1,p}(Ω ∩ cylinder)`, `f ∘ fold ∈ W^{1,p}(cylinder)`.
* `PDEResLib.GraphAtlas.memWkp_extension_of_lipschitzWith`: for an atlas with Lipschitz graphs,
  the extension operator by reflection maps `W^{1,p}(Ω)` to `W^{1,p}(E)`.
* `PDEResLib.HasLipschitzBoundary.exists_extension_memWkp_one`: **the extension theorem**,
  function form, for all `1 ≤ p ≤ ∞` at once, with support in a given `V ⊇ closure Ω` and the
  `Lᵖ` constant `2 N` (`N` the number of pieces of the atlas).
* `PDEResLib.exists_extension_memWkp_one_pi_Ioo`: the case of an open box `PDEResLib.openBox a b`
  in `ι → ℝ` (in particular the unit cube, the unit ball of the sup norm); boxes in linear
  coordinates `e : E ≃L[ℝ] (ι → ℝ)` are `PDEResLib.boxOpens e a b`.

The bundled form is in `Sobolev/Extension/LipschitzDomainSpace.lean`.

## Proof

In a chart, the fold is, off the (null) graph, the flat even reflection conjugated by the shear
`S x = x - g (π x) • v` (`GraphChart.comp_fold_ae_eq_babichPiece_one`). For an `L`-Lipschitz
graph `g` the shear and its inverse are Lipschitz (`lipschitzWith_shearAlong`) and preserve Haar
measure, so `W^{1,p}` is preserved by the bi-Lipschitz change of variables
`MemWkp.comp_lipschitzOnWith` (`Sobolev/Calculus/ChangeOfVariables/Lipschitz.lean`), and the flat
even reflection preserves `W^{1,p}` of a symmetric set (`MemWkp.babichExtension` with `k = 1`).
-/

open MeasureTheory Set Filter Topology TopologicalSpace Bornology Metric Function
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The chart lemma -/

section Chart

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Opens E}

/-- **The chart piece of order `1` for a Lipschitz graph**: for a chart of the open set `Ω` with
an `L`-Lipschitz graph and `f ∈ W^{1,p}(Ω ∩ cylinder)` (`1 ≤ p ≤ ∞`), the flattened even
reflection `babichPiece c 1 f` is in `W^{1,p}(cylinder)`. -/
theorem GraphChart.memWkp_babichPiece_one_of_lipschitzWith (c : GraphChart R (Ω : Set E))
    {L : ℝ≥0} (hg : LipschitzWith L c.g) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → F}
    (hf : MemWkp μ (Ω ⊓ c.openCylinder) p 1 f) :
    MemWkp μ c.openCylinder p 1 (c.babichPiece 1 f) := by
  have hSm := measurePreserving_shearAlong c.ℓ c.hv μ (g := c.g) (c := 0)
    c.continuous_g.measurable
  have hS'm := measurePreserving_shearAlong_symm c.ℓ c.hv μ (g := c.g) (c := 0)
    c.continuous_g.measurable
  have h₁ : MemWkp μ (c.flatCylinder ⊓ openHalfSpace c.ℓ) p 1
      (f ∘ (shearAlong c.ℓ c.hv c.g 0).symm) :=
    hf.comp_lipschitzOnWith (lipschitzWith_shearAlong_symm c.ℓ c.hv hg).lipschitzOnWith
      c.mapsTo_shearAlong_symm ENNReal.one_ne_top (map_restrict_le_one_smul hS'm)
  have h₂ := h₁.babichExtension c.hv (k := 1) le_rfl
    (fun j ↦ c.mapsTo_flatScale (babichScale_pos j) (babichScale_le_one j)) hp
  exact h₂.comp_lipschitzOnWith (lipschitzWith_shearAlong c.ℓ c.hv hg).lipschitzOnWith
    c.mapsTo_shearAlong ENNReal.one_ne_top (map_restrict_le_one_smul hSm)

/-- **Folding `W^{1,p}` functions in a Lipschitz chart.** For a chart of the open set `Ω` with an
`L`-Lipschitz graph and `f ∈ W^{1,p}(Ω ∩ cylinder)` (`1 ≤ p ≤ ∞`), the composition with the fold
(the identity on `Ω`, the reflection across the graph off `Ω`) is in `W^{1,p}(cylinder)`. -/
theorem GraphChart.memWkp_comp_fold_of_lipschitzWith (c : GraphChart R (Ω : Set E)) {L : ℝ≥0}
    (hg : LipschitzWith L c.g) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → F}
    (hf : MemWkp μ (Ω ⊓ c.openCylinder) p 1 f) : MemWkp μ c.openCylinder p 1 (f ∘ c.fold) :=
  (c.memWkp_babichPiece_one_of_lipschitzWith hg hp hf).congr_ae
    (c.comp_fold_ae_eq_babichPiece_one f).symm

end Chart

/-! ### The extension operator of a Lipschitz atlas -/

section Atlas

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Opens E}

/-- **The extension operator of a Lipschitz atlas maps `W^{1,p}(Ω)` to `W^{1,p}(E)`**
(`1 ≤ p ≤ ∞`): for an atlas of the open set `Ω` whose graphs are Lipschitz,
`A.extension F f ∈ W^{1,p}(E; F)` for every `f ∈ W^{1,p}(Ω; F)`. -/
theorem GraphAtlas.memWkp_extension_of_lipschitzWith (A : GraphAtlas R (Ω : Set E))
    (hA : ∀ i, ∃ L : ℝ≥0, LipschitzWith L (A.chart i).g) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → F}
    (hf : MemWkp μ Ω p 1 f) : MemWkp μ ⊤ p 1 (A.extension F f) := by
  have e : A.extension F f = ∑ o, (A.foldDomain o).indicator
      (fun x ↦ A.partition o x • f (A.foldMap o x)) := by
    funext x
    rw [A.extension_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    by_cases hx : x ∈ A.foldDomain o
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, A.partition_eq_zero_of_notMem o hx, zero_smul]
  rw [e]
  refine Finset.sum_induction _ (fun g ↦ MemWkp μ ⊤ p 1 g) (fun _ _ ha hb ↦ ha.add hb)
    memWkp_zero fun o _ ↦ ?_
  let D : Opens E := ⟨A.foldDomain o, A.isOpen_foldDomain o⟩
  have hfo : MemWkp μ D p 1 (f ∘ A.foldMap o) := by
    cases o with
    | none => exact hf.mono_set (show D ≤ Ω from fun x hx ↦ interior_subset hx)
    | some i =>
      obtain ⟨L, hL⟩ := hA i
      have hD : D = (A.chart i).openCylinder := by
        ext x
        change x ∈ (A.chart i).cylinder A.r A.h ↔
          x ∈ (A.chart i).cylinder (A.chart i).r (A.chart i).h
        rw [A.chart_r, A.chart_h]
      rw [hD]
      exact (A.chart i).memWkp_comp_fold_of_lipschitzWith hL hp (hf.mono_set inf_le_left)
  have h1 : ((1 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (_root_.le_top : ((1 : ℕ) : ℕ∞) ≤ ⊤)
  exact hfo.memWkp_indicator_contDiffOn_smul ((A.contDiff_partition o).contDiffOn.of_le h1)
    (A.hasCompactSupport_partition o) (A.tsupport_partition_subset_foldDomain o) ⊤

end Atlas

/-! ### The extension theorem -/

section Extension

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E}

/-- `2^{1/p} ≤ 2` for `p ≥ 1`. -/
private theorem two_rpow_one_div_le_two {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (2 : ℝ≥0∞) ^ (1 / p).toReal ≤ 2 := by
  have h : (1 / p).toReal ≤ 1 := by
    have h' : 1 / p ≤ 1 := ENNReal.div_le_of_le_mul (by rwa [one_mul])
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h'
  calc (2 : ℝ≥0∞) ^ (1 / p).toReal ≤ 2 ^ (1 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) h
    _ = 2 := ENNReal.rpow_one 2

/-- **Extension of `W^{1,p}` from bounded Lipschitz domains**, function form. For a bounded open
`Ω` with Lipschitz boundary and an open `V ⊇ closure Ω`, there are a linear operator
`T : (E → F) →ₗ[ℝ] (E → F)` and a compact `K ⊆ V` such that `T f = f` on `Ω`, `T f = 0` off `K`,
`T` respects equality a.e. on `Ω`, and, for **every** `1 ≤ p ≤ ∞`, `T` is bounded
`Lᵖ(Ω) → Lᵖ(E)` (with a constant independent of `p`) and maps `W^{1,p}(Ω; F)` to
`W^{1,p}(E; F)`. The `C¹` case `HasCkBoundary.exists_extension_memWkp_one` follows from
`HasCkBoundary.hasLipschitzBoundary`. -/
theorem HasLipschitzBoundary.exists_extension_memWkp_one
    (hL : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E)) {V : Set E}
    (hV : IsOpen V) (hΩV : closure (Ω : Set E) ⊆ V) :
    ∃ (T : (E → F) →ₗ[ℝ] (E → F)) (K : Set E), IsCompact K ∧ K ⊆ V ∧
      (∀ f, ∀ x ∈ Ω, T f x = f x) ∧ (∀ f, ∀ x ∉ K, T f x = 0) ∧
      (∀ f g, f =ᵐ[μ.restrict Ω] g → T f =ᵐ[μ] T g) ∧
      (∃ C : ℝ≥0, ∀ p, 1 ≤ p → ∀ f, AEStronglyMeasurable f (μ.restrict Ω) →
        AEStronglyMeasurable (T f) μ ∧ eLpNorm (T f) p μ ≤ C * eLpNorm f p (μ.restrict Ω)) ∧
      ∀ p, 1 ≤ p → ∀ f, MemWkp μ Ω p 1 f → MemWkp μ ⊤ p 1 (T f) := by
  obtain ⟨A⟩ := hL.nonempty_atlas hb
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  obtain ⟨χ, hχ, hχc, hχV, hχ1, hχI⟩ :=
    exists_contDiff_eqOn_one_tsupport_subset_mem_Icc hb.isCompact_closure hV hΩV
  set B := A.toGraphAtlas.extension F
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
    ⟨(Fintype.card (Option A.ι) : ℝ≥0) * 2, fun p hp f hf ↦ ⟨?_, ?_⟩⟩,
    fun p hp f hf ↦ ?_⟩
  · rw [hT, A.toGraphAtlas.extension_apply_of_mem f hx, hχ1 (subset_closure hx),
      Pi.one_apply, one_smul]
  · rw [hT, image_eq_zero_of_notMem_tsupport hx, zero_smul]
  · filter_upwards [A.toGraphAtlas.extension_ae_eq μ hΩm hfg] with x hx
    rw [hT, hT, hx]
  · exact hχ.continuous.aestronglyMeasurable.smul
      (A.toGraphAtlas.aestronglyMeasurable_extension μ hΩm hf)
  · calc eLpNorm (T f) p μ ≤ eLpNorm (B f) p μ := eLpNorm_mono
          (hχ.continuous.aestronglyMeasurable.smul
            (A.toGraphAtlas.aestronglyMeasurable_extension μ hΩm hf)) fun x ↦ by
          rw [hT, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχI x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hχI x).2
      _ ≤ _ := A.toGraphAtlas.eLpNorm_extension_le μ hΩm hp hf
      _ ≤ (Fintype.card (Option A.ι) : ℝ≥0∞) * 2 * eLpNorm f p (μ.restrict Ω) := by
          gcongr
          exact two_rpow_one_div_le_two hp
      _ = _ := by push_cast; rfl
  · have h1 : ((1 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast (_root_.le_top : ((1 : ℕ) : ℕ∞) ≤ ⊤)
    exact (A.toGraphAtlas.memWkp_extension_of_lipschitzWith
      (fun i ↦ ⟨A.L, A.lipschitzWith i⟩) hp hf).contDiff_smul_of_hasCompactSupport
        (hχ.of_le h1) hχc

/-- The `C¹` extension theorem `HasCkBoundary.exists_extension_memWkp_one` is a special case of
the Lipschitz one. -/
example (hC : HasCkBoundary 1 (Ω : Set E)) (hb : IsBounded (Ω : Set E)) {V : Set E}
    (hV : IsOpen V) (hΩV : closure (Ω : Set E) ⊆ V) :
    ∃ (T : (E → F) →ₗ[ℝ] (E → F)) (K : Set E), IsCompact K ∧ K ⊆ V ∧
      (∀ f, ∀ x ∈ Ω, T f x = f x) ∧ (∀ f, ∀ x ∉ K, T f x = 0) ∧
      (∀ f g, f =ᵐ[μ.restrict Ω] g → T f =ᵐ[μ] T g) ∧
      (∃ C : ℝ≥0, ∀ p, 1 ≤ p → ∀ f, AEStronglyMeasurable f (μ.restrict Ω) →
        AEStronglyMeasurable (T f) μ ∧ eLpNorm (T f) p μ ≤ C * eLpNorm f p (μ.restrict Ω)) ∧
      ∀ p, 1 ≤ p → ∀ f, MemWkp μ Ω p 1 f → MemWkp μ ⊤ p 1 (T f) :=
  (hC.hasLipschitzBoundary le_rfl).exists_extension_memWkp_one μ F hb hV hΩV

end Extension

/-! ### Boxes -/

section Box

variable {ι : Type*} [Fintype ι] (μ : Measure (ι → ℝ)) [μ.IsAddHaarMeasure]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The open box `Π (a i, b i)`, as an open set. -/
def openBox (a b : ι → ℝ) : Opens (ι → ℝ) :=
  ⟨univ.pi fun i ↦ Ioo (a i) (b i), isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo⟩

/-- The open box as a product of open intervals. -/
theorem coe_openBox (a b : ι → ℝ) :
    (openBox a b : Set (ι → ℝ)) = univ.pi fun i ↦ Ioo (a i) (b i) :=
  rfl

/-- An open box is bounded. -/
theorem isBounded_openBox (a b : ι → ℝ) : IsBounded (openBox a b : Set (ι → ℝ)) :=
  (Metric.isBounded_Icc a b).subset fun _ hx ↦
    ⟨fun i ↦ (hx i (mem_univ i)).1.le, fun i ↦ (hx i (mem_univ i)).2.le⟩

/-- **Extension of `W^{1,p}` from a box** (e.g. from the unit cube `(-1, 1)ⁿ`, the unit ball of
the sup norm): for an open box `Q = Π (a i, b i)` and an open `V ⊇ closure Q`, there are a linear
operator `T` and a compact `K ⊆ V` with `T f = f` on `Q`, `T f = 0` off `K`, bounded
`Lᵖ(Q) → Lᵖ` with a constant independent of `p`, and mapping `W^{1,p}(Q; F)` to `W^{1,p}(F)` for
every `1 ≤ p ≤ ∞`. -/
theorem exists_extension_memWkp_one_pi_Ioo (a b : ι → ℝ) {V : Set (ι → ℝ)} (hV : IsOpen V)
    (hQV : closure (openBox a b : Set (ι → ℝ)) ⊆ V) :
    ∃ (T : ((ι → ℝ) → F) →ₗ[ℝ] ((ι → ℝ) → F)) (K : Set (ι → ℝ)), IsCompact K ∧ K ⊆ V ∧
      (∀ f, ∀ x ∈ openBox a b, T f x = f x) ∧ (∀ f, ∀ x ∉ K, T f x = 0) ∧
      (∀ f g, f =ᵐ[μ.restrict (openBox a b)] g → T f =ᵐ[μ] T g) ∧
      (∃ C : ℝ≥0, ∀ p, 1 ≤ p → ∀ f, AEStronglyMeasurable f (μ.restrict (openBox a b)) →
        AEStronglyMeasurable (T f) μ ∧
          eLpNorm (T f) p μ ≤ C * eLpNorm f p (μ.restrict (openBox a b))) ∧
      ∀ p, 1 ≤ p → ∀ f, MemWkp μ (openBox a b) p 1 f → MemWkp μ ⊤ p 1 (T f) :=
  (hasLipschitzBoundary_pi_Ioo a b).exists_extension_memWkp_one μ F (isBounded_openBox a b) hV
    hQV

end Box

section Coordinates

variable {ι : Type*} [Fintype ι]

/-- The box `e⁻¹' Π (a i, b i)` in linear coordinates `e : E ≃L[ℝ] (ι → ℝ)`, as an open set. -/
def boxOpens (e : E ≃L[ℝ] (ι → ℝ)) (a b : ι → ℝ) : Opens E :=
  ⟨e ⁻¹' univ.pi fun i ↦ Ioo (a i) (b i),
    (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).preimage e.continuous⟩

/-- The preimage of an open box under a linear equivalence, as a set. -/
theorem coe_boxOpens (e : E ≃L[ℝ] (ι → ℝ)) (a b : ι → ℝ) :
    (boxOpens e a b : Set E) = e ⁻¹' univ.pi fun i ↦ Ioo (a i) (b i) :=
  rfl

/-- Boxes are bounded. -/
theorem isBounded_boxOpens (e : E ≃L[ℝ] (ι → ℝ)) (a b : ι → ℝ) :
    IsBounded (boxOpens e a b : Set E) := by
  rw [coe_boxOpens, ← e.image_symm_eq_preimage]
  exact (e.symm : (ι → ℝ) →L[ℝ] E).lipschitzWith.isBounded_image (isBounded_openBox a b)

end Coordinates

end PDEResLib
