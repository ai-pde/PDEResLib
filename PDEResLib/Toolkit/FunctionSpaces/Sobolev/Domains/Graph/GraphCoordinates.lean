import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Graph.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Graph coordinates `E ≃ ker ℓ × ℝ`

Let `E` be a real normed space, `ℓ : E →L[ℝ] ℝ` and `v : E` with `ℓ v = 1`. Every `x : E` splits
uniquely as `x = π x + ℓ x • v` with `π x = kerProjAlong ℓ hv x ∈ ker ℓ`. This file records the
algebra of this splitting and its measure theory: for an additive Haar measure `μ` on a
finite-dimensional `E`, the coordinates `x ↦ (π x, ℓ x)` push `μ` forward to a positive multiple of
`ν ⊗ volume` for any additive Haar measure `ν` on `ker ℓ`. Consequences are Tonelli/Fubini in
these coordinates, that maps acting fibrewise along `v` by measure-preserving maps of `ℝ` preserve
`μ`, and that graphs `{ℓ x = g (π x)}` of measurable `g` are `μ`-null.

## Main definitions

* `PDEResLib.kerProdEquivAlong ℓ hv : E ≃L[ℝ] ker ℓ × ℝ`: the graph coordinates
  `x ↦ (π x, ℓ x)`, with inverse `(y, t) ↦ y + t • v`.

## Main results

* `PDEResLib.norm_kerProjAlong_le`: `‖π‖ ≤ 1 + ‖ℓ‖ ‖v‖`. (The algebra of `π`, such as
  `x = π x + ℓ x • v` and `π (x + t • v) = π x`, is in `Sobolev/Domains/Graph/Basic.lean`.)
* `PDEResLib.exists_map_kerProdEquivAlong_eq_smul`: `μ.map (π, ℓ) = c • ν.prod volume`, `c > 0`.
* `PDEResLib.lintegral_eq_lintegral_lintegral_of_map_eq`,
  `PDEResLib.integral_eq_integral_integral_of_map_eq`: Tonelli/Fubini
  `∫ f dμ = c ∫_{ker ℓ} ∫_ℝ f (y + t • v) dt dν(y)`.
* `PDEResLib.measurePreserving_fiberwise`: `x ↦ π x + φ (π x) (ℓ x) • v` preserves `μ` if each
  `φ y` preserves Lebesgue measure on `ℝ`.
* `PDEResLib.addHaar_graph_eq_zero`: the graph `{x | ℓ x = g (π x)}` of a measurable `g` is null.
* `PDEResLib.setLIntegral_graphRegion_eq`: **Tonelli over graph regions**,
  `∫_{π x ∈ A, ℓ x - g (π x) ∈ I} G dμ = c ∫_A ∫_I G (y + (g y + t) • v) dt dν(y)` for a measurable
  `g`, where `μ.map (π, ℓ) = c • ν.prod volume`: the reusable cylinder/band Fubini.

## Implementation notes

Design: `Sobolev/Domains/DESIGN.md` §3 (row "`E ≃L ker ℓ × ℝ`, Haar = c·(product), Fubini").
The Haar scalar is not normalised: it depends on the choice of `ν`, and only its positivity is
used. The shear and reflection across a graph are in `Sobolev/Domains/Graph/Flatten.lean`.
-/

open MeasureTheory Set
open scoped NNReal ENNReal

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ℓ : E →L[ℝ] ℝ} {v : E}

/-! ### The projection along `v` -/

section Projection

variable (hv : ℓ v = 1)

/-- Points of `ker ℓ` are annihilated by `ℓ`. -/
@[simp]
theorem apply_coe_ker (y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) : ℓ (y : E) = 0 :=
  LinearMap.mem_ker.1 y.property

/-- `π (y + t • v) = y` for `y ∈ ker ℓ`. -/
@[simp]
theorem kerProjAlong_coe_add_smul (y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) (t : ℝ) :
    kerProjAlong ℓ hv ((y : E) + t • v) = y := by
  rw [kerProjAlong_add_smul, kerProjAlong_coe]

/-- The operator norm bound `‖π‖ ≤ 1 + ‖ℓ‖ ‖v‖`. -/
theorem norm_kerProjAlong_le : ‖kerProjAlong ℓ hv‖ ≤ 1 + ‖ℓ‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  change ‖(kerProjAlong ℓ hv x : E)‖ ≤ _
  rw [coe_kerProjAlong]
  calc ‖x - ℓ x • v‖ ≤ ‖x‖ + ‖ℓ x‖ * ‖v‖ := (norm_sub_le _ _).trans_eq (by rw [norm_smul])
    _ ≤ ‖x‖ + ‖ℓ‖ * ‖x‖ * ‖v‖ := by gcongr; exact ℓ.le_opNorm x
    _ = (1 + ‖ℓ‖ * ‖v‖) * ‖x‖ := by ring

end Projection

/-! ### The graph coordinates -/

section Coordinates

variable (ℓ) (hv : ℓ v = 1)

/-- **Graph coordinates** `x ↦ (π x, ℓ x)`, `E ≃L[ℝ] ker ℓ × ℝ`, with inverse `(y, t) ↦ y + t • v`;
here `π = kerProjAlong ℓ hv` is the projection onto `ker ℓ` along `v`. -/
noncomputable def kerProdEquivAlong : E ≃L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × ℝ :=
  ContinuousLinearEquiv.ofContinuousLinearMap ((kerProjAlong ℓ hv).prod ℓ)
    ((LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)).subtypeL.coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight v))
    (ContinuousLinearMap.ext fun p ↦ by ext <;> simp [hv]) (ContinuousLinearMap.ext fun x ↦ by simp)

/-- The graph coordinates of `x` are `(π x, ℓ x)`. -/
@[simp]
theorem kerProdEquivAlong_apply (x : E) :
    kerProdEquivAlong ℓ hv x = (kerProjAlong ℓ hv x, ℓ x) := rfl

/-- The point with graph coordinates `(y, t)` is `y + t • v`. -/
@[simp]
theorem kerProdEquivAlong_symm_apply (p : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × ℝ) :
    (kerProdEquivAlong ℓ hv).symm p = (p.1 : E) + p.2 • v := rfl

end Coordinates

/-! ### Haar measure in graph coordinates -/

section Measure

variable [MeasurableSpace E] [BorelSpace E] (hv : ℓ v = 1)
  (μ : Measure E) (ν : Measure (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)))

/-- **Haar measure factorises in graph coordinates**: the coordinates `x ↦ (π x, ℓ x)` push an
additive Haar measure `μ` on `E` forward to `c • ν.prod volume` for some `c > 0`, for any additive
Haar measure `ν` on `ker ℓ`. -/
theorem exists_map_kerProdEquivAlong_eq_smul [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    [ν.IsAddHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ μ.map (kerProdEquivAlong ℓ hv) = c • ν.prod volume := by
  have := (kerProdEquivAlong ℓ hv).isAddHaarMeasure_map μ
  exact ⟨_, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,
    Measure.isAddLeftInvariant_eq_smul _ _⟩

variable {μ ν}

/-- The graph coordinates as a measurable equivalence. -/
private noncomputable def coordMeas : E ≃ᵐ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × ℝ :=
  (kerProdEquivAlong ℓ hv).toHomeomorph.toMeasurableEquiv

/-- The measurable graph coordinates are the map `kerProdEquivAlong`. -/
private theorem coe_coordMeas : ⇑(coordMeas hv) = kerProdEquivAlong ℓ hv := rfl

/-- The underlying function of `(coordMeas hv).symm` equals `(kerProdEquivAlong ℓ hv).symm`. -/
private theorem coe_coordMeas_symm : ⇑(coordMeas hv).symm = (kerProdEquivAlong ℓ hv).symm := rfl

/-- If `μ.map (π, ℓ) = c • ν.prod volume`, the inverse coordinates `(y, t) ↦ y + t • v` push
`c • ν.prod volume` forward to `μ`. -/
theorem measurePreserving_kerProdEquivAlong_symm {c : ℝ≥0}
    (h : μ.map (kerProdEquivAlong ℓ hv) = c • ν.prod volume) :
    MeasurePreserving (kerProdEquivAlong ℓ hv).symm (c • ν.prod volume) μ := by
  rw [← coe_coordMeas_symm]
  exact MeasurePreserving.symm _ ⟨(coordMeas hv).measurable, h⟩

/-- **Tonelli in graph coordinates**: if `μ.map (π, ℓ) = c • ν.prod volume`, then
`∫⁻ f dμ = c ∫⁻_{ker ℓ} ∫⁻_ℝ f (y + t • v) dt dν(y)`. -/
theorem lintegral_eq_lintegral_lintegral_of_map_eq {c : ℝ≥0}
    (h : μ.map (kerProdEquivAlong ℓ hv) = c • ν.prod volume) {f : E → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    ∫⁻ x, f x ∂μ =
      c * ∫⁻ y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ), ∫⁻ t : ℝ, f ((y : E) + t • v) ∂volume ∂ν := by
  have hT := measurePreserving_kerProdEquivAlong_symm hv h
  rcases eq_or_ne (c : ℝ≥0∞) 0 with hc | hc
  · have hc0 := ENNReal.coe_eq_zero.1 hc
    have hμ : μ = 0 := by rw [← hT.map_eq, hc0, zero_smul, Measure.map_zero]
    simp [hμ, hc0]
  have hfT : AEMeasurable (fun p ↦ f ((kerProdEquivAlong ℓ hv).symm p)) (ν.prod volume) := by
    have := (show AEMeasurable f (Measure.map _ (c • ν.prod volume)) by rwa [hT.map_eq]
      ).comp_measurable hT.measurable
    change AEMeasurable _ ((c : ℝ≥0∞) • _) at this
    rwa [aemeasurable_smul_measure_iff hc] at this
  rw [← hT.lintegral_comp_emb (coordMeas hv).symm.measurableEmbedding, lintegral_smul_measure,
    lintegral_prod _ hfT, ENNReal.smul_def, smul_eq_mul]
  rfl

/-- **Fubini in graph coordinates**: if `μ.map (π, ℓ) = c • ν.prod volume` and `f` is integrable,
then `∫ f dμ = c ∫_{ker ℓ} ∫_ℝ f (y + t • v) dt dν(y)`. -/
theorem integral_eq_integral_integral_of_map_eq [SFinite ν] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {c : ℝ≥0} (h : μ.map (kerProdEquivAlong ℓ hv) = c • ν.prod volume)
    {f : E → F} (hf : Integrable f μ) :
    ∫ x, f x ∂μ =
      c • ∫ y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ), ∫ t : ℝ, f ((y : E) + t • v) ∂volume ∂ν := by
  have hT := measurePreserving_kerProdEquivAlong_symm hv h
  rcases eq_or_ne (c : ℝ≥0∞) 0 with hc | hc
  · have hc0 := ENNReal.coe_eq_zero.1 hc
    have hμ : μ = 0 := by rw [← hT.map_eq, hc0, zero_smul, Measure.map_zero]
    simp [hμ, hc0]
  have hfT : Integrable (fun p ↦ f ((kerProdEquivAlong ℓ hv).symm p)) (ν.prod volume) := by
    have := (hT.integrable_comp_emb (coordMeas hv).symm.measurableEmbedding).2 hf
    change Integrable _ ((c : ℝ≥0∞) • _) at this
    rwa [integrable_smul_measure hc ENNReal.coe_ne_top] at this
  rw [← hT.integral_comp (coordMeas hv).symm.measurableEmbedding, integral_smul_nnreal_measure,
    integral_prod _ hfT]
  rfl

variable (μ)

/-- **Fibrewise measure-preserving maps preserve Haar measure**: if `φ : ker ℓ → ℝ → ℝ` is jointly
measurable and each `φ y` preserves Lebesgue measure, then `x ↦ π x + φ (π x) (ℓ x) • v` preserves
any additive Haar measure `μ` on `E`. -/
theorem measurePreserving_fiberwise [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    {φ : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ → ℝ}
    (hφ : Measurable (Function.uncurry φ)) (hφv : ∀ y, (volume : Measure ℝ).map (φ y) = volume) :
    MeasurePreserving (fun x ↦ (kerProjAlong ℓ hv x : E) + φ (kerProjAlong ℓ hv x) (ℓ x) • v)
      μ μ := by
  obtain ⟨c, -, h⟩ := exists_map_kerProdEquivAlong_eq_smul hv μ
    (Measure.addHaar : Measure (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)))
  have hP : MeasurePreserving (fun p : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × ℝ ↦ (p.1, φ p.1 p.2))
      (Measure.addHaar.prod volume) (Measure.addHaar.prod volume) :=
    (MeasurePreserving.id _).skew_product hφ (Filter.Eventually.of_forall hφv)
  exact (measurePreserving_kerProdEquivAlong_symm hv h).comp
    ((hP.smul_measure c).comp ⟨(kerProdEquivAlong ℓ hv).continuous.measurable, h⟩)

/-- **Graphs are null**: the graph `{x | ℓ x = g (π x)}` of a measurable `g : ker ℓ → ℝ` has
measure zero for any additive Haar measure `μ` on `E`. -/
theorem addHaar_graph_eq_zero [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    {g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ} (hg : Measurable g) :
    μ {x | ℓ x = g (kerProjAlong ℓ hv x)} = 0 := by
  obtain ⟨c, -, h⟩ := exists_map_kerProdEquivAlong_eq_smul hv μ
    (Measure.addHaar : Measure (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)))
  set S : Set (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × ℝ) := {p | p.2 = g p.1}
  have hS : MeasurableSet S := measurableSet_eq_fun measurable_snd (hg.comp measurable_fst)
  have hset : {x | ℓ x = g (kerProjAlong ℓ hv x)} = kerProdEquivAlong ℓ hv ⁻¹' S := rfl
  have hP : (Measure.addHaar.prod volume) S = 0 :=
    (Measure.measure_prod_null hS).2 (Filter.Eventually.of_forall fun y ↦ by
      simp [S, show Prod.mk y ⁻¹' S = {g y} from rfl])
  rw [hset, ← Measure.map_apply (kerProdEquivAlong ℓ hv).continuous.measurable hS, h,
    smul_apply, hP, smul_zero]

end Measure

end PDEResLib

/-! ### Tonelli over graph regions -/

namespace PDEResLib

section GraphRegion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ℓ : E →L[ℝ] ℝ} {v : E}

/-- **Tonelli over graph regions**: if the graph coordinates push `μ` forward to `c • ν.prod
volume`, then for measurable `g : ker ℓ → ℝ`, `A ⊆ ker ℓ`, `I ⊆ ℝ` and `G : E → ℝ≥0∞`,
`∫_{π x ∈ A, ℓ x - g (π x) ∈ I} G dμ = c ∫_A ∫_I G (y + (g y + t) • v) dt dν(y)`. For
`I = (0, η)` the region is the part of a graph cylinder above the graph; for `I = (-η, η)` it is
a band around the graph. -/
theorem setLIntegral_graphRegion_eq (hv : ℓ v = 1) {g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ}
    (hg : Measurable g) {μ : Measure E} {ν : Measure (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))}
    {c : ℝ≥0} (hμ : μ.map (kerProdEquivAlong ℓ hv) = c • ν.prod volume)
    {A : Set (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))} (hA : MeasurableSet A) {I : Set ℝ}
    (hI : MeasurableSet I) {G : E → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x in {x | kerProjAlong ℓ hv x ∈ A ∧ ℓ x - g (kerProjAlong ℓ hv x) ∈ I}, G x ∂μ =
      c * ∫⁻ y in A, (∫⁻ t in I, G ((y : E) + (g y + t) • v)) ∂ν := by
  set π := kerProjAlong ℓ hv
  set S := {x | π x ∈ A ∧ ℓ x - g (π x) ∈ I}
  have hπ : Measurable π := π.continuous.measurable
  have hS : MeasurableSet S :=
    (hπ hA).inter (hI.preimage (ℓ.continuous.measurable.sub (hg.comp hπ)))
  rw [← lintegral_indicator hS, lintegral_eq_lintegral_lintegral_of_map_eq hv hμ
    (hG.indicator hS).aemeasurable, ← lintegral_indicator hA]
  congr 1
  refine lintegral_congr fun y ↦ ?_
  have hy : ∀ t : ℝ, π ((y : E) + t • v) = y := fun t ↦ kerProjAlong_coe_add_smul hv y t
  have hly : ∀ t : ℝ, ℓ ((y : E) + t • v) = t := fun t ↦ by simp [hv]
  by_cases hyA : y ∈ A
  · rw [indicator_of_mem hyA]
    have h1 : ∀ t : ℝ, S.indicator G ((y : E) + t • v) =
        I.indicator (fun s ↦ G ((y : E) + (g y + s) • v)) (t - g y) := fun t ↦ by
      have hmem : (y : E) + t • v ∈ S ↔ t - g y ∈ I := by
        change π _ ∈ A ∧ ℓ _ - g (π _) ∈ I ↔ _
        rw [hy, hly]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hyA, h⟩⟩
      by_cases ht : t - g y ∈ I
      · rw [indicator_of_mem (hmem.2 ht), indicator_of_mem ht, add_sub_cancel]
      · rw [indicator_of_notMem (mt hmem.1 ht), indicator_of_notMem ht]
    simp_rw [h1]
    rw [lintegral_sub_right_eq_self (fun s ↦ I.indicator (fun s ↦ G ((y : E) + (g y + s) • v)) s)
      (g y), lintegral_indicator hI]
  · rw [indicator_of_notMem hyA]
    have h0 : ∀ t : ℝ, S.indicator G ((y : E) + t • v) = 0 := fun t ↦
      indicator_of_notMem (fun (h : (y : E) + t • v ∈ S) ↦ hyA (hy t ▸ h.1)) _
    simp [h0]

end GraphRegion

end PDEResLib
