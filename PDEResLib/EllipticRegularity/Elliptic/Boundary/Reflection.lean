import PDEResLib.EllipticRegularity.Elliptic.Boundary.HalfSpace
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.SingleIntegral
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Graph.Flatten

/-!
# Oblique reflection across a hyperplane

The reflection `S x = x + 2 (c − ℓ x) v` across the hyperplane `{ℓ = c}` along a direction `v` with
`ℓ v = 1` has the linear part `T = 1 − 2 ℓ ⊗ v`. A pair of functions on the half-space `{c < ℓ}` is
glued to one function on the whole space: the first one is kept, the second one is composed with
`S`. For a function with zero trace on the hyperplane, the gluing of `u` and `−u` has a weak
differential, and for a weak identity the gluing of the flux `P` and of `−T P` satisfies the
identity across the hyperplane.

## Main definitions

* `hyperplaneReflection ℓ hv c`: the reflection `S`.
* `reflectionLinear ℓ v`: its linear part `T`.
* `reflectGlue ℓ hv c g₁ g₂`: `g₁` on `{c < ℓ}` and `g₂ ∘ S` on the other side.

## Main results

* `hasWeakFDeriv_reflectGlue`: the weak differential of the odd extension.
* `integral_reflectGlue_eq_zero`: the weak identity for the glued flux.
-/

open MeasureTheory TopologicalSpace Set Filter Metric
open scoped Distributions Topology ContDiff ENNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ℓ : E →L[ℝ] ℝ} {v : E}
  {G : Type*} [NormedAddCommGroup G]

/-- The **reflection** `x ↦ x + 2 (c − ℓ x) v` across the hyperplane `{ℓ = c}` along `v`. -/
def hyperplaneReflection (ℓ : E →L[ℝ] ℝ) (hv : ℓ v = 1) (c : ℝ) : E ≃ E :=
  reflectAlong ℓ hv fun _ ↦ c

/-- The linear part `1 − 2 ℓ ⊗ v` of the reflection. -/
def reflectionLinear (ℓ : E →L[ℝ] ℝ) (v : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (2 : ℝ) • ℓ.smulRight v

/-- The value of the linear part of the reflection. -/
theorem reflectionLinear_apply (ℓ : E →L[ℝ] ℝ) (v x : E) :
    reflectionLinear ℓ v x = x - (2 * ℓ x) • v := by
  simp [reflectionLinear, smul_smul]

variable (hv : ℓ v = 1) (c : ℝ)

/-- The value of the reflection. -/
theorem hyperplaneReflection_apply (x : E) :
    hyperplaneReflection ℓ hv c x = x + (2 * (c - ℓ x)) • v := rfl

/-- The reflection is an involution. -/
@[simp]
theorem hyperplaneReflection_self (x : E) :
    hyperplaneReflection ℓ hv c (hyperplaneReflection ℓ hv c x) = x :=
  reflectAlong_reflectAlong ℓ hv _ x

/-- The height of a reflected point. -/
theorem apply_hyperplaneReflection (x : E) : ℓ (hyperplaneReflection ℓ hv c x) = 2 * c - ℓ x :=
  apply_reflectAlong ℓ hv x

/-- The reflection fixes the points of the hyperplane. -/
theorem hyperplaneReflection_of_eq {x : E} (hx : ℓ x = c) : hyperplaneReflection ℓ hv c x = x := by
  rw [hyperplaneReflection_apply, hx, sub_self, mul_zero, zero_smul, add_zero]

include hv in
/-- The linear part of the reflection is an involution. -/
theorem reflectionLinear_self (x : E) :
    reflectionLinear ℓ v (reflectionLinear ℓ v x) = x := by
  simp only [reflectionLinear_apply, map_sub, map_smul, hv, mul_one]
  module

/-- The reflection is differentiable, with the linear part as differential. -/
theorem hasFDerivAt_hyperplaneReflection (x : E) :
    HasFDerivAt (hyperplaneReflection ℓ hv c) (reflectionLinear ℓ v) x := by
  have h1 : (hyperplaneReflection ℓ hv c : E → E) =
      fun x ↦ reflectionLinear ℓ v x + (2 * c) • v := by
    funext x
    rw [hyperplaneReflection_apply, reflectionLinear_apply]
    module
  rw [h1]
  exact (reflectionLinear ℓ v).hasFDerivAt.add_const _

/-- The reflection is smooth. -/
theorem contDiff_hyperplaneReflection {n : WithTop ℕ∞} :
    ContDiff ℝ n (hyperplaneReflection ℓ hv c) := by
  change ContDiff ℝ n fun x ↦ x + (2 * (c - ℓ x)) • v
  fun_prop

/-- The bound for the distance to reflected points. -/
def reflectionBound (ℓ : E →L[ℝ] ℝ) (v : E) : ℝ := 1 + 2 * (‖ℓ‖ * ‖v‖)

/-- The bound for the distance to reflected points is at least one. -/
theorem one_le_reflectionBound (ℓ : E →L[ℝ] ℝ) (v : E) : 1 ≤ reflectionBound ℓ v := by
  have : 0 ≤ ‖ℓ‖ * ‖v‖ := by positivity
  unfold reflectionBound
  linarith

/-- The bound for the norm of the linear part. -/
theorem norm_reflectionLinear_le (ℓ : E →L[ℝ] ℝ) (v : E) :
    ‖reflectionLinear ℓ v‖ ≤ reflectionBound ℓ v := by
  refine (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_of_nonneg zero_le_two]

/-- **Distances to reflected points.** If `z` is in the closed half-space and `x` is on the other
side, then the reflection of `x` is almost as close to `z` as `x`. -/
theorem dist_hyperplaneReflection_le {x z : E} (hz : c ≤ ℓ z) (hx : ℓ x ≤ c) :
    dist (hyperplaneReflection ℓ hv c x) z ≤ reflectionBound ℓ v * dist x z := by
  have h1 : |2 * (c - ℓ x)| ≤ 2 * (‖ℓ‖ * dist x z) := by
    rw [abs_of_nonneg (by linarith), dist_comm, dist_eq_norm]
    have h2 := (le_abs_self _).trans (ℓ.le_opNorm (z - x))
    rw [map_sub] at h2
    linarith
  calc dist (hyperplaneReflection ℓ hv c x) z = ‖(x - z) + (2 * (c - ℓ x)) • v‖ := by
        rw [dist_eq_norm, hyperplaneReflection_apply, add_sub_right_comm]
    _ ≤ dist x z + 2 * (‖ℓ‖ * dist x z) * ‖v‖ := by
        refine (norm_add_le _ _).trans (add_le_add (dist_eq_norm x z).ge ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = _ := by unfold reflectionBound; ring

/-- The **gluing** of a function on the half-space with the reflection of another one. -/
def reflectGlue {G : Type*} (ℓ : E →L[ℝ] ℝ) (hv : ℓ v = 1) (c : ℝ) (g₁ g₂ : E → G) (x : E) : G :=
  open Classical in if c < ℓ x then g₁ x else g₂ (hyperplaneReflection ℓ hv c x)

variable {c}

/-- The glued function in the half-space. -/
theorem reflectGlue_of_lt {G : Type*} {g₁ g₂ : E → G} {x : E} (hx : c < ℓ x) :
    reflectGlue ℓ hv c g₁ g₂ x = g₁ x := ite_eq_left hx

/-- The glued function on the other side. -/
theorem reflectGlue_of_le {G : Type*} {g₁ g₂ : E → G} {x : E} (hx : ℓ x ≤ c) :
    reflectGlue ℓ hv c g₁ g₂ x = g₂ (hyperplaneReflection ℓ hv c x) := ite_eq_right hx.not_gt

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] {B B' : Opens E}

/-- The reflection preserves the volume. -/
theorem measurePreserving_hyperplaneReflection :
    MeasurePreserving (hyperplaneReflection ℓ hv c) (volume : Measure E) volume :=
  measurePreserving_reflectAlong ℓ hv volume measurable_const

include hv in
/-- Hyperplanes are null sets. -/
theorem ae_apply_ne : ∀ᵐ x ∂(volume : Measure E), ℓ x ≠ c := by
  have h1 : volume {x : E | ℓ x = c} = 0 :=
    addHaar_graph_eq_zero hv (μ := volume) (g := fun _ ↦ c) measurable_const
  exact measure_eq_zero_iff_ae_notMem.1 h1

/-- The reflection as a map from the other side of `B'` to the half-space in `B`, for the
measures. -/
private theorem map_restrict_le (hB : ∀ x ∈ B', ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ B) :
    ((volume.restrict ((B' : Set E) \ halfSpace ℓ c)).map (hyperplaneReflection ℓ hv c)) ≤
      volume.restrict (B ⊓ halfSpace ℓ c : Opens E) := by
  have hS := measurePreserving_hyperplaneReflection (c := c) hv
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [Measure.map_apply hS.measurable hs, Measure.restrict_apply (hS.measurable hs),
    Measure.restrict_apply hs, ← hS.measure_preimage
      (hs.inter (B ⊓ halfSpace ℓ c : Opens E).isOpen.measurableSet).nullMeasurableSet]
  refine measure_mono_ae ?_
  filter_upwards [ae_apply_ne (c := c) hv] with x hx hx1
  have h1 : ℓ x < c := lt_of_le_of_ne (not_lt.1 hx1.2.2) hx
  refine ⟨hx1.1, hB x hx1.2.1 h1.le, ?_⟩
  change c < ℓ (hyperplaneReflection ℓ hv c x)
  rw [apply_hyperplaneReflection]
  linarith

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- The glued function is `1_H g₁ + 1_{Hᶜ} (g₂ ∘ S)`, where `H = {c < ℓ}`. -/
private theorem reflectGlue_eq_indicator_add (g₁ g₂ : E → G) : reflectGlue ℓ hv c g₁ g₂ =
    (halfSpace ℓ c : Set E).indicator g₁ +
      (halfSpace ℓ c : Set E)ᶜ.indicator (g₂ ∘ hyperplaneReflection ℓ hv c) := by
  funext x
  by_cases hx : x ∈ (halfSpace ℓ c : Set E)
  · rw [Pi.add_apply, indicator_of_mem hx, indicator_of_notMem (notMem_compl_iff.2 hx), add_zero,
      reflectGlue_of_lt hv hx]
  · rw [Pi.add_apply, indicator_of_notMem hx, indicator_of_mem (mem_compl hx), zero_add,
      reflectGlue_of_le hv (not_lt.1 hx), Function.comp_apply]

/-- Properties which hold almost everywhere in the half-space for both functions hold for the glued
function. -/
theorem ae_reflectGlue (hB : ∀ x ∈ B', ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ B)
    (hBB : B' ≤ B) {G : Type*} {g₁ g₂ : E → G} {p : G → Prop}
    (h₁ : ∀ᵐ x ∂volume.restrict (B ⊓ halfSpace ℓ c : Opens E), p (g₁ x))
    (h₂ : ∀ᵐ x ∂volume.restrict (B ⊓ halfSpace ℓ c : Opens E), p (g₂ x)) :
    ∀ᵐ x ∂volume.restrict (B' : Set E), p (reflectGlue ℓ hv c g₁ g₂ x) := by
  have hm : MeasurableSet (halfSpace ℓ c : Set E) := (halfSpace ℓ c).isOpen.measurableSet
  have hS := measurePreserving_hyperplaneReflection (c := c) hv
  rw [← Measure.restrict_inter_add_sdiff (B' : Set E) hm, ae_add_measure_iff]
  constructor
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_left _ hBB) h₁,
      ae_restrict_mem (B'.isOpen.measurableSet.inter hm)] with x hx hx1
    rwa [reflectGlue_of_lt hv hx1.2]
  · filter_upwards [ae_of_ae_map hS.measurable.aemeasurable (ae_mono (map_restrict_le hv hB) h₂),
      ae_restrict_mem (B'.isOpen.measurableSet.diff hm)] with x hx hx1
    rwa [reflectGlue_of_le hv (not_lt.1 hx1.2)]

/-- The glued function of two measurable functions is measurable. -/
theorem aestronglyMeasurable_reflectGlue
    (hB : ∀ x ∈ B', ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ B) (hBB : B' ≤ B) {G : Type*}
    [TopologicalSpace G] [PseudoMetrizableSpace G] {g₁ g₂ : E → G}
    (h₁ : AEStronglyMeasurable g₁ (volume.restrict (B ⊓ halfSpace ℓ c : Opens E)))
    (h₂ : AEStronglyMeasurable g₂ (volume.restrict (B ⊓ halfSpace ℓ c : Opens E))) :
    AEStronglyMeasurable (reflectGlue ℓ hv c g₁ g₂) (volume.restrict B') := by
  have hm : MeasurableSet (halfSpace ℓ c : Set E) := (halfSpace ℓ c).isOpen.measurableSet
  have hS := measurePreserving_hyperplaneReflection (c := c) hv
  rw [← Measure.restrict_inter_add_sdiff (B' : Set E) hm, aestronglyMeasurable_add_measure_iff]
  constructor
  · refine (h₁.mono_measure (Measure.restrict_mono (inter_subset_inter_left _ hBB) le_rfl)).congr ?_
    filter_upwards [ae_restrict_mem (B'.isOpen.measurableSet.inter hm)] with x hx
    rw [reflectGlue_of_lt hv hx.2]
  · refine ((h₂.mono_measure (map_restrict_le hv hB)).comp_aemeasurable
      hS.measurable.aemeasurable).congr ?_
    filter_upwards [ae_restrict_mem (B'.isOpen.measurableSet.diff hm)] with x hx
    rw [reflectGlue_of_le hv (not_lt.1 hx.2), Function.comp_apply]

/-- **The norm of a glued function** in `L^p` is at most the sum of the two norms. The volume is
multiplied by a constant, to include averages. -/
theorem eLpNorm_reflectGlue_le (hB : ∀ x ∈ B', ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ B)
    (hBB : B' ≤ B) {p : ℝ≥0∞} (hp : 1 ≤ p) (a : ℝ≥0∞) {g₁ g₂ : E → G}
    (h₂ : AEStronglyMeasurable g₂ (volume.restrict (B ⊓ halfSpace ℓ c : Opens E))) :
    eLpNorm (reflectGlue ℓ hv c g₁ g₂) p (a • volume.restrict B') ≤
      eLpNorm g₁ p (a • volume.restrict (B ⊓ halfSpace ℓ c : Opens E)) +
        eLpNorm g₂ p (a • volume.restrict (B ⊓ halfSpace ℓ c : Opens E)) := by
  have hm : MeasurableSet (halfSpace ℓ c : Set E) := (halfSpace ℓ c).isOpen.measurableSet
  have hS := (measurePreserving_hyperplaneReflection (c := c) hv).measurable
  have h1 : (a • volume.restrict ((B' : Set E) \ halfSpace ℓ c)).map (hyperplaneReflection ℓ hv c) ≤
      a • volume.restrict (B ⊓ halfSpace ℓ c : Opens E) := by
    rw [Measure.map_smul _ hS.aemeasurable]
    gcongr
    exact map_restrict_le hv hB
  rw [reflectGlue_eq_indicator_add]
  refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_)
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet, Measure.restrict_smul,
      Measure.restrict_restrict hm, inter_comm]
    refine eLpNorm_mono_measure _ ?_
    gcongr
    exact inter_subset_inter_left _ hBB
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hm.compl.nullMeasurableSet, Measure.restrict_smul,
      Measure.restrict_restrict hm.compl, inter_comm, ← sdiff_eq,
      ← eLpNorm_map_measure ((h₂.smul_measure a).mono_measure h1) hS.aemeasurable]
    exact eLpNorm_mono_measure _ h1

/-- The glued function of two functions in `L^p` is in `L^p`. -/
theorem memLp_reflectGlue (hB : ∀ x ∈ B', ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ B)
    (hBB : B' ≤ B) {p : ℝ≥0∞} {g₁ g₂ : E → G}
    (h₁ : MemLp g₁ p (volume.restrict (B ⊓ halfSpace ℓ c : Opens E)))
    (h₂ : MemLp g₂ p (volume.restrict (B ⊓ halfSpace ℓ c : Opens E))) :
    MemLp (reflectGlue ℓ hv c g₁ g₂) p (volume.restrict B') := by
  have hm : MeasurableSet (halfSpace ℓ c : Set E) := (halfSpace ℓ c).isOpen.measurableSet
  rw [reflectGlue_eq_indicator_add]
  refine MemLp.add ?_ ?_
  · rw [memLp_indicator_iff_restrict hm.nullMeasurableSet, Measure.restrict_restrict hm, inter_comm]
    exact h₁.mono_measure (Measure.restrict_mono (inter_subset_inter_left _ hBB) le_rfl)
  · rw [memLp_indicator_iff_restrict hm.compl.nullMeasurableSet, Measure.restrict_restrict hm.compl,
      inter_comm]
    exact (h₂.mono_measure (map_restrict_le hv hB)).comp_of_map
      (measurePreserving_hyperplaneReflection hv).measurable.aemeasurable

/-- The glued function of two integrable functions is integrable. -/
theorem integrableOn_reflectGlue (hB : ∀ x ∈ B', ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ B)
    (hBB : B' ≤ B) {g₁ g₂ : E → G} (h₁ : IntegrableOn g₁ (B ⊓ halfSpace ℓ c : Opens E))
    (h₂ : IntegrableOn g₂ (B ⊓ halfSpace ℓ c : Opens E)) :
    IntegrableOn (reflectGlue ℓ hv c g₁ g₂) B' :=
  memLp_one_iff_integrable.1 (memLp_reflectGlue hv hB hBB (memLp_one_iff_integrable.2 h₁)
    (memLp_one_iff_integrable.2 h₂))

/-- **The integral of a glued function** is the sum of the two integrals over the half-space, if the
functions vanish outside the relevant sets. -/
theorem integral_reflectGlue [NormedSpace ℝ G]
    (hB : ∀ x ∈ B', ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ B)
    (hBB : B' ≤ B) {g₁ g₂ : E → G} (h₁ : IntegrableOn g₁ (B ⊓ halfSpace ℓ c : Opens E))
    (h₂ : IntegrableOn g₂ (B ⊓ halfSpace ℓ c : Opens E)) (h₁0 : ∀ x ∉ B', g₁ x = 0)
    (h₂0 : ∀ x, hyperplaneReflection ℓ hv c x ∉ B' → g₂ x = 0) :
    ∫ x in B', reflectGlue ℓ hv c g₁ g₂ x =
      (∫ x in (B ⊓ halfSpace ℓ c : Opens E), g₁ x) +
        ∫ x in (B ⊓ halfSpace ℓ c : Opens E), g₂ x := by
  have hm : MeasurableSet (halfSpace ℓ c : Set E) := (halfSpace ℓ c).isOpen.measurableSet
  have hS := measurePreserving_hyperplaneReflection (c := c) hv
  set e : E ≃ᵐ E := ⟨hyperplaneReflection ℓ hv c, hS.measurable, hS.measurable⟩
  have h3 : (halfSpace ℓ c : Set E)ᶜ =ᵐ[volume] hyperplaneReflection ℓ hv c ⁻¹' halfSpace ℓ c := by
    filter_upwards [ae_apply_ne (c := c) hv] with x hx
    change ¬c < ℓ x ↔ c < ℓ (hyperplaneReflection ℓ hv c x)
    rw [apply_hyperplaneReflection, not_lt, hx.le_iff_lt]
    constructor <;> intro h <;> linarith
  rw [← integral_inter_add_sdiff hm (integrableOn_reflectGlue hv hB hBB h₁ h₂)]
  congr 1
  · rw [setIntegral_congr_fun (B'.isOpen.measurableSet.inter hm) (g := g₁)
      fun x hx ↦ reflectGlue_of_lt hv hx.2]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (B ⊓ halfSpace ℓ c : Opens E).isOpen.measurableSet
      (inter_subset_inter_left _ hBB) fun x hx ↦ h₁0 x fun h ↦ hx.2 ⟨h, hx.1.2⟩).symm
  · calc ∫ x in (B' : Set E) \ halfSpace ℓ c, reflectGlue ℓ hv c g₁ g₂ x
        = ∫ x in (B' : Set E) \ halfSpace ℓ c, g₂ (hyperplaneReflection ℓ hv c x) :=
          setIntegral_congr_fun (B'.isOpen.measurableSet.diff hm)
            fun x hx ↦ reflectGlue_of_le hv (not_lt.1 hx.2)
      _ = ∫ x in (halfSpace ℓ c : Set E)ᶜ, g₂ (hyperplaneReflection ℓ hv c x) := by
          refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm.compl
            (sdiff_subset_compl _ _) fun x hx ↦ h₂0 _ fun h ↦ ?_).symm
          exact hx.2 ⟨by rwa [hyperplaneReflection_self] at h, hx.1⟩
      _ = ∫ x in (halfSpace ℓ c : Set E), g₂ x := by
          rw [setIntegral_congr_set h3]
          exact hS.setIntegral_preimage_emb e.measurableEmbedding g₂ _
      _ = _ := by
          refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm inter_subset_right
            fun x hx ↦ h₂0 x fun h ↦ ?_
          have h4 : c < ℓ x := hx.1
          exact hx.2 ⟨by simpa using hB _ h (by rw [apply_hyperplaneReflection]; linarith), h4⟩

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- The reflection of a test function has compact support. -/
private theorem hasCompactSupport_comp {φ : E → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport fun x ↦ φ (hyperplaneReflection ℓ hv c x) := by
  have hc := (contDiff_hyperplaneReflection (n := 0) hv c).continuous
  exact hφ.comp_homeomorph ⟨hyperplaneReflection ℓ hv c, hc, hc⟩

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- The differential of the reflection of a function. -/
private theorem fderiv_comp_reflection {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : E) :
    fderiv ℝ (fun x ↦ φ (hyperplaneReflection ℓ hv c x)) x =
      (fderiv ℝ φ (hyperplaneReflection ℓ hv c x)).comp (reflectionLinear ℓ v) :=
  ((hφ.differentiable (by simp) _).hasFDerivAt.comp x
    (hasFDerivAt_hyperplaneReflection hv c x)).fderiv

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- If `supp φ ⊆ B'`, then the support of `φ ∘ S` meets the closed half-space `{c ≤ ℓ}` inside
`B`. -/
private theorem mem_of_mem_tsupport_comp
    (hB : ∀ x ∈ B', ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ B) (φ : 𝓓(B', ℝ)) {x : E}
    (hx : x ∈ tsupport fun x ↦ φ (hyperplaneReflection ℓ hv c x)) (hxc : c ≤ ℓ x) : x ∈ B := by
  have h := hB _ (φ.tsupport_subset (tsupport_comp_subset_preimage φ
    (contDiff_hyperplaneReflection (n := 0) hv c).continuous hx))
    (by rw [apply_hyperplaneReflection]; linarith)
  rwa [hyperplaneReflection_self] at h

/-- **The pairing with a glued function.** For a test function `φ` on `B'` and `φ' = φ ∘ S`, the
integral of `Dφ(P) + q φ` over `B'`, where `P` and `q` are glued from `P₁`, `P₂` and `q₁`, `q₂`, is
the sum of the integrals of `Dφ(P₁) + q₁ φ` and of `Dφ'(T P₂) + q₂ φ'` over `B ∩ H`. -/
private theorem integral_pairing_reflectGlue
    (hB : ∀ x ∈ B', ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ B) (hBB : B' ≤ B) {P₁ P₂ : E → E}
    {q₁ q₂ : E → ℝ} (hP₁ : IntegrableOn P₁ (B ⊓ halfSpace ℓ c : Opens E))
    (hP₂ : IntegrableOn P₂ (B ⊓ halfSpace ℓ c : Opens E))
    (hq₁ : IntegrableOn q₁ (B ⊓ halfSpace ℓ c : Opens E))
    (hq₂ : IntegrableOn q₂ (B ⊓ halfSpace ℓ c : Opens E)) (φ : 𝓓(B', ℝ)) :
    ∫ x in B', (fderiv ℝ φ x (reflectGlue ℓ hv c P₁ P₂ x) + reflectGlue ℓ hv c q₁ q₂ x * φ x) =
      (∫ x in (B ⊓ halfSpace ℓ c : Opens E), (fderiv ℝ φ x (P₁ x) + q₁ x * φ x)) +
        ∫ x in (B ⊓ halfSpace ℓ c : Opens E),
          (fderiv ℝ (fun x ↦ φ (hyperplaneReflection ℓ hv c x)) x (reflectionLinear ℓ v (P₂ x)) +
            q₂ x * φ (hyperplaneReflection ℓ hv c x)) := by
  have h0 : ∀ x ∉ B', fderiv ℝ φ x = 0 ∧ φ x = 0 := fun x hx ↦
    have h2 : x ∉ tsupport φ := fun h ↦ hx (φ.tsupport_subset h)
    ⟨fderiv_of_notMem_tsupport (𝕜 := ℝ) h2, image_eq_zero_of_notMem_tsupport h2⟩
  have hφ2 : ContDiff ℝ ∞ fun x ↦ φ (hyperplaneReflection ℓ hv c x) :=
    φ.contDiff.comp (contDiff_hyperplaneReflection hv c)
  rw [← integral_reflectGlue hv hB hBB (integrableOn_pairing hP₁ hq₁ φ.contDiff φ.hasCompactSupport)
    (integrableOn_pairing ((reflectionLinear ℓ v).integrable_comp hP₂) hq₂ hφ2
      (hasCompactSupport_comp hv φ.hasCompactSupport))
    (fun x hx ↦ by simp [h0 x hx])
    fun x hx ↦ by simp [fderiv_comp_reflection hv φ.contDiff, h0 _ hx]]
  congr 1 with x
  rcases lt_or_ge c (ℓ x) with hx | hx
  · simp only [reflectGlue_of_lt hv hx]
  · simp only [reflectGlue_of_le hv hx, fderiv_comp_reflection hv φ.contDiff,
      hyperplaneReflection_self, ContinuousLinearMap.comp_apply, reflectionLinear_self hv]

/-- **The weak identity across the hyperplane.** If `∫ (Dφ(P) + q φ) = 0` for all test functions on
`B ∩ H`, then the gluing of `P` and `−T P` and of `q` and `−q` satisfies this identity for all test
functions on `B'`. -/
theorem integral_reflectGlue_eq_zero
    (hB : ∀ x ∈ B', ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ B) (hBB : B' ≤ B) {P : E → E}
    {q : E → ℝ} (hP : IntegrableOn P (B ⊓ halfSpace ℓ c : Opens E))
    (hq : IntegrableOn q (B ⊓ halfSpace ℓ c : Opens E))
    (h : ∀ φ : 𝓓((B ⊓ halfSpace ℓ c : Opens E), ℝ),
      ∫ x in (B ⊓ halfSpace ℓ c : Opens E), (fderiv ℝ φ x (P x) + q x * φ x) = 0)
    (φ : 𝓓(B', ℝ)) :
    ∫ x in B', (fderiv ℝ φ x (reflectGlue ℓ hv c P (fun x ↦ -reflectionLinear ℓ v (P x)) x) +
      reflectGlue ℓ hv c q (fun x ↦ -q x) x * φ x) = 0 := by
  have hφ : ContDiff ℝ ∞ φ := φ.contDiff
  have hφ2 : ContDiff ℝ ∞ fun x ↦ φ (hyperplaneReflection ℓ hv c x) :=
    hφ.comp (contDiff_hyperplaneReflection hv c)
  have hφ2c := hasCompactSupport_comp hv (c := c) φ.hasCompactSupport
  have hP2 : IntegrableOn (fun x ↦ -reflectionLinear ℓ v (P x)) (B ⊓ halfSpace ℓ c : Opens E) :=
    ((reflectionLinear ℓ v).integrable_comp hP).neg
  have hq2 : IntegrableOn (fun x ↦ -q x) (B ⊓ halfSpace ℓ c : Opens E) := hq.neg
  rw [integral_pairing_reflectGlue hv hB hBB hP hP2 hq hq2, ← integral_halfSpace_eq_zero hv hP hq h
    (hφ.sub hφ2) (φ.hasCompactSupport.sub hφ2c) (fun x hx ↦ ?_) (fun x hx hxc ↦ ?_),
    ← sub_neg_eq_add, ← integral_neg, ← integral_sub (integrableOn_pairing hP hq hφ
      φ.hasCompactSupport) ?_]
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have h2 := fderiv_fun_sub (hφ.differentiable (by simp) x) (hφ2.differentiable (by simp) x)
    simp only [h2, map_neg, reflectionLinear_self hv, sub_apply]
    ring
  · refine (integrableOn_pairing hP hq hφ2 hφ2c).congr (.of_forall fun x ↦ ?_)
    simp only [map_neg, reflectionLinear_self hv]
    ring
  · rw [hyperplaneReflection_of_eq hv c hx, sub_self]
  · exact (tsupport_sub _ _ hx).elim (fun h2 ↦ hBB (φ.tsupport_subset h2))
      fun h2 ↦ mem_of_mem_tsupport_comp hv hB φ h2 hxc

/-- **The odd extension.** If the extension by zero of `u` has a weak differential on `B`, then the
gluing of `u` and `−u` has a weak differential on `B'`. -/
theorem hasWeakFDeriv_reflectGlue
    (hB : ∀ x ∈ B', ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ B) (hBB : B' ≤ B) {u : E → ℝ}
    {Du : E → E →L[ℝ] ℝ} (hui : IntegrableOn u (B ⊓ halfSpace ℓ c : Opens E))
    (hDui : IntegrableOn Du (B ⊓ halfSpace ℓ c : Opens E))
    (hu : HasWeakFDeriv volume B ((halfSpace ℓ c : Set E).indicator u)
      ((halfSpace ℓ c : Set E).indicator Du)) :
    HasWeakFDeriv volume B' (reflectGlue ℓ hv c u fun x ↦ -u x)
      (reflectGlue ℓ hv c Du fun x ↦ -(Du x).comp (reflectionLinear ℓ v)) := by
  set T := reflectionLinear ℓ v
  have hDT : IntegrableOn (fun x ↦ -(Du x).comp T) (B ⊓ halfSpace ℓ c : Opens E) :=
    (((ContinuousLinearMap.compL ℝ E E ℝ).flip T).integrable_comp hDui).neg
  have m1 : IntegrableOn (reflectGlue ℓ hv c u fun x ↦ -u x) B' :=
    integrableOn_reflectGlue hv hB hBB hui hui.neg
  have m2 := integrableOn_reflectGlue hv hB hBB hDui hDT
  refine ⟨m2.locallyIntegrableOn, fun e ↦ ⟨m1.locallyIntegrableOn,
    IntegrableOn.locallyIntegrableOn (m2.apply_continuousLinearMap e), fun φ ↦ ?_⟩⟩
  have hφ2 : ContDiff ℝ ∞ fun x ↦ φ (hyperplaneReflection ℓ hv c x) :=
    φ.contDiff.comp (contDiff_hyperplaneReflection hv c)
  -- the integration by parts as a single integral
  have hpair : ∀ {S : Opens E} {w : E → ℝ} {Dw : E → E →L[ℝ] ℝ}, IntegrableOn w S →
      IntegrableOn Dw S → ∀ {ψ : E → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ a : E,
      ∫ x in S, (fderiv ℝ ψ x (w x • a) + Dw x a * ψ x) =
        (∫ x in S, fderiv ℝ ψ x a * w x) + ∫ x in S, ψ x * Dw x a :=
    fun {S w Dw} hw hDw {ψ} hψ hψc a ↦ by
      have j1 := integrableOn_pairing (hw.smul_const a) (integrable_zero E ℝ _) hψ hψc
      have j2 := integrableOn_pairing (integrable_zero E E _) (hDw.apply_continuousLinearMap a)
        hψ hψc
      simp only [Pi.zero_apply, zero_mul, add_zero, map_zero, zero_add] at j1 j2
      rw [integral_add j1 j2]
      simp only [map_smul, smul_eq_mul, mul_comm]
  have h0 : ∀ {ψ : E → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∀ x ∈ tsupport ψ, c ≤ ℓ x → x ∈ B) → ∀ a : E,
      ∫ x in (B ⊓ halfSpace ℓ c : Opens E), (fderiv ℝ ψ x (u x • a) + Du x a * ψ x) = 0 :=
    fun hψ hψc hψB a ↦ by
      rw [hpair hui hDui hψ hψc, integral_halfSpace_by_parts hu hψ hψc hψB, neg_add_cancel]
  rw [← add_eq_zero_iff_eq_neg]
  calc _ = ∫ x in B', (fderiv ℝ φ x (reflectGlue ℓ hv c u (fun x ↦ -u x) x • e) +
          reflectGlue ℓ hv c Du (fun x ↦ -(Du x).comp T) x e * φ x) :=
        (hpair m1 m2 φ.contDiff φ.hasCompactSupport e).symm
    _ = ∫ x in B', (fderiv ℝ φ x (reflectGlue ℓ hv c (fun x ↦ u x • e) (fun x ↦ -u x • e) x) +
          reflectGlue ℓ hv c (fun x ↦ Du x e) (fun x ↦ (-(Du x).comp T) e) x * φ x) := by
        congr 1 with x
        rcases lt_or_ge c (ℓ x) with hx | hx
        · simp only [reflectGlue_of_lt hv hx]
        · simp only [reflectGlue_of_le hv hx]
    _ = 0 := by
        have hu2 : IntegrableOn (fun x ↦ -u x) (B ⊓ halfSpace ℓ c : Opens E) := hui.neg
        rw [integral_pairing_reflectGlue hv hB hBB (hui.smul_const e) (hu2.smul_const e)
          (hDui.apply_continuousLinearMap e) (hDT.apply_continuousLinearMap e),
          h0 φ.contDiff φ.hasCompactSupport fun x hx _ ↦ hBB (φ.tsupport_subset hx), zero_add,
          ← neg_eq_zero, ← integral_neg, ← h0 hφ2 (hasCompactSupport_comp hv φ.hasCompactSupport)
            (fun x ↦ mem_of_mem_tsupport_comp hv hB φ) (T e)]
        congr 1 with x
        simp only [map_smul, neg_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
        ring

end EllipticRegularity
