import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.VelocitySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.CollisionGraph
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.JointLp

/-! # Measurable velocity slices in the collision graph

The non-isotropic norm `|||g|||` of [AMUXY12] is realized in this library through the velocity
dissipation space `VelocityDissipationSpace K`: the graph of pairs `(g, Δg)` in
`L²(ℝ³_v) × L²(collision measure)`, where `Δg` is the vector of the two collision increments whose
squared norm is `|||g|||²`. For a phase field `f(x, v)` (more generally a family indexed by a
measurable parameter `x ∈ T`) this file constructs the section `x ↦ (f(x, ·), Δf(x, ·))` as an
almost everywhere strongly measurable map into this graph space. This is what allows the
continuous velocity forms (for instance the trilinear form of Theorem 1.2) to be integrated in `x`.

## Main definitions

* `sliceCollisionVector f`: the collision increments of the slices, as a function of `(x, z)`.
* `velocitySlice K f x`: the graph element of the slice `f(x, ·)`, set to zero off the graph.

## Main results

* `ae_velocitySlice_toL2_ae_eq`, `ae_velocitySlice_collision_ae_eq`: for almost every `x` the
  section represents `f(x, ·)` and its collision increments.
* `aestronglyMeasurable_velocitySlice`: measurability of the section in `x`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib TimeDependent
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "D" => VelocityDissipationSpace

variable {T : Type*} [MeasurableSpace T]
variable {μ : Measure T} {K : CollisionKernel 3}

/-- The collision vector of the velocity slices as a function of the product variables:
`(x, z) ↦ Δ(f(x, ·))(z)` for collision variables `z`. -/
def sliceCollisionVector (f : T × V → ℝ) : T × Z → WithLp 2 (ℝ × ℝ) :=
  fun y => velocityCollisionVector (fun v => f (y.1, v)) y.2

/-- Joint measurability of the two collision increments, including the section parameter. -/
theorem measurable_sliceCollisionVector {f : T × V → ℝ} (hf : Measurable f) :
    Measurable (sliceCollisionVector f) := by
  apply (WithLp.prod_continuous_toLp 2 ℝ ℝ).measurable.comp
  simp only [Function.comp_apply, stdMaxwellian_def]
  fun_prop

/-- The two coordinates of a velocity section before imposing the graph relation. -/
private def ambientVelocitySlice (K : CollisionKernel 3) (f : T × V → ℝ) (x : T) :
    VelocityDissipationProduct K :=
  WithLp.toLp 2 (sectionLp 2 volume f x,
    sectionLp 2 K.collisionMeasure (sliceCollisionVector f) x)

/-- The velocity section in the real collision graph. It is zero off the graph domain. -/
def velocitySlice (K : CollisionKernel 3) (f : T × V → ℝ) (x : T) : D K := by
  classical
  exact if h : ambientVelocitySlice K f x ∈ velocityDissipationGraph K then
    ⟨ambientVelocitySlice K f x, h⟩ else 0

/-- For square-integrable fields with finite collision increments, the two
section coordinates satisfy the graph relation at almost every parameter. -/
private theorem ae_ambientVelocitySlice_memGraph [SFinite μ] {f : T × V → ℝ}
    (h₂ : MemLp f 2 (μ.prod volume))
    (hD : MemLp (sliceCollisionVector f) 2 (μ.prod K.collisionMeasure)) :
    ∀ᵐ x ∂μ, ambientVelocitySlice K f x ∈ velocityDissipationGraph K := by
  letI : SFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    infer_instance
  filter_upwards [sectionLp_ae_eq (by norm_num) h₂, sectionLp_ae_eq (by norm_num) hD] with x hx hxD
  exact hxD.trans (velocityCollisionVector_congr_ae K hx).symm

/-- A velocity graph section represents the original velocity slice almost everywhere. -/
theorem ae_velocitySlice_toL2_ae_eq [SFinite μ] {f : T × V → ℝ}
    (h₂ : MemLp f 2 (μ.prod volume))
    (hD : MemLp (sliceCollisionVector f) 2 (μ.prod K.collisionMeasure)) :
    ∀ᵐ x ∂μ, ((velocitySlice K f x).toL2 : V → ℝ) =ᵐ[volume] fun v => f (x, v) := by
  filter_upwards [ae_ambientVelocitySlice_memGraph h₂ hD,
    sectionLp_ae_eq (by norm_num) h₂] with x hx he
  rw [velocitySlice, dif_pos hx]
  exact he

/-- A velocity graph section represents the original collision increments almost everywhere. -/
theorem ae_velocitySlice_collision_ae_eq [SFinite μ] {f : T × V → ℝ}
    (h₂ : MemLp f 2 (μ.prod volume))
    (hD : MemLp (sliceCollisionVector f) 2 (μ.prod K.collisionMeasure)) :
    ∀ᵐ x ∂μ, ⇑(velocitySlice K f x).val.snd =ᵐ[K.collisionMeasure]
      fun y => sliceCollisionVector f (x, y) := by
  letI : SFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    infer_instance
  filter_upwards [ae_ambientVelocitySlice_memGraph h₂ hD,
    sectionLp_ae_eq (by norm_num) hD] with x hx he
  rw [velocitySlice, dif_pos hx]
  exact he

/-- A field and its collision increments determine a measurable family in
the velocity graph. Its ambient coordinates are the two Toolkit L² sections. -/
theorem aestronglyMeasurable_velocitySlice [SFinite μ] {f : T × V → ℝ}
    (h₂ : MemLp f 2 (μ.prod volume))
    (hD : MemLp (sliceCollisionVector f) 2 (μ.prod K.collisionMeasure)) :
    AEStronglyMeasurable (velocitySlice K f) μ := by
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    infer_instance
  have h₂' := aestronglyMeasurable_sectionLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) h₂.1
  have hD' := aestronglyMeasurable_sectionLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hD.1
  have h : AEStronglyMeasurable (ambientVelocitySlice K f) μ :=
    (WithLp.prod_continuous_toLp 2 _ _).comp_aestronglyMeasurable (h₂'.prodMk hD')
  apply (Topology.IsEmbedding.aestronglyMeasurable_comp_iff Topology.IsEmbedding.subtypeVal).mp
  apply h.congr
  filter_upwards [ae_ambientVelocitySlice_memGraph h₂ hD] with x hx
  simp only [velocitySlice, dif_pos hx]

/-- The collision increment of a phase field is the family used in the slice construction. -/
theorem sliceCollisionVector_eq_phaseCollisionVector (f : Phase → ℝ) :
    sliceCollisionVector f = phaseCollisionVector f := rfl

end KineticTheory.Boltzmann.AMUXY.JFA
