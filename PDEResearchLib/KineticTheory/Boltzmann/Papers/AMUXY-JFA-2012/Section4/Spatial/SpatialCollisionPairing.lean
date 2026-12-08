import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.SoftTrilinear
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.VelocitySlices

/-! # Spatial integral of the global velocity collision form

Proposition 4.3 of [AMUXY12] estimates `(∂^α_x Γ(f, g), h)_{L²(ℝ⁶)}`, the spatial integral of the
velocity pairing `(Γ(f(x, ·), g(x, ·)), h(x, ·))`. This file defines this spatial integral for
phase fields of finite energy, using the continuous trilinear form of Theorem 1.2
(`IsPowerLawNonCutoff.globalCollisionForm`, available for `γ > max(-3, -3/2 - 2s)`). Each field
`f` with `f ∈ L²` and `∫ |||f(x, ·)|||² dx < ∞` has, for almost every `x`, a velocity section
`velocitySlice K f x` in the velocity graph space, on which the form acts.

## Main definitions

* `velocitySliceL2 K f x`, `velocitySliceDissipation K f x`: the norms `‖f(x, ·)‖_{L²_v}` and
  `|||f(x, ·)|||` of the velocity section.
* `spatialCollisionIntegrand hK hγ f g h x`: the Theorem 1.2 form at the three sections at `x`.
* `spatialCollisionPairing hK hγ f g h`: its integral over `x ∈ ℝ³`.

## Main results

* `ae_velocitySliceL2_sq`, `ae_velocitySliceDissipation_sq`: the section norms agree almost
  everywhere with the raw velocity integrals.
* `aestronglyMeasurable_spatialCollisionIntegrand`: measurability in `x`.
* `ae_spatialCollisionIntegrand_eq_smooth`: for fields with Schwartz velocity slices the integrand
  is the smooth collision pairing `(Γ(f(x, ·), g(x, ·)), h(x, ·))`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib TimeDependent
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3

/-- Ordinary velocity (L^2) norm of the real velocity section: `‖f(x, ·)‖_{L²_v}`. -/
def velocitySliceL2 (K : CollisionKernel 3) (f : Phase → ℝ) (x : V) : ℝ≥0∞ :=
  ‖(velocitySlice K f x).toL2‖ₑ

/-- Collision norm of the real velocity section: the norm of its collision-increment coordinate,
which is the non-isotropic norm `|||f(x, ·)|||` for almost every `x`. -/
def velocitySliceDissipation (K : CollisionKernel 3) (f : Phase → ℝ) (x : V) : ℝ≥0∞ :=
  ‖(velocitySlice K f x).val.snd‖ₑ

/-- A measurable phase field of finite energy has square-integrable graph coordinates: its
collision-increment vector is in `L²` of the phase collision measure. -/
theorem memLp_sliceCollisionVector_of_sliceDissipation {K : CollisionKernel 3}
    {f : Phase → ℝ} (hf : Measurable f) (hD : sliceDissipation K f ≠ ⊤) :
    MemLp (sliceCollisionVector f) 2 (phaseCollisionMeasure K) := by
  rw [sliceCollisionVector_eq_phaseCollisionVector]
  exact (memLp_phaseCollisionVector_iff K hf).2 hD

/-- Ordinary velocity norm of the graph section agrees with the raw slice integral. -/
theorem ae_velocitySliceL2_sq {K : CollisionKernel 3} {f : Phase → ℝ} (hf : Measurable f)
    (h₂ : MemLp f 2 volume) (hD : sliceDissipation K f ≠ ⊤) :
    ∀ᵐ x ∂(volume : Measure V), velocitySliceL2 K f x ^ 2 = ∫⁻ v : V, ‖f (x, v)‖ₑ ^ 2 := by
  filter_upwards [ae_velocitySlice_toL2_ae_eq h₂
    (memLp_sliceCollisionVector_of_sliceDissipation hf hD)] with x hx
  rw [velocitySliceL2, Lp.enorm_def, eLpNorm_congr_ae hx, eLpNorm_two_sq]

/-- Dissipation norm of the graph section agrees with the paper's velocity energy. -/
theorem ae_velocitySliceDissipation_sq {K : CollisionKernel 3} {f : Phase → ℝ} (hf : Measurable f)
    (h₂ : MemLp f 2 volume) (hD : sliceDissipation K f ≠ ⊤) :
    ∀ᵐ x ∂(volume : Measure V), velocitySliceDissipation K f x ^ 2 =
      nonIsotropicEnergy K (fun v => f (x, v)) := by
  filter_upwards [ae_velocitySlice_collision_ae_eq h₂
    (memLp_sliceCollisionVector_of_sliceDissipation hf hD)] with x hx
  rw [velocitySliceDissipation, Lp.enorm_def, eLpNorm_congr_ae hx, eLpNorm_two_sq,
    sliceEnergy_eq_lintegral_collisionVector K hf]
  rfl

/-- The graph section in the spatial variable represents the velocity field and increments. -/
theorem aestronglyMeasurable_phaseVelocitySlice {K : CollisionKernel 3} {f : Phase → ℝ}
    (hf : Measurable f) (h₂ : MemLp f 2 volume) (hD : sliceDissipation K f ≠ ⊤) :
    AEStronglyMeasurable (velocitySlice K f) (volume : Measure V) :=
  aestronglyMeasurable_velocitySlice h₂ (memLp_sliceCollisionVector_of_sliceDissipation hf hD)

/-- Three slices of phase fields as inputs to the continuous global collision form: at each `x`,
the Theorem 1.2 form evaluated at the velocity sections of `f`, `g`, `h`. -/
def spatialCollisionIntegrand {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (f g h : Phase → ℝ) (x : V) : ℝ :=
  hK.globalCollisionForm hγ ![velocitySlice K f x, velocitySlice K g x, velocitySlice K h x]

/-- The paper's trilinear pairing on phase fields in the global parameter range:
`∫_x (Γ(f(x, ·), g(x, ·)), h(x, ·)) dx`, i.e. `(Γ(f, g), h)_{L²(ℝ⁶)}`. -/
def spatialCollisionPairing {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (f g h : Phase → ℝ) : ℝ :=
  ∫ x : V, spatialCollisionIntegrand hK hγ f g h x

/-- Three strongly measurable components give a strongly measurable product. -/
private theorem aestronglyMeasurable_vec3 {E : Type*} [TopologicalSpace E]
    {f g h : V → E} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) (hh : AEStronglyMeasurable h volume) :
    AEStronglyMeasurable (fun x => ![f x, g x, h x]) (volume : Measure V) := by
  let A (q : E × E × E) := ![q.1, q.2.1, q.2.2]
  have hA : Continuous A := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd.fst
    · exact continuous_snd.snd
  exact hA.comp_aestronglyMeasurable (hf.prodMk (hg.prodMk hh))

/-- Measurability of the collision form follows from its continuity on the velocity graph. -/
theorem aestronglyMeasurable_spatialCollisionIntegrand {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {f g h : Phase → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) (hh₂ : MemLp h 2 volume)
    (hfD : sliceDissipation K f ≠ ⊤) (hgD : sliceDissipation K g ≠ ⊤)
    (hhD : sliceDissipation K h ≠ ⊤) :
    AEStronglyMeasurable (spatialCollisionIntegrand hK hγ f g h) (volume : Measure V) := by
  have hf' := aestronglyMeasurable_phaseVelocitySlice (K := K) hf hf₂ hfD
  have hg' := aestronglyMeasurable_phaseVelocitySlice (K := K) hg hg₂ hgD
  have hh' := aestronglyMeasurable_phaseVelocitySlice (K := K) hh hh₂ hhD
  have hu := aestronglyMeasurable_vec3 hf' hg' hh'
  let Γ := hK.globalCollisionForm hγ
  have hΓ : Continuous (Γ : (Fin 3 → VelocityDissipationSpace K) → ℝ) := map_continuous Γ
  exact hΓ.comp_aestronglyMeasurable hu

/-- The collision integrand agrees almost everywhere with the same smooth
velocity pairing when the phase fields have Schwartz velocity slices. -/
theorem ae_spatialCollisionIntegrand_eq_smooth {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {f g h : Phase → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) (hh₂ : MemLp h 2 volume)
    (hfD : sliceDissipation K f ≠ ⊤) (hgD : sliceDissipation K g ≠ ⊤)
    (hhD : sliceDissipation K h ≠ ⊤)
    (F G H : V → SchwartzMap V ℝ)
    (hF : ∀ x v, F x v = f (x, v)) (hG : ∀ x v, G x v = g (x, v))
    (hH : ∀ x v, H x v = h (x, v)) :
    ∀ᵐ x ∂(volume : Measure V), spatialCollisionIntegrand hK hγ f g h x =
      smoothCollisionPairing K (F x) (G x) (H x) := by
  have hf' := ae_velocitySlice_toL2_ae_eq hf₂
    (memLp_sliceCollisionVector_of_sliceDissipation hf hfD)
  have hg' := ae_velocitySlice_toL2_ae_eq hg₂
    (memLp_sliceCollisionVector_of_sliceDissipation hg hgD)
  have hh' := ae_velocitySlice_toL2_ae_eq hh₂
    (memLp_sliceCollisionVector_of_sliceDissipation hh hhD)
  filter_upwards [hf', hg', hh'] with x hx hy hz
  let U := ![velocitySlice K f x, velocitySlice K g x, velocitySlice K h x]
  let P := ![F x, G x, H x]
  have he (i : Fin 3) : ((U i).toL2 : V → ℝ) =ᵐ[volume] P i := by
    fin_cases i
    · exact hx.trans (Eventually.of_forall fun v => (hF x v).symm)
    · exact hy.trans (Eventually.of_forall fun v => (hG x v).symm)
    · exact hz.trans (Eventually.of_forall fun v => (hH x v).symm)
  exact hK.globalCollisionForm_eq_smoothPairing hγ U P he

end KineticTheory.Boltzmann.AMUXY.JFA
