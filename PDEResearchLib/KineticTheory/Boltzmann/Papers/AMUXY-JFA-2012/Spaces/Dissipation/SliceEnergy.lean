import PDEResearchLib.KineticTheory.Boltzmann.PhaseSobolev.WeakDerivatives
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Perturbation
import Mathlib.MeasureTheory.Function.L2Space
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp

set_option synthInstance.maxSize 512

/-! # Non-isotropic velocity energy of real phase-space slices -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- The phase variables of the JFA equation. -/
abbrev Phase := PhaseSpace 3 3

/-- Position and the velocity variables of a collision. -/
abbrev PhaseCollision := Vel 3 × ((Vel 3 × Vel 3) × sphere (0 : Vel 3) 1)

/-- The product of spatial volume and the velocity collision measure. -/
def phaseCollisionMeasure (K : CollisionKernel 3) : Measure PhaseCollision :=
  volume.prod K.collisionMeasure

/-- The two real increments whose squared norms give the non-isotropic energy. -/
def phaseCollisionVector (f : Phase → ℝ) (y : PhaseCollision) : WithLp 2 (ℝ × ℝ) :=
  let x := y.1
  let v := y.2.1.1
  let vStar := y.2.1.2
  let vPost := postVel v vStar y.2.2
  let q (v : Vel 3) := Real.sqrt (stdMaxwellian 3 v)
  WithLp.toLp 2 (q vStar * (f (x, vPost) - f (x, v)),
    f (x, vStar) * (q vPost - q v))

/-- The two collision increments are additive in the phase field. -/
theorem phaseCollisionVector_add (f g : Phase → ℝ) (y : PhaseCollision) :
    phaseCollisionVector (f + g) y = phaseCollisionVector f y + phaseCollisionVector g y := by
  apply WithLp.ofLp_injective
  apply Prod.ext <;> simp [phaseCollisionVector] <;> ring

/-- The pair of increments is jointly measurable for a measurable phase field. -/
theorem measurable_phaseCollisionVector {f : Phase → ℝ} (hf : Measurable f) :
    Measurable (phaseCollisionVector f) := by
  apply (WithLp.prod_continuous_toLp 2 ℝ ℝ).measurable.comp
  simp only [stdMaxwellian_def]
  fun_prop

/-- The extended squared energy integrated over the spatial variable. -/
def sliceDissipation (K : CollisionKernel 3) (f : Phase → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : Vel 3, nonIsotropicEnergy K (fun v => f (x, v))

/-- The non-isotropic energy of a slice is a measurable function of position. -/
theorem measurable_sliceEnergy (K : CollisionKernel 3) {f : Phase → ℝ} (hf : Measurable f) :
    Measurable (fun x => nonIsotropicEnergy K (fun v => f (x, v))) := by
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    infer_instance
  unfold nonIsotropicEnergy
  apply Measurable.add
  · apply Measurable.lintegral_prod_right
    simp only [stdMaxwellian_def]
    fun_prop
  · apply Measurable.lintegral_prod_right
    simp only [stdMaxwellian_def]
    fun_prop

/-- At each position the squared velocity norm is the integral of the collision vector. -/
theorem sliceEnergy_eq_lintegral_collisionVector (K : CollisionKernel 3) {f : Phase → ℝ}
    (hf : Measurable f) (x : Vel 3) :
    nonIsotropicEnergy K (fun v => f (x, v)) =
      ∫⁻ y : (Vel 3 × Vel 3) × sphere (0 : Vel 3) 1,
        ‖phaseCollisionVector f (x, y)‖ₑ ^ 2 ∂K.collisionMeasure := by
  unfold nonIsotropicEnergy
  have hM : Measurable (fun y : (Vel 3 × Vel 3) × sphere (0 : Vel 3) 1 =>
      ENNReal.ofReal (stdMaxwellian 3 y.1.2 *
        (f (x, postVel y.1.1 y.1.2 y.2) - f (x, y.1.1)) ^ 2)) := by
    simp only [stdMaxwellian_def]
    fun_prop
  rw [← lintegral_add_left hM]
  apply lintegral_congr
  intro y
  symm
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  simp only [phaseCollisionVector, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs,
    sq_abs, mul_pow, Real.sq_sqrt (stdMaxwellian_pos _).le]
  exact ENNReal.ofReal_add (mul_nonneg (stdMaxwellian_pos _).le (sq_nonneg _)) (by positivity)

/-- The collision-vector norm and the integral of the slice energies agree. -/
theorem sliceDissipation_eq_eLpNorm_sq (K : CollisionKernel 3) {f : Phase → ℝ}
    (hf : Measurable f) :
    sliceDissipation K f = eLpNorm (phaseCollisionVector f) 2 (phaseCollisionMeasure K) ^ 2 := by
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    infer_instance
  have hm := measurable_phaseCollisionVector hf
  rw [eLpNorm_two_sq, phaseCollisionMeasure,
    lintegral_prod _ (hm.enorm.pow_const 2).aemeasurable]
  exact lintegral_congr (sliceEnergy_eq_lintegral_collisionVector K hf)

/-- Finite slice dissipation is exactly square integrability of the two increments. -/
theorem memLp_phaseCollisionVector_iff (K : CollisionKernel 3) {f : Phase → ℝ} (hf : Measurable f) :
    MemLp (phaseCollisionVector f) 2 (phaseCollisionMeasure K) ↔ sliceDissipation K f ≠ ⊤ := by
  rw [sliceDissipation_eq_eLpNorm_sq K hf]
  constructor
  · intro h
    exact ENNReal.pow_ne_top h.eLpNorm_ne_top
  · intro h
    refine ⟨(measurable_phaseCollisionVector hf).aestronglyMeasurable, lt_top_iff_ne_top.mpr ?_⟩
    intro he
    exact h (by rw [he, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)])

end KineticTheory.Boltzmann.AMUXY.JFA
