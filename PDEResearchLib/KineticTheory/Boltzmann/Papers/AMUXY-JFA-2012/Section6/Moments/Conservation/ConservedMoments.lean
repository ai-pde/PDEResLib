import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Conservation.Conservation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Time.TestIdentity

/-!
# Conservation equations for the spatial hydrodynamic moments

This file shows that the linearized and nonlinear collision terms of the physical weak equation
vanish against every collision invariant times a spatial factor, for fields in the phase collision
graph.

## Main results

* `ae_finite_velocity_section`: almost every velocity section lies in the velocity form domain.
* `IsPowerLawNonCutoff.physicalCollisionMoments_eq_zero`: the collision moments vanish.
-/

open Filter MeasureTheory PDEResLib TimeDependent
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "M" => fun v : V => Real.sqrt (stdMaxwellian 3 v)

/-- The macroscopic projection commutes with scalar multiplication. -/
private theorem macroProj_smul_test (q : V → ℝ) (a : ℝ) :
    macroProj 0 1 (a • q) = a • macroProj 0 1 q := by
  funext v
  simp only [macroProj, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_assoc, integral_const_mul]
  ring

/-- For almost every position, the honest velocity field belongs to the
global velocity form domain and agrees with its graph representative. -/
theorem ae_finite_velocity_section {K : CollisionKernel 3} {f : Phase → ℝ}
    (hf : Measurable f) (hf₂ : MemLp f 2 volume) (hfD : sliceDissipation K f ≠ ⊤) :
    ∀ᵐ x ∂(volume : Measure V), MemLp (fun v => f (x, v)) 2 volume ∧
      nonIsotropicEnergy K (fun v => f (x, v)) ≠ ⊤ ∧
      ((velocitySlice K f x).toL2 : V → ℝ) =ᵐ[volume] fun v => f (x, v) := by
  filter_upwards [ae_memLp_prodMk_left (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hf₂,
    ae_velocitySliceDissipation_sq hf hf₂ hfD,
    ae_velocitySlice_toL2_ae_eq hf₂ (memLp_sliceCollisionVector_of_sliceDissipation hf hfD)]
    with x h₂ hD he
  exact ⟨h₂, hD ▸ ENNReal.pow_ne_top enorm_ne_top, he⟩

/-- The Maxwellian square root `μ^{1/2}` as the constant moment test. -/
private def maxwellianMomentTest : S := macroMomentSchwartz MacroMomentIdx.constant

/-- The constant moment test is `√μ`. -/
private theorem maxwellianMomentTest_apply (v : V) :
    maxwellianMomentTest v = M v := by
  change maxwellianMomentTest v = Real.sqrt (stdMaxwellian 3 v)
  rw [maxwellianMomentTest, macroMomentSchwartz_apply, Real.sqrt_eq_rpow]
  simp [MacroMomentIdx.constant, macroMomentPolynomial]

/-- The linearized collision pairing `(Γ(μ^{1/2}, f) + Γ(f, μ^{1/2}), ψ)` vanishes for a test `ψ` in
the null space. -/
private theorem collisionForm_linearized_eq_zero_on_invariant
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (u : VelocityDissipationSpace K) {f : V → ℝ} (hf : Measurable f)
    (he : (u.toL2 : V → ℝ) =ᵐ[volume] f) (ψ : S) {q : V → ℝ}
    (hψ : (ψ : V → ℝ) = macroProj 0 1 q) :
    collisionForm K M f ψ + collisionForm K f M ψ = 0 := by
  let b := hK.schwartzToVelocityDissipation maxwellianMomentTest
  let φ := hK.schwartzToVelocityDissipation ψ
  have hb : (b.toL2 : V → ℝ) =ᵐ[volume] M :=
    (maxwellianMomentTest.coeFn_toLp 2).trans (ae_of_all _ maxwellianMomentTest_apply)
  have hM : Measurable M := (Real.continuous_sqrt.comp continuous_maxwellian).measurable
  have h₁ := hK.globalCollisionForm_eq_of_ae hγ ![b, u, φ] (f := ![M, f, ψ])
    (fun i => by fin_cases i <;> first | exact hM | exact hf | exact ψ.continuous.measurable)
    (fun i => by fin_cases i <;> first | exact hb | exact he | exact ψ.coeFn_toLp 2)
  have h₂ := hK.globalCollisionForm_eq_of_ae hγ ![u, b, φ] (f := ![f, M, ψ])
    (fun i => by fin_cases i <;> first | exact hM | exact hf | exact ψ.continuous.measurable)
    (fun i => by fin_cases i <;> first | exact hb | exact he | exact ψ.coeFn_toLp 2)
  change hK.globalCollisionForm hγ ![b, u, φ] = collisionForm K M f ψ at h₁
  change hK.globalCollisionForm hγ ![u, b, φ] = collisionForm K f M ψ at h₂
  rw [← h₁, ← h₂]
  exact hK.globalCollisionForm_symmetric_eq_zero_of_macroProj hγ b u ψ hψ

/-- Collision terms in the spatial weak equation vanish against each invariant
multiplied by a spatial factor. This is the conservation input in Lemma 6.3. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.physicalCollisionMoments_eq_zero
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {f : Phase → ℝ}
    (hf : Measurable f) (hf₂ : MemLp f 2 volume) (hfD : sliceDissipation K f ≠ ⊤)
    (a : V → ℝ) (ψ : S) {q : V → ℝ} (hψ : (ψ : V → ℝ) = macroProj 0 1 q) :
    let φ (z : Phase) := a z.1 * ψ z.2
    physicalLinearizedPairing K f φ = 0 ∧ physicalPhaseCollision K f f φ = 0 := by
  intro φ
  let Ψ (x : V) : S := a x • ψ
  have hΨ (x : V) : (Ψ x : V → ℝ) = macroProj 0 1 (a x • q) := by
    rw [macroProj_smul_test]
    funext v
    exact congrArg (a x * ·) (congrFun hψ v)
  have hS := ae_finite_velocity_section hf hf₂ hfD
  constructor
  · have he : (fun x : V => collisionForm K M (fun v => f (x, v)) (Ψ x)) =ᵐ[volume]
        fun x => -collisionForm K (fun v => f (x, v)) M (Ψ x) := by
      filter_upwards [hS] with x hx
      have h := collisionForm_linearized_eq_zero_on_invariant hK hγ (velocitySlice K f x)
        (hf.comp (by fun_prop)) hx.2.2 (Ψ x) (hΨ x)
      exact eq_neg_of_add_eq_zero_left h
    unfold physicalLinearizedPairing physicalPhaseCollision
    change -((∫ x : V, collisionForm K M (fun v => f (x, v)) (Ψ x)) +
      ∫ x : V, collisionForm K (fun v => f (x, v)) M (Ψ x)) = 0
    rw [integral_congr_ae he, integral_neg, neg_add_cancel, neg_zero]
  · unfold physicalPhaseCollision
    trans (∫ _ : V, (0 : ℝ))
    · apply integral_congr_ae
      filter_upwards [hS] with x hx
      exact hK.collisionForm_self_eq_zero_on_graph hγ (hf.comp (by fun_prop))
        hx.1 hx.2.1 (Ψ x) (hΨ x)
    · simp

end KineticTheory.Boltzmann.AMUXY.JFA
