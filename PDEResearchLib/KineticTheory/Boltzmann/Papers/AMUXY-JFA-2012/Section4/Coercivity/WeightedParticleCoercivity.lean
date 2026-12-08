import PDEResearchLib.Toolkit.MeasureTheory.Lp.WeightedLpIntersection
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.WeightedParticleRemainder
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.CollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».VelocityEstimates
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.WeightedL2
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.BoundedInput
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightTransfer
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.Comparisons
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.CollisionGraph
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.GaussianIntegration
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.ParticleCoercivity

/-! # Weighted diagonal coercivity of the first linearized term

This file proves the first inequality (4.9) of Proposition 4.8 in [AMUXY12],

  `(W^ℓ L₁ g, W^ℓ g) ≥ c |||W^ℓ g|||² - C ‖W^ℓ g‖²_{L²_{γ/2}}`,  `W^ℓ = ⟨v⟩^ℓ`,

with the explicit constant `c = 1/10`, on measurable `g` with `|||W^ℓ g||| < ∞` and
`‖W^ℓ g‖_{L²_{γ/2}} < ∞`. As in the paper, the symmetric collision integrand of
`(L₁ g, W^{2ℓ} g)` equals the particle square of `W^ℓ g` minus a signed error containing the square
of the weight increment `(W'^ℓ - W^ℓ)²` (the identity for `2I` before (4.10)). The particle energy
is coercive by the unweighted Section 2 estimate (4.8), and the error is bounded by
`‖W^ℓ g‖²_{L²_{γ/2}}` in `WeightedParticleRemainder`.

## Main definitions

* `AMUXY.JFA.weightedParticleForm K ℓ g`: `(L₁ g, ⟨v⟩^{2ℓ} g)` as the symmetric weak collision
  integral `-(Γ(μ^{1/2}, g), ⟨v⟩^{2ℓ} g)`.

## Main results

* `IsPowerLawNonCutoff.weightedParticleForm_eq_collisionForm`: agreement with the collision form
  on Schwartz functions.
* `AMUXY.JFA.weightedParticleForm_eq`: the particle energy minus half the weight error.
* `IsPowerLawNonCutoff.exists_weightedParticleForm_coercive`: the coercivity inequality (4.9).

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory Metric PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "P" => (V × V) × (V × V)
local notation "q" => fun v : V => Real.sqrt (stdMaxwellian 3 v)
local notation "W" ℓ => fun v : V => bracket v ^ ℓ

/-- The first linearized pairing in (4.9), using the symmetric weak collision
integral. Finiteness on the weighted form domain follows from the exact
square identity below. With `L₁ g = -Γ(μ^{1/2}, g)` this is `(L₁ g, ⟨v⟩^{2ℓ} g)`. -/
def AMUXY.JFA.weightedParticleForm (K : CollisionKernel 3) (ℓ : ℝ) (g : V → ℝ) : ℝ :=
  -symmetricPerturbationPairing K q g (fun v => bracket v ^ (2 * ℓ) * g v)

/-- The smooth diagonal pairing uses the same collision form as the
trilinear estimates: on Schwartz `g` it is `-(Γ(μ^{1/2}, g), ⟨v⟩^{2ℓ} g)` with the collision form
of `Forms/CollisionForm`. -/
theorem NonCutoff.IsPowerLawNonCutoff.weightedParticleForm_eq_collisionForm
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (g : 𝓢(V, ℝ)) :
    weightedParticleForm K ℓ g =
      -collisionForm K (stdMaxwellianPowerRealSchwartz 3 (1 / 2) (by norm_num)) g
        (weightedSchwartzCLM (2 * ℓ) g) := by
  rw [hK.collisionForm_eq_symmetricPairing]
  unfold weightedParticleForm
  have hM : (stdMaxwellianPowerRealSchwartz 3 (1 / 2) (by norm_num) : V → ℝ) = q :=
    funext fun v => by rw [stdMaxwellianPowerRealSchwartz_apply, Real.sqrt_eq_rpow]
  rw [hM, show (weightedSchwartzCLM (2 * ℓ) g : V → ℝ) = _ from
    funext (weightedSchwartzCLM_apply (2 * ℓ) g)]

/-- The diagonal collision integrand equals the particle square minus the
square of the weight increment times the incoming and outgoing products. Pointwise on a pre/post
pair, the integrand of `(L₁ g, ⟨v⟩^{2ℓ} g)` is
`-(particleTestDifference (⟨v⟩^ℓ g))² + particleWeightError ℓ g`, up to the overall sign. -/
private theorem AMUXY.JFA.particle_weighted_integrand_eq (ℓ : ℝ) (g : V → ℝ) (p : P) :
    perturbationInputDifference q g p *
      (perturbationTest (fun v => bracket v ^ (2 * ℓ) * g v) p.1 -
        perturbationTest (fun v => bracket v ^ (2 * ℓ) * g v) p.2) =
      -(particleTestDifference (fun v => bracket v ^ ℓ * g v) p ^ 2 -
        particleWeightError ℓ g p) := by
  have hw (v : V) : bracket v ^ (2 * ℓ) = (bracket v ^ ℓ) ^ (2 : ℕ) := by
    rw [mul_comm 2, Real.rpow_mul (bracket_pos v).le, Real.rpow_two]
  simp only [perturbationInputDifference, perturbationTest, particleTestDifference,
    particleWeightError, hw]
  ring

/-- The weight in the remainder of (4.9) is the ordinary (γ/2) weight
of the already weighted field: `‖⟨v⟩^ℓ g‖²_{L²_{γ/2}} = ‖g‖²_{L²_{(γ+2ℓ)/2}}`. -/
theorem AMUXY.JFA.weightedVelocityEnergy_weight (γ ℓ : ℝ) (g : V → ℝ) :
    weightedVelocityEnergy γ (fun v => bracket v ^ ℓ * g v) =
      weightedVelocityEnergy (γ + 2 * ℓ) g := by
  refine lintegral_congr fun v => ?_
  have hw : (bracket v ^ ℓ) ^ (2 : ℕ) = bracket v ^ (2 * ℓ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (bracket_pos v).le, mul_comm ℓ]
  simp only [mul_pow, hw, ← mul_assoc, ← Real.rpow_add (bracket_pos v)]

/-- Rewriting the diagonal pairing as its particle energy and the integrable
weight error is valid on the weighted form domain:
`(L₁ g, ⟨v⟩^{2ℓ} g) = 𝒟(⟨v⟩^ℓ g) - ½ ∫ particleWeightError ℓ g dμ_K`, where `𝒟` is the particle
Dirichlet form of Section 2.2. -/
theorem AMUXY.JFA.weightedParticleForm_eq {K : CollisionKernel 3} {ℓ : ℝ} {g : V → ℝ}
    (hg : Measurable g)
    (hE : particleDirichletForm K (fun v => bracket v ^ ℓ * g v) ≠ ⊤)
    (hR : Integrable (fun x : Z => particleWeightError ℓ g (collisionPair x)) K.collisionMeasure) :
    weightedParticleForm K ℓ g =
      (particleDirichletForm K (fun v => bracket v ^ ℓ * g v)).toReal -
        (1 / 2 : ℝ) * ∫ x : Z, particleWeightError ℓ g (collisionPair x) ∂K.collisionMeasure := by
  let G (v : V) := bracket v ^ ℓ * g v
  have hG : Measurable G := (continuous_bracket_rpow _).measurable.mul hg
  have hm := memLp_particleTestDifference K hG hE
  have hi := (memLp_two_iff_integrable_sq hm.1).1 hm
  rw [weightedParticleForm, symmetricPerturbationPairing]
  simp_rw [particle_weighted_integrand_eq]
  rw [integral_neg, integral_sub hi hR]
  rw [particleDirichletForm, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, ← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hm.1.pow 2)]
  ring

/-- The first inequality in Proposition 4.8. In the entire kernel range
the remainder is bounded with the stated lower-order velocity weight:
`(1/10) |||⟨v⟩^ℓ g|||² - C ‖g‖²_{L²_{(γ+2ℓ)/2}} ≤ (L₁ g, ⟨v⟩^{2ℓ} g)` for measurable `g` with
both norms finite. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedParticleForm_coercive
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : V → ℝ}, Measurable g →
      nonIsotropicEnergy K (fun v => bracket v ^ ℓ * g v) ≠ ⊤ →
      weightedVelocityEnergy (γ + 2 * ℓ) g ≠ ⊤ →
      (1 / 10 : ℝ) * (nonIsotropicEnergy K (fun v => bracket v ^ ℓ * g v)).toReal -
        C * (weightedVelocityEnergy (γ + 2 * ℓ) g).toReal ≤ weightedParticleForm K ℓ g := by
  obtain ⟨A, hA, hR⟩ := hK.exists_lintegral_particleWeightError_le ℓ
  obtain ⟨B, _, hB, hP⟩ := hK.exists_particle_energy_comparisons
  refine ⟨B.toReal / 10 + A.toReal / 2, by positivity, fun {g} hg hgD hgW => ?_⟩
  let G (v : V) := bracket v ^ ℓ * g v
  have hG : Measurable G := (continuous_bracket_rpow _).measurable.mul hg
  have hE := ne_top_of_le_ne_top hgD (hP hG).2.1
  have hW : weightedVelocityEnergy γ G = weightedVelocityEnergy (γ + 2 * ℓ) g :=
    weightedVelocityEnergy_weight γ ℓ g
  have hLower := (hP hG).2.2
  rw [hW] at hLower
  have hLower' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (by norm_num) hE, ENNReal.mul_ne_top hB hgW⟩) hLower
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) hE) (ENNReal.mul_ne_top hB hgW),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_mul] at hLower'
  have hErr := hR hg
  have hErrFin := ENNReal.mul_ne_top hA hgW
  have hErrMeas : Measurable (fun x : Z => particleWeightError ℓ g (collisionPair x)) := by
    have hq : Continuous q := continuous_maxwellian.sqrt
    have hw := continuous_bracket_rpow (E := V) ℓ
    unfold particleWeightError
    exact (((hq.measurable.comp (by fun_prop)).mul (hq.measurable.comp (by fun_prop))).mul
      ((hg.comp (by fun_prop)).mul (hg.comp (by fun_prop)))).mul
      (((hw.measurable.comp (by fun_prop)).sub (hw.measurable.comp (by fun_prop))).pow_const _)
  have hErrInt : Integrable (fun x : Z => particleWeightError ℓ g (collisionPair x))
      K.collisionMeasure := ⟨hErrMeas.aestronglyMeasurable,
      hasFiniteIntegral_iff_enorm.2 (hErr.trans_lt (lt_top_iff_ne_top.mpr hErrFin))⟩
  have hErrBound := ENNReal.toReal_mono hErrFin
    ((enorm_integral_le_lintegral_enorm _).trans hErr)
  rw [toReal_enorm, ENNReal.toReal_mul, Real.norm_eq_abs] at hErrBound
  have hErrUpper := (le_abs_self _).trans hErrBound
  rw [weightedParticleForm_eq hg hE hErrInt]
  change (1 / 10 : ℝ) * (nonIsotropicEnergy K G).toReal -
      (B.toReal / 10 + A.toReal / 2) * (weightedVelocityEnergy (γ + 2 * ℓ) g).toReal ≤ _
  linarith only [hErrUpper, hLower']

end KineticTheory.Boltzmann
