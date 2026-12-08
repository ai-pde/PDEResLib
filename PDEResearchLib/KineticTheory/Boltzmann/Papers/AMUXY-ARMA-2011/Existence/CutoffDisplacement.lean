import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.CollisionEnergy.SchwartzCutoffPairing
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.NonIsotropicSobolev

/-! # A uniform angular majorant for the symmetric physical collision test -/

open MeasureTheory Metric PDEResLib
open scoped ENNReal RealInnerProductSpace SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "q" => stdMaxwellianPowerRealSchwartz 3 (1 / 2) (by norm_num)

private theorem integrable_gaussian_collision_displacement_sq_normalized
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    Integrable (fun x : Z => q x.1.2 * q x.1.1 *
      ‖postVelStar (x.1.1 - x.1.2) 0 x.2‖ ^ 2) K.collisionMeasure := by
  obtain ⟨C, hC⟩ := hK.exists_angular_tail_bound
  let Q (p : V × V) := q p.2 * q p.1
  let U (p : V × V) := ENNReal.ofReal (Q p * ‖p.1 - p.2‖ ^ γ)
  let D (x : Z) := ENNReal.ofReal (K.ang (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖) *
    ‖postVelStar (x.1.1 - x.1.2) 0 x.2‖ ^ 2)
  let M (p : V × V) := ENNReal.ofReal (Q p * ‖p.1 - p.2‖ ^ (γ + 2))
  have hQ : ∀ p, 0 ≤ Q p := fun p => by
    dsimp only [Q]
    simp only [stdMaxwellianPowerRealSchwartz_apply]
    exact mul_nonneg (Real.rpow_nonneg (stdMaxwellian_pos _).le _)
      (Real.rpow_nonneg (stdMaxwellian_pos _).le _)
  have hU : Measurable U := by unfold U Q; fun_prop
  have hD : Measurable D := by
    unfold D
    apply Measurable.ennreal_ofReal
    refine (hK.measurable_angular.comp (by fun_prop)).mul ?_
    fun_prop
  have hM : (∫⁻ p, M p ∂((volume : Measure V).prod volume)) < ⊤ := by
    have h := integrable_schwartz_mul_schwartz_relative_rpow q q
      (by simp [Vel, finrank_euclideanSpace]; linarith [hK.neg_three_lt_gamma] :
        -(Module.finrank ℝ V : ℝ) < γ + 2)
    refine (lintegral_congr fun p => ?_).trans_lt (hasFiniteIntegral_iff_enorm.mp h.2)
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (hQ p) (Real.rpow_nonneg (norm_nonneg _) _))]
  rw [integrable_collisionMeasure_iff K hk hK.measurable_angular]
  refine ⟨?_, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  · have hB := K.measurable_B_comp hk hK.measurable_angular
      (show Measurable (fun x : Z => x.1.1 - x.1.2) by fun_prop)
      (show Measurable (fun x : Z => (x.2 : V)) by fun_prop)
    exact (hB.smul (by fun_prop)).aestronglyMeasurable
  have he (x : Z) : ‖K.B (x.1.1 - x.1.2) x.2 •
      (Q x.1 * ‖postVelStar (x.1.1 - x.1.2) 0 x.2‖ ^ 2)‖ₑ = U x.1 * D x := by
    rw [← ENNReal.ofReal_mul (mul_nonneg (hQ _) (Real.rpow_nonneg (norm_nonneg _) _)),
      ← ofReal_norm, Real.norm_of_nonneg (by
        exact mul_nonneg (K.B_nonneg _ _) (mul_nonneg (hQ _) (sq_nonneg _)))]
    congr 1
    rw [CollisionKernel.B, hkin _ (norm_nonneg _), smul_eq_mul]
    ring
  change (∫⁻ x : Z, ‖K.B (x.1.1 - x.1.2) x.2 •
    (Q x.1 * ‖postVelStar (x.1.1 - x.1.2) 0 x.2‖ ^ 2)‖ₑ
      ∂((volume : Measure V).prod volume).prod (sphereMeasure 3)) < ⊤
  simp_rw [he]
  rw [lintegral_prod (fun x : Z => U x.1 * D x)
    (show AEMeasurable (fun x : Z => U x.1 * D x) _ from
      ((hU.comp measurable_fst).mul hD).aemeasurable)]
  let B := (C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst 3 s)
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hpoint (p : V × V) : (∫⁻ σ, U p * D (p, σ) ∂sphereMeasure 3) ≤ M p * B := by
    have hd : Measurable (fun σ : sphere (0 : V) 1 => D (p, σ)) :=
      hD.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_const_mul _ hd]
    refine (mul_le_mul_right
      (hC.lintegral_sphere_postVelStar_sq_le (by decide) hK.s_lt_one (p.1 - p.2)) _).trans ?_
    dsimp only [U, M, B]
    rw [ENNReal.ofReal_mul (angularMomentConst_nonneg hK.s_lt_one)]
    by_cases hp : ‖p.1 - p.2‖ = 0
    · simp [hp]
    · rw [show ‖p.1 - p.2‖ ^ (γ + 2) = ‖p.1 - p.2‖ ^ γ * ‖p.1 - p.2‖ ^ 2 by
        rw [Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp)), Real.rpow_two]]
      simp only [← mul_assoc,
        ENNReal.ofReal_mul (mul_nonneg (hQ p) (Real.rpow_nonneg (norm_nonneg _) γ))]
      apply le_of_eq
      ac_rfl
  refine (lintegral_mono hpoint).trans_lt ?_
  rw [lintegral_mul_const _ (by unfold M Q; fun_prop)]
  exact ENNReal.mul_lt_top hM hB.lt_top

theorem integrable_gaussian_collision_displacement_sq
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) :
    Integrable (fun x : Z => q x.1.2 * q x.1.1 *
      ‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) K.collisionMeasure := by
  obtain ⟨J, hJ, hj, hkin, he, _⟩ := hK.exists_kinetic_representative_eq_ang
  simp_rw [he, postVel_sub_self_eq_neg, norm_neg]
  exact integrable_gaussian_collision_displacement_sq_normalized hJ hj hkin

end KineticTheory.Boltzmann.AMUXY.ARMA
