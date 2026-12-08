import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.GaussianIntegration
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.Comparisons

import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.CutoffIntegrability

/-! # Lifting Gaussian slice estimates to the collision measure -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The unit sphere centered at the origin of `V`. -/
local notation "S" => sphere (0 : V) 1
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × S

/-- At positive cutoff both the pre- and post-collisional Gaussian times
the squared partner field are integrable on the (L^2_{gamma/2}) domain. -/
theorem NonCutoff.IsPowerLawNonCutoff.integrable_cutoff_gaussian_partner_sq
    {K : CollisionKernel 3} {s γ ε : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hk : Measurable K.kin)
    (hε : 0 < ε) {g : V → ℝ} (hg : Measurable g) (hW : weightedVelocityEnergy γ g ≠ ⊤)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x : Z =>
      stdMaxwellian 3 (AffineMap.lineMap x.1.1 (postVel x.1.1 x.1.2 x.2) t) * g x.1.2 ^ 2)
      (K.angularTruncation ε).collisionMeasure := by
  let J := K.angularTruncation ε
  have hj : Measurable J.ang := K.measurable_angularTruncation_ang hK.measurable_angular ε
  have hmass : (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ ^ (3 - 2 : ℕ) * K.ang (Real.cos θ))) ≠ ⊤ := by
    simpa only [show (3 - 2 : ℕ) = 1 by decide, pow_one] using hK.angular_mass_finite ε hε
  obtain ⟨A, hA⟩ := exists_hasAngularTailBound_zero_angularTruncation K
    hK.measurable_angular hmass
  have hzero : J.ang 1 = 0 := by
    simp [J, CollisionKernel.angularTruncation, angularTruncation, hε.not_gt]
  have hkin (r : ℝ) (hr : 0 < r) : J.kin r = r ^ γ * bracket r ^ (0 : ℝ) := by
    change K.kin r = _
    simpa only [Real.rpow_zero, mul_one] using hK.kinetic_power r hr
  obtain ⟨C, hC, hb⟩ := exists_lintegral_finiteAngularMass_gaussian_le
    (by decide) hA (hK.forward_supported.angularTruncation ε) hzero (ρ := 1 / 2)
    (by simpa only [Nat.cast_ofNat] using hK.neg_three_lt_gamma) (by norm_num) hkin
  let a (x : Z) := Real.exp (-(1 / 2 * ‖AffineMap.lineMap x.1.1
    (postVel x.1.1 x.1.2 x.2) t‖ ^ 2))
  have ha : Measurable a := by
    dsimp only [a, AffineMap.lineMap_apply_module]
    fun_prop
  have hnon (x : Z) : 0 ≤ a x := Real.exp_nonneg _
  have hle := lintegral_mul_partner_sq_le_of_slice_le J hk hj ha hnon
    (fun w => by simpa only [add_zero, a] using hb w t ht) hg
  have hi : Integrable (fun x : Z => a x * g x.1.2 ^ 2) J.collisionMeasure := by
    refine ⟨(ha.mul (hg.comp measurable_fst.snd |>.pow_const _)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
      mul_nonneg (hnon x) (sq_nonneg _))]
    exact hle.trans_lt (ENNReal.mul_lt_top hC.lt_top hW.lt_top)
  simpa only [a, stdMaxwellian_def, Nat.cast_ofNat,
    show ∀ r : ℝ, -r / 2 = -(1 / 2 * r) by intro r; ring,
    mul_assoc] using hi.const_mul ((2 * Real.pi) ^ (-(3 : ℝ) / 2))

private theorem AMUXY.JFA.postVel_sub_orthogonal_displacement (v w σ : V) (hσ : ‖σ‖ = 1) :
    ⟪postVel v w σ - w, v - postVel v w σ⟫ = 0 := by
  have hA : postVel v w σ - w = (1 / 2 : ℝ) • ((v - w) + ‖v - w‖ • σ) := by
    rw [postVel_sub, postVel_zero]
  have hB : v - postVel v w σ = (1 / 2 : ℝ) • ((v - w) - ‖v - w‖ • σ) := by
    simp only [postVel]
    module
  rw [hA, hB, real_inner_smul_left, real_inner_smul_right,
    inner_sub_right, inner_add_left, inner_add_left, real_inner_comm (‖v - w‖ • σ) (v - w),
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg
      (norm_nonneg _), hσ, mul_one]
  ring

/-- At forward angles the displacement is smaller than the outgoing relative leg. -/
theorem AMUXY.JFA.norm_displacement_le_postVel_sub (v w σ : V)
    (h : 0 ≤ ⟪v - w, σ⟫) : ‖v - postVel v w σ‖ ≤ ‖postVel v w σ - w‖ := by
  let z := v - w
  have hA : postVel v w σ - w = (1 / 2 : ℝ) • (z + ‖z‖ • σ) := by
    rw [postVel_sub, postVel_zero]
  have hB : v - postVel v w σ = (1 / 2 : ℝ) • (z - ‖z‖ • σ) := by
    simp only [postVel, z]
    module
  rw [hA, hB, norm_smul, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right]
  linarith [mul_nonneg (norm_nonneg z) h]

private theorem AMUXY.JFA.exists_evenMixedGaussianRemainder_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v w σ : V), ‖σ‖ = 1 → 0 ≤ ⟪v - w, σ⟫ →
      |evenMixedGaussianRemainder ((v, w), (postVel v w σ, postVelStar v w σ))| ≤
        C * min (‖v - postVel v w σ‖ ^ 2) 1 *
          Real.exp (-(‖postVel v w σ‖ ^ 2 + ‖w‖ ^ 2) / 80) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_even_maxwellian_cross_sub_le 3
  refine ⟨C, hC, fun v w σ hσ hf => ?_⟩
  simpa only [evenMixedGaussianRemainder, Real.sqrt_eq_rpow] using hbound
    (postVel v w σ) w (v - postVel v w σ) (postVel_sub_orthogonal_displacement v w σ hσ)
    (norm_displacement_le_postVel_sub v w σ hf)

/-- The support condition holds almost everywhere for the collision measure. -/
theorem AMUXY.JFA.collisionMeasure_ae_forward (K : CollisionKernel 3)
    (hk : Measurable K.kin) (hb : Measurable K.ang) (hf : NonCutoff.IsForwardSupported K) :
    ∀ᵐ x : Z ∂K.collisionMeasure, 0 ≤ ⟪x.1.1 - x.1.2, (x.2 : V)⟫ := by
  let U (x : Z) := ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2)
  have hU : Measurable U := (K.measurable_B_comp hk hb (by fun_prop) (by fun_prop)).ennreal_ofReal
  let ν : Measure Z := (volume.prod volume).prod (sphereMeasure 3)
  have hbase : ∀ᵐ x ∂ν, U x ≠ 0 → 0 ≤ ⟪x.1.1 - x.1.2, (x.2 : V)⟫ := by
    refine Filter.Eventually.of_forall fun x hx => le_of_not_gt fun hneg => hx ?_
    have hh : K.ang (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖) = 0 :=
      hf.ang_div_norm_eq_zero_of_inner_neg (norm_eq_of_mem_sphere x.2) hneg
    simp only [U, CollisionKernel.B, hh, mul_zero, ENNReal.ofReal_zero]
  exact (ae_withDensity_iff (μ := ν) hU).mpr hbase

/-- The even Gaussian remainder in the proof of Lemma 2.15, integrated
with the Gaussian decay at the partner velocity still present. -/
theorem AMUXY.JFA.exists_damped_even_gaussian_bound
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {g : V → ℝ}, Measurable g →
      (∫⁻ x : Z, ENNReal.ofReal (|evenMixedGaussianRemainder (collisionPair x)| *
        |g (postVel x.1.1 x.1.2 x.2) * g x.1.2|) ∂K.collisionMeasure) ≤
        C * weightedVelocityEnergy (γ + 2 * s)
          (fun v => Real.exp (-(1 / 160 * ‖v‖ ^ 2)) * g v) := by
  obtain ⟨A, hA⟩ := hK.exists_angular_tail_bound
  obtain ⟨B, hB, h⟩ := hA.exists_lintegral_min_mul_postGaussian_le
    hK.forward_supported (by decide) hK.s_pos.le hK.s_lt_one
    (by simpa only [Nat.cast_ofNat] using (show -(3 : ℝ) < γ + 2 * s
      from by linarith [hK.neg_three_lt_gamma, hK.s_pos])) hkin
      (ρ := 1 / 80) (by norm_num)
  obtain ⟨D, hD, hgeom⟩ := exists_evenMixedGaussianRemainder_bound
  refine ⟨ENNReal.ofReal D * (2 * B), by finiteness, fun {g} hg => ?_⟩
  let I (p : (V × V) × (V × V)) := ENNReal.ofReal
    (min (‖p.2.1 - p.1.1‖ ^ 2) 1 * Real.exp (-(1 / 80 * ‖p.2.1‖ ^ 2)) *
      (Real.exp (-(1 / 160 * ‖p.1.2‖ ^ 2)) * g p.1.2) ^ 2)
  let T (p : (V × V) × (V × V)) := (p.2.swap, p.1.swap)
  have hI : Measurable I := by dsimp only [I]; fun_prop
  have hT : Measurable T := by dsimp only [T]; fun_prop
  have hsym := lintegral_collisionPair_reverse_eq K hk hK.measurable_angular hI
  change (∫⁻ x : Z, I (T (collisionPair x)) ∂K.collisionMeasure) =
    ∫⁻ x : Z, I (collisionPair x) ∂K.collisionMeasure at hsym
  have hpt : ∀ᵐ x : Z ∂K.collisionMeasure,
      ENNReal.ofReal (|evenMixedGaussianRemainder (collisionPair x)| *
        |g (postVel x.1.1 x.1.2 x.2) * g x.1.2|) ≤
        ENNReal.ofReal D * (I (collisionPair x) + I (T (collisionPair x))) := by
    filter_upwards [collisionMeasure_ae_forward K hk hK.measurable_angular hK.forward_supported]
      with x hx
    rcases x with ⟨⟨v, w⟩, σ⟩
    let u := postVel v w σ
    let τ := min (‖u - v‖ ^ 2) 1
    have hτ : 0 ≤ τ := le_min (sq_nonneg _) zero_le_one
    have hG := hgeom v w σ (norm_eq_of_mem_sphere σ) hx
    change |evenMixedGaussianRemainder (collisionPair ((v, w), σ))| ≤ _ at hG
    rw [norm_sub_rev v u, show -(‖u‖ ^ 2 + ‖w‖ ^ 2) / 80 =
      -(1 / 80 * ‖u‖ ^ 2) + -(1 / 80 * ‖w‖ ^ 2) by ring, Real.exp_add] at hG
    have hdispl : ‖postVelStar v w σ - w‖ = ‖u - v‖ := by
      rw [postVelStar_sub_self, norm_neg]
    have hsq : |g u * g w| ≤ g u ^ 2 + g w ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|g u| - |g w|), sq_abs (g u), sq_abs (g w)]
    dsimp only [I, T, collisionPair, Prod.snd_swap, Prod.fst_swap]
    rw [norm_sub_rev w (postVelStar v w σ), hdispl]
    change _ ≤ ENNReal.ofReal D * _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hD]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (D * τ * (Real.exp (-(1 / 80 * ‖u‖ ^ 2)) *
          Real.exp (-(1 / 80 * ‖w‖ ^ 2)))) * (g u ^ 2 + g w ^ 2) :=
        mul_le_mul hG hsq (abs_nonneg _) (by positivity)
      _ = _ := by
        simp only [mul_pow, ← Real.exp_nat_mul]
        dsimp only [τ, u]
        ring_nf
  have hIle := lintegral_mul_partner_sq_le_of_slice_le K hk hK.measurable_angular
    (a := fun x : Z => min (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) 1 *
      Real.exp (-(1 / 80 * ‖postVel x.1.1 x.1.2 x.2‖ ^ 2))) (by fun_prop)
    (fun _ => mul_nonneg (le_min (sq_nonneg _) zero_le_one) (Real.exp_nonneg _))
    (fun w => by simpa only [mul_assoc] using h w)
    (show Measurable (fun v => Real.exp (-(1 / 160 * ‖v‖ ^ 2)) * g v) by fun_prop)
  refine (lintegral_mono_ae hpt).trans ?_
  have hsum : Measurable (fun x : Z => I (collisionPair x) + I (T (collisionPair x))) :=
    (hI.comp continuous_collisionPair.measurable).add
      (hI.comp (hT.comp continuous_collisionPair.measurable))
  have hfirst : Measurable (fun x : Z => I (collisionPair x)) :=
    hI.comp continuous_collisionPair.measurable
  rw [lintegral_const_mul _ hsum, lintegral_add_left hfirst, hsym, ← two_mul, mul_assoc]
  have hbound := mul_le_mul_right hIle 2
  exact mul_le_mul_right (by simpa only [I, collisionPair, mul_assoc] using hbound) _

end KineticTheory.Boltzmann
