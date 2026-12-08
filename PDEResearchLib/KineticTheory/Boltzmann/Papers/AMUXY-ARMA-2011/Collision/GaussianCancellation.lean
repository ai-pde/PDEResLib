import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.Sobolev
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.SchwartzProjection
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.GaussianIntegration
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.KineticBlocks.SchwartzRelativePower
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.CancellationLemma.CancellationPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Collision.Hardy
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.CancellationEstimate
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightedEnergy
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.GaussianLocalization.GaussianInputEnergy
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestEnergy
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.NonIsotropicSobolev

/-! # Cancellation of the quadratic pairing with a Maxwellian-weighted input -/

open MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "M" => stdMaxwellian 3
local notation "q" => fun v : V => Real.sqrt (M v)

/-- The signed square difference in the cutoff collision measure is the convolution
pairing, with the gain and loss integrability stated separately. -/
theorem cutoff_collisionMeasure_squareDifference_eq_cancellation_convolution
    {K : CollisionKernel 3} (hK : IsForwardSupported K) (hb : Measurable K.ang)
    (hk : Measurable K.kin) {ε γ : ℝ} (hε : 0 ≤ ε)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) {F h : V → ℝ} (hh : Measurable h) :
    let S := sphere (0 : V) 1
    let Z := (V × V) × S
    let J := K.angularTruncation ε
    let G (x : Z) := F x.1.2 * h (postVel x.1.1 x.1.2 x.2) ^ 2
    let L (x : Z) := F x.1.2 * h x.1.1 ^ 2
    let C (v u : V) := cancellationKernel 3 (fun r t => r ^ γ * K.ang t) ε ‖v - u‖
    Integrable G J.collisionMeasure → Integrable L J.collisionMeasure →
    Integrable (fun x : V × V => F x.1 * (h x.2 ^ 2 * C x.2 x.1))
      (volume.prod volume) →
    (∫ x, (G x - L x) ∂J.collisionMeasure) = ∫ v, h v ^ 2 * ∫ u, F u * C v u := by
  intro S Z J G L C hG hL hProduct
  have hJb := K.measurable_angularTruncation_ang hb ε
  let e : Z ≃ᵐ V × (V × S) :=
    ((MeasurableEquiv.prodComm : (V × V) ≃ᵐ (V × V)).prodCongr
      (MeasurableEquiv.refl S)).trans MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e ((volume.prod volume).prod (sphereMeasure 3))
      (volume.prod (volume.prod (sphereMeasure 3))) :=
    (measurePreserving_prodAssoc volume volume (sphereMeasure 3)).comp
      ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).prod
        (MeasurePreserving.id _))
  have hLift {A : Z → ℝ} (hA : Integrable A J.collisionMeasure) :
      Integrable (fun x => J.B ((e.symm x).1.1 - (e.symm x).1.2) (e.symm x).2 *
        A (e.symm x)) (volume.prod (volume.prod (sphereMeasure 3))) :=
    ((he.symm e).integrable_comp_emb e.symm.measurableEmbedding).2
      ((integrable_collisionMeasure_iff J hk hJb).mp hA)
  let D (x : Z) := J.B (x.1.1 - x.1.2) x.2 * (G x - L x)
  have hi' : Integrable (D ∘ e.symm) (volume.prod (volume.prod (sphereMeasure 3))) :=
    hLift (hG.sub hL)
  have hB (v u : V) (σ : S) : J.B (v - u) σ =
      ‖v - u‖ ^ γ * J.ang (⟪v - u, σ⟫ / ‖v - u‖) := by
    unfold CollisionKernel.B
    rw [show J.kin ‖v - u‖ = ‖v - u‖ ^ γ from hkin _ (norm_nonneg _)]
  rw [integral_collisionMeasure J hk hJb]
  change (∫ x, D x ∂((volume.prod volume).prod (sphereMeasure 3))) = _
  rw [← (he.symm e).integral_comp' D]
  change (∫ x, (D ∘ e.symm) x ∂volume.prod (volume.prod (sphereMeasure 3))) = _
  rw [integral_prod _ hi']
  calc
    _ = ∫ u, ∫ v, F u * (h v ^ 2 * C v u) := by
      apply integral_congr_ae
      filter_upwards [hi'.prod_right_ae, (hLift hG).prod_right_ae,
        (hLift hL).prod_right_ae] with u hu huG huL
      by_cases hFu : F u = 0
      · change (∫ x : V × S,
          J.B (x.1 - u) x.2 * (F u * h (postVel x.1 u x.2) ^ 2 - F u * h x.1 ^ 2)
            ∂volume.prod (sphereMeasure 3)) = _
        simp only [hFu, zero_mul, sub_self, mul_zero]
        rw [MeasureTheory.integral_zero, MeasureTheory.integral_zero]
      have hiG : Integrable (fun x : V × S => J.B (x.1 - u) x.2 *
          h (postVel x.1 u x.2) ^ 2) (volume.prod (sphereMeasure 3)) := by
        apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hFu) _).mp
        refine huG.congr (ae_of_all _ fun x => ?_)
        change J.B (x.1 - u) x.2 * (F u * h (postVel x.1 u x.2) ^ 2) = _
        ring
      have hiL : Integrable (fun x : V × S => J.B (x.1 - u) x.2 *
          h x.1 ^ 2) (volume.prod (sphereMeasure 3)) := by
        apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hFu) _).mp
        refine huL.congr (ae_of_all _ fun x => ?_)
        change J.B (x.1 - u) x.2 * (F u * h x.1 ^ 2) = _
        ring
      have hc := integral_cutoff_productDifference_eq_cancellationKernel (by decide)
        hK hb hε (fun r => r ^ γ) (measurable_id.pow_const _) u (hh.pow_const 2)
        (by simpa only [hB] using hiG) (by simpa only [hB] using hiL)
      dsimp only at hc
      rw [integral_const_mul, ← hc, integral_prod _ hu, ← integral_const_mul]
      apply integral_congr_ae (ae_of_all _ fun v => ?_)
      rw [← integral_const_mul]
      apply integral_congr_ae (ae_of_all _ fun σ => ?_)
      change J.B (v - u) σ * (F u * h (postVel v u σ) ^ 2 - F u * h v ^ 2) = _
      rw [hB]
      ring
    _ = ∫ v, ∫ u, F u * (h v ^ 2 * C v u) := integral_integral_swap hProduct
    _ = _ := by
      apply integral_congr_ae (ae_of_all _ fun v => ?_)
      rw [← integral_const_mul]
      apply integral_congr_ae (ae_of_all _ fun u => ?_)
      ac_rfl

/-- The product integrability needed to exchange the velocities in the cutoff
cancellation term holds for Schwartz inputs throughout the locally integrable power range. -/
theorem integrable_cutoff_cancellation_product
    {K : CollisionKernel 3} {s γ : ℝ} {B : ℝ≥0} (hB : HasAngularTailBound K s B)
    (hs : s < 1) (hγ : -3 < γ) {ε : ℝ} (hε : 0 ≤ ε) (F H : 𝓢(V, ℝ)) :
    Integrable (fun x : V × V => F x.2 * (H x.1 *
      cancellationKernel 3 (fun r t => r ^ γ * K.ang t) ε ‖x.1 - x.2‖))
      (volume.prod volume) := by
  obtain ⟨D, hD, hbound⟩ := hB.exists_enorm_cancellationKernel_power_le hs γ
  let C := cancellationKernel 3 (fun r t => r ^ γ * K.ang t) ε
  have hC : Measurable C := by
    have hm : Measurable (Function.uncurry (fun (r t : ℝ) => r ^ γ * K.ang t)) :=
      (measurable_fst.pow_const γ).mul (hB.measurable_ang.comp measurable_snd)
    have hi := (measurable_cancellationIntegrand (d := 3) hm).stronglyMeasurable
    exact measurable_const.mul (hi.integral_prod_right' (ν := volume.restrict
      (Set.Ioc ε (Real.pi / 2)))).measurable
  have hpow := integrable_schwartz_mul_schwartz_relative_rpow F H (by
    simpa [Vel, finrank_euclideanSpace] using hγ)
  refine (hpow.norm.const_mul D.toReal).mono' ?_ ?_
  · exact ((F.continuous.measurable.comp measurable_snd).mul
      ((H.continuous.measurable.comp measurable_fst).mul
        (hC.comp (measurable_fst.sub measurable_snd).norm))).aestronglyMeasurable
  · filter_upwards with x
    let r := ‖x.1 - x.2‖
    have hCr := ENNReal.toReal_mono (ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top)
      (hbound ε hε r (norm_nonneg _))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
      toReal_enorm] at hCr
    change ‖F x.2 * (H x.1 * C r)‖ ≤ D.toReal * ‖F x.2 * H x.1 * r ^ γ‖
    have hr : 0 ≤ r := norm_nonneg _
    simp only [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hr γ)]
    calc
      _ ≤ ‖F x.2‖ * (‖H x.1‖ * (D.toReal * r ^ γ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCr (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring

private theorem integrable_cutoff_gaussian_square
    {K : CollisionKernel 3} {s γ ε ρ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hε : 0 < ε) (hρ : 0 < ρ)
    {h : V → ℝ} (hh : Measurable h) (hW : weightedVelocityEnergy γ h ≠ ⊤)
    (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x : (V × V) × sphere (0 : V) 1 =>
      Real.exp (-(ρ * ‖AffineMap.lineMap x.1.1 (postVel x.1.1 x.1.2 x.2) τ‖ ^ 2)) *
        h x.1.2 ^ 2) (K.angularTruncation ε).collisionMeasure := by
  let J := K.angularTruncation ε
  have hJb := K.measurable_angularTruncation_ang hK.measurable_angular ε
  have hmass : (∫⁻ θ in Set.Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ ^ (3 - 2 : ℕ) * K.ang (Real.cos θ))) ≠ ⊤ := by
    simpa only [show (3 - 2 : ℕ) = 1 by decide, pow_one] using hK.angular_mass_finite ε hε
  obtain ⟨A, hA⟩ := exists_hasAngularTailBound_zero_angularTruncation K
    hK.measurable_angular hmass
  have hzero : J.ang 1 = 0 := by
    simp [J, CollisionKernel.angularTruncation, angularTruncation, hε.not_gt]
  have hkin (r : ℝ) (hr : 0 < r) : J.kin r = r ^ γ * bracket r ^ (0 : ℝ) := by
    change K.kin r = _
    simpa only [Real.rpow_zero, mul_one] using hK.kinetic_power r hr
  obtain ⟨D, hD, hbound⟩ := exists_lintegral_finiteAngularMass_gaussian_le
    (by decide) hA (hK.forward_supported.angularTruncation ε) hzero
    (by simpa using hK.neg_three_lt_gamma) hρ hkin
  let a (x : (V × V) × sphere (0 : V) 1) :=
    Real.exp (-(ρ * ‖AffineMap.lineMap x.1.1 (postVel x.1.1 x.1.2 x.2) τ‖ ^ 2))
  have ha : Measurable a := by dsimp only [a, AffineMap.lineMap_apply_module]; fun_prop
  have ha₀ (x : (V × V) × sphere (0 : V) 1) : 0 ≤ a x := Real.exp_nonneg _
  have hle := JFA.lintegral_mul_partner_sq_le_of_slice_le J hk hJb ha ha₀
    (fun u => by simpa only [add_zero, a] using hbound u τ hτ) hh
  refine ⟨(ha.mul ((hh.comp measurable_fst.snd).pow_const _)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => mul_nonneg (ha₀ x) (sq_nonneg _))]
  exact hle.trans_lt (ENNReal.mul_lt_top hD.lt_top hW.lt_top)

/-- A Gaussian envelope on the first input makes the cutoff gain and loss squares
integrable with only the order `γ` weighted square integral of the second input. -/
theorem integrable_cutoff_diagonal_of_gaussian_bound
    {K : CollisionKernel 3} {s γ ε ρ A : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hε : 0 < ε) (hρ : 0 < ρ)
    {F h : V → ℝ} (hF : Measurable F) (hh : Measurable h)
    (hW : weightedVelocityEnergy γ h ≠ ⊤)
    (hA : ∀ v, ‖F v‖ ≤ A * Real.exp (-(ρ * ‖v‖ ^ 2))) :
    let Z := (V × V) × sphere (0 : V) 1
    let J := K.angularTruncation ε
    Integrable (fun x : Z => F x.1.2 * h (postVel x.1.1 x.1.2 x.2) ^ 2)
      J.collisionMeasure ∧
    Integrable (fun x : Z => F x.1.2 * h x.1.1 ^ 2) J.collisionMeasure := by
  intro Z J
  let P := V × V
  let L (x : Z) := F x.1.1 * h x.1.2 ^ 2
  let G (x : Z) := F (postVel x.1.1 x.1.2 x.2) * h x.1.2 ^ 2
  have hiL : Integrable L J.collisionMeasure := by
    have hi := integrable_cutoff_gaussian_square hK hk hε hρ hh hW 0 (by simp)
    refine (hi.const_mul A).mono'
      ((hF.comp measurable_fst.fst).mul
        ((hh.comp measurable_fst.snd).pow_const _)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    simpa only [L, norm_mul, Real.norm_of_nonneg (sq_nonneg _),
      AffineMap.lineMap_apply_zero, mul_assoc] using
      mul_le_mul_of_nonneg_right (hA x.1.1) (sq_nonneg (h x.1.2))
  have hiG : Integrable G J.collisionMeasure := by
    have hi := integrable_cutoff_gaussian_square hK hk hε hρ hh hW 1 (by simp)
    refine (hi.const_mul A).mono'
      ((hF.comp (show Measurable (fun x : Z => postVel x.1.1 x.1.2 x.2) by fun_prop)).mul
        ((hh.comp measurable_fst.snd).pow_const _)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    simpa only [G, norm_mul, Real.norm_of_nonneg (sq_nonneg _),
      AffineMap.lineMap_apply_one, mul_assoc] using
      mul_le_mul_of_nonneg_right (hA (postVel x.1.1 x.1.2 x.2)) (sq_nonneg (h x.1.2))
  let e : Z ≃ᵐ Z := exchangeParticleLabels
  have hb := K.measurable_angularTruncation_ang hK.measurable_angular ε
  have he : MeasurePreserving e J.collisionMeasure J.collisionMeasure := by
    apply measurePreserving_exchangeParticleLabels_withDensity
    · exact (J.measurable_B_comp hk hb (by fun_prop) (by fun_prop)).ennreal_ofReal
    · rintro ⟨⟨v, u⟩, σ⟩
      change ENNReal.ofReal (J.B (u - v) (-(σ : V))) = ENNReal.ofReal (J.B (v - u) σ)
      rw [show u - v = -(v - u) by abel]
      simp only [CollisionKernel.B, norm_neg, inner_neg_left, inner_neg_right, neg_neg]
  let U (p : P × P) := F p.1.2 * h p.2.1 ^ 2
  have hU : StronglyMeasurable U := ((hF.comp measurable_fst.snd).mul
    ((hh.comp measurable_snd.fst).pow_const _)).stronglyMeasurable
  refine ⟨(integrable_comp_collisionPair_iff J hk hb hU).mpr ?_, ?_⟩
  · refine (he.integrable_comp_of_integrable hiG).congr (ae_of_all _ fun x => ?_)
    change F (collisionPair (e x)).2.1 * h (collisionPair (e x)).1.2 ^ 2 = _
    rw [collisionPair_exchangeParticleLabels]
    rfl
  · change Integrable (L ∘ e) J.collisionMeasure
    exact he.integrable_comp_of_integrable hiL

/-- The cutoff cancellation identity for a Schwartz background with a
Gaussian bound. -/
theorem cutoff_schwartz_squareDifference_eq_cancellation_convolution
    {K : CollisionKernel 3} {s γ ε ρ A : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hε : 0 < ε) (hρ : 0 < ρ) (F h : 𝓢(V, ℝ))
    (hEnvelope : ∀ v, ‖F v‖ ≤ A * Real.exp (-(ρ * ‖v‖ ^ 2))) :
    (∫ x : (V × V) × sphere (0 : V) 1, F x.1.2 *
      (h (postVel x.1.1 x.1.2 x.2) ^ 2 - h x.1.1 ^ 2)
      ∂(K.angularTruncation ε).collisionMeasure) =
      ∫ v, h v ^ 2 * ∫ u, F u *
        cancellationKernel 3 (fun r t => r ^ γ * K.ang t) ε ‖v - u‖ := by
  let H := SchwartzMap.smulLeftCLM ℝ (h : V → ℝ) h
  have hH (v : V) : H v = h v ^ 2 := by
    rw [SchwartzMap.smulLeftCLM_apply_apply h.hasTemperateGrowth, smul_eq_mul, pow_two]
  obtain ⟨B, hB⟩ := hK.exists_angular_tail_bound
  have hProduct := (integrable_cutoff_cancellation_product
    hB hK.s_lt_one hK.neg_three_lt_gamma hε.le F H).swap
  change Integrable (fun x : V × V => F x.1 * (H x.2 *
    cancellationKernel 3 (fun r t => r ^ γ * K.ang t) ε ‖x.2 - x.1‖))
    (volume.prod volume) at hProduct
  simp only [hH] at hProduct
  obtain ⟨hG, hL⟩ := integrable_cutoff_diagonal_of_gaussian_bound hK hk hε hρ
    F.continuous.measurable h.continuous.measurable
    (weightedVelocityEnergy_ne_top_ofSchwartz γ h) hEnvelope
  have he := cutoff_collisionMeasure_squareDifference_eq_cancellation_convolution
    hK.forward_supported hK.measurable_angular hk hε.le hkin h.continuous.measurable hG hL
    hProduct
  simpa only [← mul_sub] using he

/-- At positive cutoff the diagonal identity for a Maxwellian-weighted Schwartz
background holds throughout the paper's kinetic range. -/
theorem cutoff_gaussian_squareDifference_eq_cancellation_convolution
    {K : CollisionKernel 3} {s γ ε : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hε : 0 < ε) (f h : 𝓢(V, ℝ)) :
    (∫ x : (V × V) × sphere (0 : V) 1, q x.1.2 * f x.1.2 *
      (h (postVel x.1.1 x.1.2 x.2) ^ 2 - h x.1.1 ^ 2)
      ∂(K.angularTruncation ε).collisionMeasure) =
      ∫ v, h v ^ 2 * ∫ u, q u * f u *
        cancellationKernel 3 (fun r t => r ^ γ * K.ang t) ε ‖v - u‖ := by
  let Q := stdMaxwellianPowerRealSchwartz 3 (1 / 2) (by norm_num)
  let F := SchwartzMap.smulLeftCLM ℝ (Q : V → ℝ) f
  have hF (v : V) : F v = q v * f v := by
    rw [SchwartzMap.smulLeftCLM_apply_apply Q.hasTemperateGrowth, smul_eq_mul,
      stdMaxwellianPowerRealSchwartz_apply]
    change M v ^ (1 / 2 : ℝ) * f v = Real.sqrt (M v) * f v
    rw [Real.sqrt_eq_rpow]
  let A := SchwartzMap.seminorm ℝ 0 0 f
  let c : ℝ := ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (1 / 2 : ℝ)
  have hq (v : V) : Real.sqrt (M v) = c * Real.exp (-(1 / 4 * ‖v‖ ^ 2)) := by
    rw [Real.sqrt_eq_rpow, stdMaxwellian_def, Real.mul_rpow (by positivity) (Real.exp_nonneg _),
      ← Real.exp_mul]
    simp only [c, Nat.cast_ofNat]
    congr 2
    ring
  have hEnvelope (v : V) : ‖F v‖ ≤ (A * c) * Real.exp (-(1 / 4 * ‖v‖ ^ 2)) := by
    rw [hF, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hq]
    calc
      _ ≤ (c * Real.exp (-(1 / 4 * ‖v‖ ^ 2))) * A :=
        mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ f v) (by
          dsimp only [c]
          positivity)
      _ = _ := by ring
  simpa only [hF] using cutoff_schwartz_squareDifference_eq_cancellation_convolution
    hK hk hkin hε (by norm_num : 0 < (1 / 4 : ℝ)) F h hEnvelope

/-- Polynomial convolution against any positive power of the Maxwellian. -/
private theorem exists_lintegral_norm_sub_rpow_mul_maxwellianPower_le
    (γ ρ : ℝ) (hγ : -(3 : ℝ) < γ) (hρ : 0 < ρ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ w : V,
      (∫⁻ v, ENNReal.ofReal (‖v - w‖ ^ γ * M v ^ ρ)) ≤
        C * ENNReal.ofReal (bracket w ^ γ) := by
  obtain ⟨A, hA, hbound⟩ := exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le
    (E := V) γ 0 0 (by simpa only [Vel, finrank_euclideanSpace_fin, Nat.cast_ofNat] using hγ)
    (ρ := ρ / 2) (by positivity)
  let c : ℝ := ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ ρ
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hM (v : V) : M v ^ ρ = c * Real.exp (-(ρ / 2 * ‖v‖ ^ 2)) := by
    rw [stdMaxwellian_def, Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul]
    simp only [c, Nat.cast_ofNat]
    congr 2
    ring
  refine ⟨ENNReal.ofReal c * A, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA, fun w => ?_⟩
  let F (v : V) := ENNReal.ofReal (‖v - w‖ ^ γ * M v ^ ρ)
  change (∫⁻ v, F v) ≤ _
  rw [← lintegral_add_right_eq_self F w]
  simp only [F, add_sub_cancel_right, hM, mul_left_comm _ c, ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
  refine mul_le_mul_right ?_ _
  simpa only [Real.rpow_zero, mul_one, add_zero] using hbound w

theorem exists_lintegral_gaussian_relativePower_mul_le_l2 {γ ρ : ℝ}
    (hγ : -(3 / 2 : ℝ) < γ) (hρ : 0 < ρ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : V → ℝ}, Measurable f → ∀ v : V,
      (∫⁻ u : V, ENNReal.ofReal (‖u - v‖ ^ γ * M u ^ ρ) * ‖f u‖ₑ) ≤
        C * eLpNorm f 2 volume * ENNReal.ofReal (bracket v ^ γ) := by
  obtain ⟨A, hA, hconv⟩ := exists_lintegral_norm_sub_rpow_mul_maxwellianPower_le
    (2 * γ) (2 * ρ) (by linarith) (by positivity)
  refine ⟨A ^ (1 / 2 : ℝ), ENNReal.rpow_ne_top_of_nonneg (by norm_num) hA, fun {f} hf v => ?_⟩
  let F (u : V) := ENNReal.ofReal (‖u - v‖ ^ γ * M u ^ ρ)
  have hF : Measurable F :=
    (((continuous_id.sub continuous_const).norm.measurable.pow_const _).mul
      (continuous_maxwellian.measurable.pow_const ρ)).ennreal_ofReal
  have hF₂ (u : V) : F u ^ (2 : ℝ) = ENNReal.ofReal (‖u - v‖ ^ (2 * γ) * M u ^ (2 * ρ))
    := by
    rw [ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (stdMaxwellian_pos _).le ρ)), mul_pow,
      show 2 * γ = γ * (2 : ℝ) by ring, Real.rpow_mul (norm_nonneg _), Real.rpow_two,
      show 2 * ρ = ρ * (2 : ℝ) by ring, Real.rpow_mul (stdMaxwellian_pos _).le, Real.rpow_two]
  have hbr : ENNReal.ofReal (bracket v ^ (2 * γ)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (bracket v ^ γ) := by
    rw [ENNReal.ofReal_rpow_of_pos (bracket_rpow_pos v _), ← Real.rpow_mul (bracket_pos v).le]
    congr 2
    ring
  have hL₂ : (∫⁻ u, ‖f u‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = eLpNorm f 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
    norm_num
  calc
    _ ≤ (∫⁻ u, F u ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∫⁻ u, ‖f u‖ₑ ^ (2 : ℝ)) ^ (1
      / 2 : ℝ) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
        hF.aemeasurable hf.enorm.aemeasurable
    _ ≤ (A * ENNReal.ofReal (bracket v ^ (2 * γ))) ^ (1 / 2 : ℝ) * eLpNorm f 2 volume := by
      simp_rw [hF₂, hL₂]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow (hconv v) (by norm_num : 0 ≤ (1 / 2 : ℝ))) _
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hbr]
      ac_rfl

theorem enorm_gaussian_cancellation_le_of_relative_power
    {K : CollisionKernel 3} {γ β ε : ℝ} {A D N : ℝ≥0∞} {f h Q : V → ℝ}
    (hf : Measurable f) (hh : Measurable h) (hq : Measurable Q) (hq₀ : ∀ u, 0 ≤ Q u)
    (hker : ∀ r ≥ 0, ‖cancellationKernel 3 (fun z t => z ^ γ * K.ang t) ε r‖ₑ ≤
      A * ENNReal.ofReal (r ^ γ))
    (hconv : ∀ v : V, (∫⁻ u : V,
      ENNReal.ofReal (‖u - v‖ ^ γ * Q u) * ‖f u‖ₑ) ≤
        D * N * ENNReal.ofReal (bracket v ^ β)) :
    ‖∫ v : V, h v ^ 2 * ∫ u : V, Q u * f u *
        cancellationKernel 3 (fun r t => r ^ γ * K.ang t) ε ‖v - u‖‖ₑ ≤
      A * (D * N) * weightedVelocityEnergy β h := by
  let S (v u : V) := cancellationKernel 3 (fun r t => r ^ γ * K.ang t) ε ‖v - u‖
  have hInner (v : V) : ‖∫ u : V, Q u * f u * S v u‖ₑ ≤
      (A * (D * N)) * ENNReal.ofReal (bracket v ^ β) := by
    let F (u : V) := ENNReal.ofReal (‖u - v‖ ^ γ * Q u) * ‖f u‖ₑ
    have hFm : Measurable F :=
      ((((continuous_id.sub continuous_const).norm.measurable.pow_const _).mul
        hq).ennreal_ofReal).mul hf.enorm
    calc
      _ ≤ ∫⁻ u : V, ‖Q u * f u * S v u‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ u : V, A * F u := by
        apply lintegral_mono
        intro u
        have hk := hker ‖v - u‖ (norm_nonneg _)
        change ‖Q u * f u * S v u‖ₑ ≤ A * F u
        rw [enorm_mul, enorm_mul,
          Real.enorm_eq_ofReal (hq₀ u)]
        refine (mul_le_mul_right hk _).trans_eq ?_
        simp only [F, norm_sub_rev u v, ENNReal.ofReal_mul
          (Real.rpow_nonneg (norm_nonneg _) _)]
        ac_rfl
      _ ≤ _ := by
        rw [lintegral_const_mul _ hFm]
        exact (mul_le_mul_right (hconv v) A).trans_eq (by ac_rfl)
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc
    _ ≤ ∫⁻ v : V, (A * (D * N)) *
        ENNReal.ofReal (bracket v ^ β * h v ^ 2) := by
      apply lintegral_mono
      intro v
      change ‖h v ^ 2 * (∫ u : V, Q u * f u * S v u)‖ₑ ≤
        (A * (D * N)) * ENNReal.ofReal (bracket v ^ β * h v ^ 2)
      rw [enorm_mul, Real.enorm_eq_ofReal (sq_nonneg _),
        ENNReal.ofReal_mul (bracket_rpow_nonneg _ _)]
      exact (mul_le_mul_right (hInner v) _).trans_eq (by ac_rfl)
    _ = _ := by
      unfold weightedVelocityEnergy
      exact lintegral_const_mul _ (f := fun v => ENNReal.ofReal (bracket v ^ β * h v ^ 2))
        ((continuous_bracket_rpow β).measurable.mul (hh.pow_const 2)).ennreal_ofReal

/-- The first case of Lemma 2.11, (2.12), with a constant independent of the angular cutoff.
The squared test is controlled in `L²_{γ/2}`. -/
theorem exists_enorm_maxwellianPower_cancellation_le_l2
    {K : CollisionKernel 3} {s γ : ℝ} {B : ℝ≥0}
    (hB : HasAngularTailBound K s B) (hs : s < 1) (hγ : -(3 / 2 : ℝ) < γ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ ε ≥ 0, ∀ {f h : V → ℝ}, Measurable f → Measurable h →
      ‖∫ v : V, h v ^ 2 * ∫ u : V, M u ^ ρ * f u *
          cancellationKernel 3 (fun r t => r ^ γ * K.ang t) ε ‖v - u‖‖ₑ ≤
        C * eLpNorm f 2 volume * weightedVelocityEnergy γ h := by
  obtain ⟨A, hA, hker⟩ := hB.exists_enorm_cancellationKernel_power_le hs γ
  obtain ⟨D, hD, hconv⟩ := exists_lintegral_gaussian_relativePower_mul_le_l2 hγ hρ
  refine ⟨A * D, ENNReal.mul_ne_top hA hD, fun ε hε {f h} hf hh => ?_⟩
  simpa only [mul_assoc] using
    enorm_gaussian_cancellation_le_of_relative_power (Q := fun u => M u ^ ρ) hf hh
      (continuous_maxwellian.measurable.pow_const ρ)
      (fun u => Real.rpow_nonneg (stdMaxwellian_pos u).le _) (hker ε hε) (hconv hf)


theorem exists_enorm_gaussian_cancellation_le_l2 {K : CollisionKernel 3} {s γ : ℝ} {B : ℝ≥0}
    (hB : HasAngularTailBound K s B) (hs : s < 1) (hγ : -(3 / 2 : ℝ) < γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ ε ≥ 0, ∀ {f h : V → ℝ}, Measurable f → Measurable h →
      ‖∫ v : V, h v ^ 2 * ∫ u : V, q u * f u *
          cancellationKernel 3 (fun r t => r ^ γ * K.ang t) ε ‖v - u‖‖ₑ ≤
        C * eLpNorm f 2 volume * weightedVelocityEnergy γ h := by
  simpa only [Real.sqrt_eq_rpow] using
    exists_enorm_maxwellianPower_cancellation_le_l2 hB hs hγ (ρ := 1 / 2) (by norm_num)

private theorem gaussian_relativePower_le_weight {γ a ρ : ℝ}
    (hγ : γ ≤ 0) (ha : a ≤ γ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v u : V,
      ‖v - u‖ ^ γ * M u ^ ρ ≤
        C * bracket v ^ γ * (‖v - u‖ ^ a + 1) := by
  obtain ⟨D, hD, hp⟩ := exists_bracket_sub_rpow_mul_maxwellian_rpow_le 3 γ
    (a := ρ) hρ
  refine ⟨(2 : ℝ) ^ (-γ) * D, by positivity, fun v u => ?_⟩
  let z := v - u
  have hg : 0 ≤ M u ^ ρ := Real.rpow_nonneg (stdMaxwellian_pos _).le _
  have he : ‖z‖ ^ γ ≤ ((2 : ℝ) ^ (-γ) * bracket z ^ γ) * (‖z‖ ^ a + 1) := by
    rcases (norm_nonneg z).eq_or_lt with hzero | hpos
    · rcases hγ.eq_or_lt with hr | hr
      · subst γ
        simp only [Real.rpow_zero, neg_zero, one_mul]
        linarith [Real.rpow_nonneg (norm_nonneg z) a]
      · rw [← hzero, Real.zero_rpow hr.ne]
        exact mul_nonneg (mul_nonneg (by positivity) (bracket_rpow_nonneg _ _))
          (add_nonneg (Real.rpow_nonneg (le_refl 0) a) zero_le_one)
    by_cases hz : ‖z‖ ≤ 1
    · have h2 := Real.rpow_le_rpow_of_nonpos (bracket_pos z)
        (bracket_le_two_of_norm_le_one hz) hγ
      have hc : 1 ≤ (2 : ℝ) ^ (-γ) * bracket z ^ γ := by
        calc
          1 = 2 ^ (-γ) * 2 ^ γ := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
      exact (Real.rpow_le_rpow_of_exponent_ge hpos hz ha).trans
        (le_mul_of_one_le_left (by positivity : 0 ≤ ‖z‖ ^ a)
          hc |>.trans (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right zero_le_one) (by positivity)))
    · have h2 := Real.rpow_le_rpow_of_nonpos (bracket_pos z)
        (bracket_le_two_mul_norm (le_of_not_ge hz)) hγ
      rw [Real.mul_rpow (by norm_num) (norm_nonneg _)] at h2
      have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (2 : ℝ) ^ (-γ) by positivity)
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        neg_add_cancel, Real.rpow_zero, one_mul] at hmul
      exact hmul.trans (le_mul_of_one_le_right
        (mul_nonneg (by positivity) (bracket_rpow_nonneg _ _))
        (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)))
  calc
    _ ≤ ((2 : ℝ) ^ (-γ) * bracket z ^ γ * (‖z‖ ^ a + 1)) *
        M u ^ ρ := mul_le_mul_of_nonneg_right he hg
    _ = ((2 : ℝ) ^ (-γ) * (bracket z ^ γ * M u ^ ρ)) *
        (‖z‖ ^ a + 1) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp v u)
      (by positivity : 0 ≤ (2 : ℝ) ^ (-γ)))
      (show 0 ≤ ‖z‖ ^ a + 1 by positivity)).trans_eq (by dsimp only [z]; ring)

/-- The singular Gaussian cancellation estimate of Lemma 2.11 at the local Sobolev order.
A slightly lower comparison exponent is allowed for the endpoint `γ = -3/2`. -/
theorem exists_enorm_maxwellianPower_cancellation_le_sobolev {K : CollisionKernel 3}
    {s γ a : ℝ} {B : ℝ≥0} (hB : HasAngularTailBound K s B) (hs : s < 1)
    (hγ : γ ≤ 0) (ha₀ : -3 < a) (ha₁ : a < -(3 / 2 : ℝ)) (ha : a
      ≤ γ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ε ≥ 0, ∀ f h : 𝓢(V, ℝ),
      ‖∫ v : V, h v ^ 2 * ∫ u : V, (M u ^ (2 * ρ)) * f u *
          cancellationKernel 3 (fun r t => r ^ γ * K.ang t) ε ‖v - u‖‖ₑ ≤
        C * eLpNorm f 2 volume *
          (‖(WeightedBesselPotentialSpace.ofSchwartz (h.postcompCLM Complex.ofRealCLM) :
              WeightedBesselPotentialSpace V ℂ (-a / 2 - 3 / 4) (γ / 2) 2)‖ₑ ^ 2 +
            weightedVelocityEnergy γ h) := by
  obtain ⟨D, hD, hker⟩ := hB.exists_enorm_cancellationKernel_power_le hs γ
  obtain ⟨E, hE, hp⟩ := gaussian_relativePower_le_weight hγ ha hρ
  obtain ⟨A, hA, hL⟩ := exists_eLpNorm_maxwellianPower_mul_le (d := 3) ρ hρ 0
  obtain ⟨G, hG, hHLS⟩ := JFA.exists_lintegral_relative_power_test_sq_le ha₀ ha₁
  refine ⟨D * ENNReal.ofReal E * A * (G + 1), by finiteness, fun ε hε f h => ?_⟩
  let q₄ := stdMaxwellianPowerRealSchwartz 3 ρ hρ
  let F := SchwartzMap.smulLeftCLM ℝ (q₄ : V → ℝ) f
  let H := SchwartzMap.smulLeftCLM ℝ (fun v : V => bracket v ^ (γ / 2)) h
  have hF (u : V) : F u = M u ^ ρ * f u := by
    rw [SchwartzMap.smulLeftCLM_apply_apply q₄.hasTemperateGrowth, smul_eq_mul,
      stdMaxwellianPowerRealSchwartz_apply]
  have hH (v : V) : H v = bracket v ^ (γ / 2) * h v :=
    SchwartzMap.smulLeftCLM_apply_apply (by simp_rw [bracket_rpow_eq]; fun_prop) h v
  have hHL (v : V) : ‖H v‖ₑ ^ 2 = ENNReal.ofReal (bracket v ^ γ * h v ^ 2) := by
    rw [hH, ← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
      mul_pow, ← Real.rpow_two, ← Real.rpow_mul (bracket_pos _).le]
    congr 2
    norm_num
  have hFL : eLpNorm F 1 volume + eLpNorm F 2 volume ≤ A * eLpNorm f 2 volume := by
    have he (p : ℝ≥0∞) :
        eLpNorm F p volume = eLpNorm (SchwartzMap.smulLeftCLM ℂ
          (stdMaxwellianPowerSchwartz 3 ρ hρ : V → ℂ)
            (f.postcompCLM Complex.ofRealCLM)) p volume := by
      apply eLpNorm_congr_norm_ae
      refine ae_of_all _ fun v => ?_
      rw [hF v, SchwartzMap.smulLeftCLM_apply_apply
        (stdMaxwellianPowerSchwartz 3 ρ hρ).hasTemperateGrowth,
        SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
        stdMaxwellianPowerSchwartz_apply, smul_eq_mul, ← Complex.ofReal_mul, Complex.norm_real]
    rw [he 1, he 2]
    simpa only [Real.rpow_zero, one_mul] using hL f
  let hNorm := ‖(BesselPotentialSpace.ofSchwartz (H.postcompCLM Complex.ofRealCLM) :
    BesselPotentialSpace V ℂ (-a / 2 - 3 / 4) 2)‖ₑ ^ 2
  have hNorm_eq : hNorm =
      ‖(WeightedBesselPotentialSpace.ofSchwartz (h.postcompCLM Complex.ofRealCLM) :
          WeightedBesselPotentialSpace V ℂ (-a / 2 - 3 / 4) (γ / 2) 2)‖ₑ ^ 2 := by
    rw [WeightedBesselPotentialSpace.enorm_def, WeightedBesselPotentialSpace.toBessel_ofSchwartz]
    have he : H.postcompCLM Complex.ofRealCLM =
        SchwartzMap.smulLeftCLM ℂ (bracketWeight (γ / 2)) (h.postcompCLM Complex.ofRealCLM) := by
      ext v
      rw [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, hH,
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _),
        bracketWeight_eq, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
        smul_eq_mul, Complex.ofReal_mul]
    simp only [hNorm, he]
  let G₁ (v : V) := ‖H v‖ₑ ^ 2 * ∫⁻ u : V, ‖v - u‖ₑ ^ a * ‖F u‖ₑ
  let G₂ (v : V) := ‖H v‖ₑ ^ 2 * eLpNorm F 1 volume
  have hG₁ : Measurable G₁ := (H.continuous.measurable.enorm.pow_const _).mul
    ((((measurable_fst.sub measurable_snd).enorm.pow_const _).mul
      (F.continuous.measurable.enorm.comp measurable_snd)).lintegral_prod_right')
  have hG₂ : Measurable G₂ := (H.continuous.measurable.enorm.pow_const _).mul_const _
  have hJ₁ : (∫⁻ v, G₁ v) ≤ G * eLpNorm F 2 volume * hNorm :=
    hHLS F.continuous.measurable H
  have hJ₂ : (∫⁻ v, G₂ v) = weightedVelocityEnergy γ h * eLpNorm F 1 volume := by
    simp_rw [G₂, hHL]
    exact lintegral_mul_const _ ((continuous_bracket_rpow γ).measurable.mul
      (h.continuous.measurable.pow_const 2)).ennreal_ofReal
  let S (v u : V) := cancellationKernel 3 (fun r t => r ^ γ * K.ang t) ε ‖v - u‖
  have hpt (v u : V) : ‖h v ^ 2 * ((M u ^ (2 * ρ)) * f u * S v u)‖ₑ ≤
      (D * ENNReal.ofReal E) * (‖H v‖ₑ ^ 2 * (‖v - u‖ₑ ^ a + 1) * ‖F u‖ₑ) := by
    have hq : M u ^ (2 * ρ) = M u ^ ρ * M u ^ ρ := by
      rw [← Real.rpow_add (stdMaxwellian_pos _)]
      congr 1
      ring
    have hv : ENNReal.ofReal (‖v - u‖ ^ a) ≤ ‖v - u‖ₑ ^ a := by
      rcases (norm_nonneg (v - u)).eq_or_lt with he | he
      · simp [← ofReal_norm, ← he, Real.zero_rpow (by linarith : a ≠ 0)]
      · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos he]
    have hp' := ENNReal.ofReal_le_ofReal (hp v u)
    rw [enorm_mul, enorm_mul, enorm_mul, hq, Real.enorm_eq_ofReal (sq_nonneg _),
      enorm_mul, hHL, hF, enorm_mul]
    simp only [Real.enorm_eq_ofReal (Real.rpow_nonneg (stdMaxwellian_pos _).le ρ)]
    have hk := hker ε hε ‖v - u‖ (norm_nonneg _)
    have hnn := Real.rpow_nonneg (stdMaxwellian_pos (d := 3) u).le ρ
    have hr := Real.rpow_nonneg (norm_nonneg (v - u)) γ
    have hw := bracket_rpow_nonneg v γ
    rw [ENNReal.ofReal_mul hr, ENNReal.ofReal_mul (mul_nonneg hE hw),
      ENNReal.ofReal_mul hE, ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _) zero_le_one,
      ENNReal.ofReal_one] at hp'
    rw [ENNReal.ofReal_mul hw]
    calc
      _ ≤ ENNReal.ofReal (h v ^ 2) * (ENNReal.ofReal (M u ^ ρ) *
          ENNReal.ofReal (M u ^ ρ) * ‖f u‖ₑ *
            (D * ENNReal.ofReal (‖v - u‖ ^ γ))) := by
        exact mul_le_mul_right (mul_le_mul_right hk _) _
      _ = D * ((ENNReal.ofReal (‖v - u‖ ^ γ) * ENNReal.ofReal (M u ^ ρ)) *
          (ENNReal.ofReal (h v ^ 2) * (ENNReal.ofReal (M u ^ ρ) * ‖f u‖ₑ))) := by
        ac_rfl
      _ ≤ _ := by
        refine (mul_le_mul_right (mul_le_mul_left (hp'.trans
          (mul_le_mul_right (add_le_add hv (le_refl 1)) _)) _) _).trans_eq ?_
        ac_rfl
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc
    _ = ∫⁻ v : V, ‖∫ u : V, h v ^ 2 * ((M u ^ (2 * ρ)) * f u * S v u)‖ₑ := by
      simp_rw [integral_const_mul]
      rfl
    _ ≤ ∫⁻ v : V, (D * ENNReal.ofReal E) * (G₁ v + G₂ v) := by
      apply lintegral_mono
      intro v
      refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono (hpt v)).trans_eq ?_)
      have hm : Measurable (fun u : V => ‖v - u‖ₑ ^ a * ‖F u‖ₑ) :=
        ((measurable_const.sub measurable_id).enorm.pow_const _).mul
          F.continuous.measurable.enorm
      let J (u : V) := ‖v - u‖ₑ ^ a * ‖F u‖ₑ + ‖F u‖ₑ
      have hJ : Measurable J := hm.add F.continuous.measurable.enorm
      calc
        _ = ∫⁻ u : V, (D * ENNReal.ofReal E * ‖H v‖ₑ ^ 2) * J u := by
          apply lintegral_congr
          intro u
          simp only [J, add_mul, one_mul, mul_assoc]
        _ = _ := by
          rw [lintegral_const_mul _ hJ]
          change _ * (∫⁻ u : V, ‖v - u‖ₑ ^ a * ‖F u‖ₑ + ‖F u‖ₑ) = _
          rw [lintegral_add_left hm, ← eLpNorm_one_eq_lintegral_enorm]
          simp only [G₁, G₂, mul_add]
          congr 1 <;> ac_rfl
    _ ≤ _ := by
      rw [lintegral_const_mul _ (f := fun v => G₁ v + G₂ v) (hG₁.add hG₂),
        lintegral_add_left hG₁, hJ₂, ← hNorm_eq]
      have hf₁ := (le_self_add : eLpNorm F 1 volume ≤ eLpNorm F 1 volume +
        eLpNorm F 2 volume).trans hFL
      have hf₂ := (le_add_self : eLpNorm F 2 volume ≤ eLpNorm F 1 volume +
        eLpNorm F 2 volume).trans hFL
      calc
        _ ≤ (D * ENNReal.ofReal E) * (G * (A * eLpNorm f 2 volume) * hNorm +
            weightedVelocityEnergy γ h * (A * eLpNorm f 2 volume)) :=
          mul_le_mul_right (add_le_add (hJ₁.trans (mul_le_mul_left (mul_le_mul_right hf₂ _) _))
            (mul_le_mul_right hf₁ _)) _
        _ = ((D * ENNReal.ofReal E) * A * eLpNorm f 2 volume) *
            (G * hNorm + weightedVelocityEnergy γ h) := by simp only [mul_add]; ac_rfl
        _ ≤ ((D * ENNReal.ofReal E) * A * eLpNorm f 2 volume) *
            ((G + 1) * (hNorm + weightedVelocityEnergy γ h)) := by
          apply mul_le_mul_right
          rw [add_mul, one_mul]
          exact add_le_add (mul_le_mul_right le_self_add _) le_add_self
        _ = _ := by ac_rfl

private theorem weightedVelocityEnergy_le_sobolev {m : ℝ} (hm : 0 ≤ m)
    (γ : ℝ) (h : 𝓢(V, ℝ)) :
    weightedVelocityEnergy γ h ≤
      ‖(WeightedBesselPotentialSpace.ofSchwartz (h.postcompCLM Complex.ofRealCLM) :
          WeightedBesselPotentialSpace V ℂ m (γ / 2) 2)‖ₑ ^ 2 := by
  let U : WeightedBesselPotentialSpace V ℂ m (γ / 2) 2 :=
    WeightedBesselPotentialSpace.ofSchwartz (h.postcompCLM Complex.ofRealCLM)
  let f := SchwartzMap.smulLeftCLM ℂ (bracketWeight (γ / 2))
    (h.postcompCLM Complex.ofRealCLM)
  have hnorm := ENNReal.ofReal_le_ofReal
    (BesselPotentialSpace.norm_toL2_le hm (WeightedBesselPotentialSpace.toBessel U))
  have he : ‖WeightedBesselPotentialSpace.toBessel U‖ₑ = ‖U‖ₑ :=
    (WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ m (γ / 2) 2).enorm_map U
  rw [ofReal_norm, ofReal_norm, he] at hnorm
  refine le_trans ?_ (pow_le_pow_left' hnorm 2)
  rw [show WeightedBesselPotentialSpace.toBessel U = BesselPotentialSpace.ofSchwartz f
    from WeightedBesselPotentialSpace.toBessel_ofSchwartz _,
    BesselPotentialSpace.toL2_ofSchwartz, Lp.enorm_def, weightedVelocityEnergy_eq_eLpNorm_sq]
  apply pow_le_pow_left'
  apply le_of_eq
  apply eLpNorm_congr_norm_ae
  filter_upwards [SchwartzMap.coeFn_toLp f 2 (volume : Measure V)] with v hv
  rw [hv]
  dsimp only [f]
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _)]
  simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, bracketWeight_eq,
    smul_eq_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]

theorem exists_enorm_gaussian_cancellation_le_sobolev {K : CollisionKernel 3}
    {s γ a : ℝ} {B : ℝ≥0} (hB : HasAngularTailBound K s B) (hs : s < 1)
    (hγ : γ ≤ 0) (ha₀ : -3 < a) (ha₁ : a < -(3 / 2 : ℝ)) (ha : a ≤ γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ε ≥ 0, ∀ f h : 𝓢(V, ℝ),
      ‖∫ v : V, h v ^ 2 * ∫ u : V, q u * f u *
          cancellationKernel 3 (fun r t => r ^ γ * K.ang t) ε ‖v - u‖‖ₑ ≤
        C * eLpNorm f 2 volume *
          (‖(WeightedBesselPotentialSpace.ofSchwartz (h.postcompCLM Complex.ofRealCLM) :
              WeightedBesselPotentialSpace V ℂ (-a / 2 - 3 / 4) (γ / 2) 2)‖ₑ ^ 2 +
            weightedVelocityEnergy γ h) := by
  simpa only [Real.sqrt_eq_rpow, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] using
    exists_enorm_maxwellianPower_cancellation_le_sobolev hB hs hγ ha₀ ha₁ ha
      (ρ := 1 / 4) (by norm_num)

/-- The test-side estimate of Lemma 2.11 at the paper's Sobolev order `s′`. -/
theorem exists_enorm_gaussian_cancellation_le_test_sobolev
    {K : CollisionKernel 3} {s γ s' : ℝ} {B : ℝ≥0}
    (hB : HasAngularTailBound K s B) (hs : s < 1) (hγ : γ ≤ 0)
    (hs' : 0 < s') (hs'₃ : s' < 3 / 4) (hγs' : -(3 / 2 : ℝ) ≤ γ + 2 * s') :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ε ≥ 0, ∀ f h : 𝓢(V, ℝ),
      ‖∫ v : V, h v ^ 2 * ∫ u : V, q u * f u *
          cancellationKernel 3 (fun r t => r ^ γ * K.ang t) ε ‖v - u‖‖ₑ ≤
        C * eLpNorm f 2 volume *
          ‖(WeightedBesselPotentialSpace.ofSchwartz (h.postcompCLM Complex.ofRealCLM) :
              WeightedBesselPotentialSpace V ℂ s' (γ / 2) 2)‖ₑ ^ 2 := by
  let a := -2 * s' - 3 / 2
  have ha₀ : -3 < a := by dsimp [a]; linarith
  have ha₁ : a < -(3 / 2 : ℝ) := by dsimp [a]; linarith
  have ha : a ≤ γ := by dsimp [a]; linarith
  have horder : -a / 2 - 3 / 4 = s' := by dsimp [a]; ring
  obtain ⟨C, hC, hbound⟩ :=
    exists_enorm_gaussian_cancellation_le_sobolev hB hs hγ ha₀ ha₁ ha
  refine ⟨2 * C, by finiteness, fun ε hε f h => ?_⟩
  have hestimate := hbound ε hε f h
  rw [horder] at hestimate
  refine hestimate.trans ((mul_le_mul_right (add_le_add le_rfl
    (weightedVelocityEnergy_le_sobolev hs'.le γ h)) _).trans_eq ?_)
  rw [← two_mul]
  ac_rfl

/-- In the singular range of Lemma 2.11, the auxiliary order can be chosen
strictly below both the angular order and the Hardy endpoint. -/
theorem exists_gaussian_cancellation_order {s γ : ℝ}
    (hs : 0 < s) (hγ : -3 < γ) (hγs : -(3 / 2 : ℝ) < γ + 2 * s) :
    ∃ s' : ℝ, 0 < s' ∧ s' < s ∧ s' < 3 / 4 ∧ -(3 / 2 : ℝ) < γ + 2 * s' := by
  have hl : max 0 (-(3 / 4 : ℝ) - γ / 2) < min s (3 / 4) := by
    exact max_lt (lt_min hs (by norm_num)) (lt_min (by linarith) (by linarith))
  obtain ⟨s', hleft, hright⟩ := exists_between hl
  refine ⟨s', (le_max_left _ _).trans_lt hleft, hright.trans_le (min_le_left _ _),
    hright.trans_le (min_le_right _ _), ?_⟩
  have horder := (le_max_right (0 : ℝ) (-(3 / 4 : ℝ) - γ / 2)).trans_lt hleft
  linarith

/-- The cancellation term of the diagonal perturbation estimate is
uniformly controlled by the non-isotropic test energy. -/
theorem exists_enorm_gaussian_cancellation_le_nonIsotropicEnergy
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ε ≥ 0, ∀ f h : 𝓢(V, ℝ),
      ‖∫ v : V, h v ^ 2 * ∫ u : V, q u * f u *
          cancellationKernel 3 (fun r t => r ^ γ * K.ang t) ε ‖v - u‖‖ₑ ≤
        C * eLpNorm f 2 volume * nonIsotropicEnergy K h := by
  obtain ⟨B, hB⟩ := hK.exists_angular_tail_bound
  obtain ⟨b, hb, hasymp⟩ := hK.grazing_asymptotic
  obtain ⟨D, hD, henergy⟩ := exists_weightedSobolev_add_velocityEnergy_le_nonIsotropicEnergy
    K hK.s_pos hK.s_lt_one hK.neg_three_lt_gamma hb hK.forward_supported
    hK.measurable_angular hK.angular_mass_finite hK.kinetic_power hasymp
  by_cases hγ : -(3 / 2 : ℝ) < γ
  · obtain ⟨A, hA, hbound⟩ := exists_enorm_gaussian_cancellation_le_l2 hB hK.s_lt_one hγ
    refine ⟨A * D, ENNReal.mul_ne_top hA hD, fun ε hε f h => ?_⟩
    have hW : weightedVelocityEnergy γ h ≤ D * nonIsotropicEnergy K h :=
      (lintegral_mono fun v => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (bracket_rpow_mono (by linarith [hK.s_pos] : γ ≤ γ + 2 * s)) (sq_nonneg (h v))))
        |>.trans (le_add_self.trans (henergy h))
    exact (hbound ε hε f.continuous.measurable h.continuous.measurable).trans
      ((mul_le_mul_right hW _).trans_eq (by ac_rfl))
  · obtain ⟨s', hs', hss', hs'₃, hγs'⟩ :=
      exists_gaussian_cancellation_order hK.s_pos hK.neg_three_lt_gamma hβ
    obtain ⟨A, hA, hbound⟩ := exists_enorm_gaussian_cancellation_le_test_sobolev hB hK.s_lt_one
      (by linarith) hs' hs'₃ hγs'.le
    refine ⟨A * D, ENNReal.mul_ne_top hA hD, fun ε hε f h => ?_⟩
    let H := h.postcompCLM Complex.ofRealCLM
    have hSob :
        ‖(WeightedBesselPotentialSpace.ofSchwartz H :
          WeightedBesselPotentialSpace V ℂ s' (γ / 2) 2)‖ₑ ≤
        ‖(WeightedBesselPotentialSpace.ofSchwartz H :
          WeightedBesselPotentialSpace V ℂ s (γ / 2) 2)‖ₑ := by
      rw [WeightedBesselPotentialSpace.enorm_def, WeightedBesselPotentialSpace.enorm_def,
        WeightedBesselPotentialSpace.toBessel_ofSchwartz,
        WeightedBesselPotentialSpace.toBessel_ofSchwartz]
      apply BesselPotentialSpace.enorm_le_enorm_of_le hss'.le
      simp only [BesselPotentialSpace.toDistribution_ofSchwartz]
    exact (hbound ε hε f h).trans
      ((mul_le_mul_right ((pow_le_pow_left' hSob 2).trans
        (le_self_add.trans (henergy h))) _).trans_eq (by ac_rfl))

/-- A Gaussian convolution with a relative power uses a centered Hardy
estimate on the background and leaves the shifted kinetic weight. -/
theorem exists_lintegral_gaussian_relativePower_mul_le_sobolev
    {γ σ ρ : ℝ} (hσ : 0 < σ) (hσ' : σ < 3 / 2) (hγ : -(3 / 2 : ℝ) < γ + σ)
    (hρ : 0 < ρ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (f : 𝓢(V, ℝ)) (v : V),
      (∫⁻ u : V, ENNReal.ofReal (‖u - v‖ ^ γ * M u ^ ρ) * ‖f u‖ₑ) ≤
        A * ‖(BesselPotentialSpace.ofSchwartz (f.postcompCLM Complex.ofRealCLM) :
          BesselPotentialSpace V ℂ σ 2)‖ₑ * ENNReal.ofReal (bracket v ^ (γ + σ)) := by
  let β := γ + σ
  obtain ⟨B', hB', hb⟩ := exists_lintegral_norm_sub_rpow_mul_maxwellianPower_le
    (2 * β) (2 * ρ) (by dsimp only [β]; linarith) (by positivity)
  obtain ⟨D, hD, hd⟩ := exists_lintegral_relative_rpow_schwartz_le_bessel hσ hσ'
  let S := B' ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ)
  refine ⟨S, by dsimp only [S]; finiteness, fun f v => ?_⟩
  let N := ‖(BesselPotentialSpace.ofSchwartz (f.postcompCLM Complex.ofRealCLM) :
    BesselPotentialSpace V ℂ σ 2)‖ₑ
  let F (u : V) := ENNReal.ofReal (‖u - v‖ ^ β * M u ^ ρ)
  let G (u : V) := ‖u - v‖ₑ ^ (-σ) * ‖f u‖ₑ
  have hF : Measurable F :=
    (((continuous_id.sub continuous_const).norm.measurable.pow_const _).mul
      (continuous_maxwellian.measurable.pow_const ρ)).ennreal_ofReal
  have hG : Measurable G :=
    ((measurable_id.sub measurable_const).enorm.pow_const _).mul f.continuous.measurable.enorm
  have he : (∫⁻ u : V, ENNReal.ofReal (‖u - v‖ ^ γ * M u ^ ρ) * ‖f u‖ₑ) =
      ∫⁻ u : V, F u * G u := by
    apply lintegral_congr_ae
    filter_upwards [Measure.ae_ne volume v] with u hu
    have hpos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
    change _ = F u * G u
    dsimp only [F, G]
    have hpow : ‖u - v‖ₑ ^ (-σ) = ENNReal.ofReal (‖u - v‖ ^ (-σ)) := by
      rw [← ofReal_norm (u - v), ENNReal.ofReal_rpow_of_pos hpos]
    rw [hpow, ← mul_assoc (ENNReal.ofReal (‖u - v‖ ^ β * M u ^ ρ)),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (stdMaxwellian_pos _).le _))]
    congr 2
    rw [mul_right_comm, ← Real.rpow_add hpos, show β + -σ = γ by dsimp only [β]; ring]
  have hf₂ (u : V) : F u ^ (2 : ℝ) = ENNReal.ofReal (‖u - v‖ ^ (2 * β) * M u ^ (2 * ρ))
    := by
    rw [ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (stdMaxwellian_pos _).le ρ)), mul_pow,
      show 2 * β = β * (2 : ℝ) by ring, Real.rpow_mul (norm_nonneg _), Real.rpow_two,
      show 2 * ρ = ρ * (2 : ℝ) by ring, Real.rpow_mul (stdMaxwellian_pos _).le, Real.rpow_two]
  have hg₂ (u : V) : G u ^ (2 : ℝ) = ‖u - v‖ₑ ^ (-(2 * σ)) * ‖f u‖ₑ ^ (2 : ℕ) :=
    by
    dsimp only [G]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, show -σ * 2 = -(2 * σ) by ring, ENNReal.rpow_ofNat]
  have hbr : ENNReal.ofReal (bracket v ^ (2 * β)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (bracket v ^ β) := by
    rw [ENNReal.ofReal_rpow_of_pos (bracket_rpow_pos v _), ← Real.rpow_mul (bracket_pos v).le]
    congr 2
    ring
  rw [he]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hF.aemeasurable hG.aemeasurable).trans ?_
  simp_rw [hf₂, hg₂]
  refine (mul_le_mul'
    (ENNReal.rpow_le_rpow (hb v) (by norm_num : 0 ≤ (1 / 2 : ℝ)))
    (ENNReal.rpow_le_rpow (hd f v) (by norm_num : 0 ≤ (1 / 2 : ℝ)))).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)), hbr,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    ← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one]
  dsimp only [S, N]
  ac_rfl
/-- The third case of Lemma 2.11. Set `σ = 2s′` to get the paper's background
Sobolev order and the test weight `γ/2 + s′`. -/
theorem exists_enorm_maxwellianPower_cancellation_le_background_sobolev
    {K : CollisionKernel 3} {s γ σ : ℝ} {B : ℝ≥0}
    (hB : HasAngularTailBound K s B) (hs : s < 1)
    (hσ : 0 < σ) (hσ' : σ < 3 / 2) (hγ : -(3 / 2 : ℝ) < γ + σ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ ε ≥ 0, ∀ (f : 𝓢(V, ℝ)) {h : V → ℝ}, Measurable h →
      ‖∫ v : V, h v ^ 2 * ∫ u : V, M u ^ ρ * f u *
          cancellationKernel 3 (fun r t => r ^ γ * K.ang t) ε ‖v - u‖‖ₑ ≤
        C * ‖(BesselPotentialSpace.ofSchwartz (f.postcompCLM Complex.ofRealCLM) :
          BesselPotentialSpace V ℂ σ 2)‖ₑ * weightedVelocityEnergy (γ + σ) h := by
  obtain ⟨A, hA, hker⟩ := hB.exists_enorm_cancellationKernel_power_le hs γ
  obtain ⟨S, hS, hconv⟩ :=
    exists_lintegral_gaussian_relativePower_mul_le_sobolev hσ hσ' hγ hρ
  refine ⟨A * S, ENNReal.mul_ne_top hA hS, fun ε hε f h hh => ?_⟩
  simpa only [mul_assoc] using
    enorm_gaussian_cancellation_le_of_relative_power (Q := fun u => M u ^ ρ)
      f.continuous.measurable hh
      (continuous_maxwellian.measurable.pow_const ρ)
      (fun u => Real.rpow_nonneg (stdMaxwellian_pos u).le _) (hker ε hε) (hconv f)

theorem exists_enorm_gaussian_cancellation_le_background_sobolev
    {K : CollisionKernel 3} {s γ σ : ℝ} {B : ℝ≥0}
    (hB : HasAngularTailBound K s B) (hs : s < 1)
    (hσ : 0 < σ) (hσ' : σ < 3 / 2) (hγ : -(3 / 2 : ℝ) < γ + σ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ ε ≥ 0, ∀ (f : 𝓢(V, ℝ)) {h : V → ℝ}, Measurable h →
      ‖∫ v : V, h v ^ 2 * ∫ u : V, q u * f u *
          cancellationKernel 3 (fun r t => r ^ γ * K.ang t) ε ‖v - u‖‖ₑ ≤
        C * ‖(BesselPotentialSpace.ofSchwartz (f.postcompCLM Complex.ofRealCLM) :
          BesselPotentialSpace V ℂ σ 2)‖ₑ * weightedVelocityEnergy (γ + σ) h := by
  simpa only [Real.sqrt_eq_rpow] using
    exists_enorm_maxwellianPower_cancellation_le_background_sobolev hB hs hσ hσ' hγ
      (ρ := 1 / 2) (by norm_num)

end KineticTheory.Boltzmann.AMUXY.ARMA
