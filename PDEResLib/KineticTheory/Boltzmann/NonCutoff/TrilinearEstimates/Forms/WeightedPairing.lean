import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.CollisionForm
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.TestKineticProfiles
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.TrilinearRange
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.SobolevUpper

/-! # The two-weight estimates of Proposition 3.4(ii) and Corollary 3.5 -/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The standard Maxwellian in dimension three. -/
local notation "M" => stdMaxwellian 3

/-- Move the regularization ratio into the kinetic factor of the collision measure. -/
private theorem AMUXY.JFA.gaussianWeightedInputEnergy_regularizedKineticRatio_eq
    {K : CollisionKernel 3} {γ : ℝ} (hk : Measurable K.kin) (hb : Measurable K.ang)
    (hkin : ∀ r > 0, K.kin r = r ^ γ) {f g : V → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    gaussianWeightedInputEnergy K (regularizedKineticRatio γ) f g =
      gaussianWeightedInputEnergy (K.regularizedPower γ) 1 f g := by
  let R := K.regularizedPower γ
  let F (x : Z) := Real.sqrt (M x.1.2) * perturbationInputDifference f g (collisionPair x) ^ 2
  let w (x : Z) := regularizedKineticRatio γ ‖x.1.1 - x.1.2‖
  have hΔ : Measurable (fun x : Z => perturbationInputDifference f g (collisionPair x)) := by
    unfold perturbationInputDifference collisionPair
    fun_prop
  have hM : Measurable (fun x : Z => Real.sqrt (M x.1.2)) :=
    (continuous_maxwellian.measurable.comp measurable_fst.snd).sqrt
  have hF : Measurable F := hM.mul (hΔ.pow_const 2)
  have hdist : Measurable (fun x : Z => ‖x.1.1 - x.1.2‖) :=
    (measurable_fst.fst.sub measurable_fst.snd).norm
  have hw : Measurable w := (measurable_regularizedKineticRatio γ).comp hdist
  have hR : Measurable R.kin := by
    change Measurable (fun r : ℝ => (1 + r ^ 2) ^ (γ / 2))
    fun_prop
  have hB (J : CollisionKernel 3) (hJ : Measurable J.kin) (hJa : Measurable J.ang) :
      Measurable (fun x : Z => ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2)) :=
    (J.measurable_B_comp hJ hJa (by fun_prop) (by fun_prop)).ennreal_ofReal
  have he (x : Z) : regularizedKineticRatio γ ‖x.1.1 - x.1.2‖ *
      Real.sqrt (M x.1.2) * perturbationInputDifference f g (collisionPair x) ^ 2 =
        w x * F x := by dsimp only [w, F]; ring
  unfold gaussianWeightedInputEnergy
  simp only [Pi.one_apply, one_mul, he]
  unfold CollisionKernel.collisionMeasure
  have hWF : Measurable (fun x : Z => ENNReal.ofReal (w x * F x)) :=
    (hw.mul hF).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ (hB K hk hb) hWF,
    lintegral_withDensity_eq_lintegral_mul _ (hB R hR hb) hF.ennreal_ofReal]
  apply lintegral_congr
  intro x
  let r := ‖x.1.1 - x.1.2‖
  have hw₀ : 0 ≤ w x := (regularizedKineticRatio_pos γ _).le
  change ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2) * ENNReal.ofReal (w x * F x) =
      ENNReal.ofReal (R.B (x.1.1 - x.1.2) x.2) * ENNReal.ofReal (F x)
  by_cases hr : 0 < r
  · rw [ENNReal.ofReal_mul hw₀, ← mul_assoc, ← ENNReal.ofReal_mul (K.B_nonneg _ _)]
    congr 2
    unfold CollisionKernel.B
    change K.kin r * _ * regularizedKineticRatio γ r = R.kin r * _
    rw [mul_right_comm, hkin r hr, (kineticPower_mul_regularizedKineticRatio γ hr).1]
    rfl
  · have hv : x.1.1 = x.1.2 := sub_eq_zero.mp
      (norm_eq_zero.mp ((le_of_not_gt hr).antisymm (norm_nonneg _)))
    simp [F, perturbationInputDifference, collisionPair, postVel, postVelStar, hv,
      ← two_smul ℝ, smul_smul]

/-- Apply Cauchy–Schwarz to the input and test energies and split the two weighted terms. -/
private theorem AMUXY.JFA.two_weight_pairing_bound (K : CollisionKernel 3) (hkm : Measurable K.kin)
    (hb : Measurable K.ang) {w : ℝ → ℝ} (hw : Measurable w) (hw₀ : ∀ r ≥ 0, 0 < w r)
    {J : CollisionKernel 3} {β : ℝ} {D₁ D₂ : ℝ≥0∞} {f g h : V → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hI : gaussianWeightedInputEnergy K w f g ≤
      D₁ * (weightedVelocityEnergy β f * nonIsotropicEnergy J g +
        weightedVelocityEnergy β g * nonIsotropicEnergy J f))
    (hT : gaussianWeightedTestEnergy K w h ≤ D₂ * nonIsotropicEnergy J h) :
    ‖symmetricPerturbationPairing K f g h‖ₑ ≤
      ENNReal.ofReal (1 / 2) * (2 * D₁) ^ (1 / 2 : ℝ) * D₂ ^ (1 / 2 : ℝ) *
        (eLpNorm (fun v => bracket v ^ (β / 2) * f v) 2 volume *
          (nonIsotropicEnergy J g) ^ (1 / 2 : ℝ) +
         eLpNorm (fun v => bracket v ^ (β / 2) * g v) 2 volume *
          (nonIsotropicEnergy J f) ^ (1 / 2 : ℝ)) * (nonIsotropicEnergy J h) ^ (1 / 2 : ℝ) := by
  let p : ℝ := 1 / 2
  have hp : 0 ≤ p := by norm_num [p]
  have hLp (u : V → ℝ) (hu : Measurable u) :
      (weightedVelocityEnergy β u) ^ p =
        eLpNorm (fun v => bracket v ^ (β / 2) * u v) 2 volume := by
    rw [eLpNorm_two_bracket_mul_eq_of_aestronglyMeasurable (β / 2) hu.aestronglyMeasurable]
    simp only [weightedVelocityEnergy, p, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hI' := ENNReal.rpow_le_rpow (mul_le_mul_right hI 2) hp
  have hT' := ENNReal.rpow_le_rpow hT hp
  refine (enorm_symmetricPerturbationPairing_le_gaussianWeighted K hkm hb hw hw₀ hf hg hh).trans
    ((mul_le_mul_right (mul_le_mul' hI' hT') _).trans ?_)
  rw [← mul_assoc 2]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hp]
  have hs := ENNReal.rpow_add_le_add_rpow (weightedVelocityEnergy β f * nonIsotropicEnergy J g)
    (weightedVelocityEnergy β g * nonIsotropicEnergy J f) hp (by norm_num [p])
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hp, hLp f hf, hLp g hg] at hs
  let A := ENNReal.ofReal (1 / 2) * (2 * D₁) ^ p * D₂ ^ p
  calc
    _ = A * (weightedVelocityEnergy β f * nonIsotropicEnergy J g +
        weightedVelocityEnergy β g * nonIsotropicEnergy J f) ^ p *
        (nonIsotropicEnergy J h) ^ p := by
      dsimp only [A]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
      ac_rfl
    _ ≤ _ := mul_le_mul_left (mul_le_mul_right hs A) ((nonIsotropicEnergy J h) ^ p)

/-- Corollary 3.5. The regularized collision kernel uses only the two
weighted input terms when `γ ≥ -3s`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_symmetricPairing_regularized_le_weighted
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hγ : -3 * s ≤ γ) :
    let N (f : V → ℝ) := eLpNorm (fun v => bracket v ^ (s + γ / 2) * f v) 2 volume
    let J (f : V → ℝ) := (nonIsotropicEnergy K f) ^ (1 / 2 : ℝ)
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g h : S,
      ‖symmetricPerturbationPairing (K.regularizedPower γ) f g h‖ₑ ≤
        C * (N f * J g + N g * J f) * J h := by
  obtain ⟨J, hJ, hkm, hkin, he, hAng⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨b, hb, hAsymp⟩ := hJ.grazing_asymptotic
  obtain ⟨A, hA, hI⟩ :=
    exists_lintegral_regularizedPower_maxwellian_mul_perturbationInputDifference_sq_le_weighted
      J hJ.s_pos hJ.s_lt_one hJ.neg_three_lt_gamma hb hJ.forward_supported hJ.measurable_angular
      hJ.angular_mass_finite hkm hkin hAsymp (τ := 1 / 2) (by norm_num) hγ
  obtain ⟨B, hB, hT⟩ := hK.exists_gaussianWeightedTestEnergy_regularizedPower_le
  let R := K.regularizedPower γ
  have hRm : Measurable R.kin := by
    change Measurable (fun r : ℝ => (1 + r ^ 2) ^ (γ / 2))
    fun_prop
  refine ⟨ENNReal.ofReal (1 / 2) * (2 * A) ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by finiteness)))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB), fun f g h => ?_⟩
  have hR' : J.regularizedPower γ = R := by
    unfold R CollisionKernel.regularizedPower
    simp only [hAng]
  have h := two_weight_pairing_bound R hRm hK.measurable_angular
    (w := 1) measurable_const (fun _ _ => zero_lt_one)
    f.continuous.measurable g.continuous.measurable h.continuous.measurable
    (by simpa only [gaussianWeightedInputEnergy, Pi.one_apply, one_mul, Real.sqrt_eq_rpow,
      nonIsotropicEnergy, he, hR', weightedVelocityEnergy] using hI f g) (hT h)
  simpa only [R, show (γ + 2 * s) / 2 = s + γ / 2 by ring] using h

/-- Proposition 3.4(ii) on the Schwartz core, with the same collision form
as Theorem 1.2. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_collisionForm_le_weighted_of_gamma_gt_neg_three_halves
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : -(3 / 2 : ℝ) < γ) (hγ' : -3 * s ≤ γ) :
    let N (f : V → ℝ) := eLpNorm (fun v => bracket v ^ (s + γ / 2) * f v) 2 volume
    let J (f : V → ℝ) := (nonIsotropicEnergy K f) ^ (1 / 2 : ℝ)
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g h : S,
      ‖collisionForm K f g h‖ₑ ≤ C * (N f * J g + N g * J f) * J h := by
  obtain ⟨J, hJ, hkm, hkin, he, hAng⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨b, hb, hAsymp⟩ := hJ.grazing_asymptotic
  obtain ⟨A, hA, hI⟩ :=
    exists_lintegral_regularizedPower_maxwellian_mul_perturbationInputDifference_sq_le_weighted
      J hJ.s_pos hJ.s_lt_one hJ.neg_three_lt_gamma hb hJ.forward_supported hJ.measurable_angular
      hJ.angular_mass_finite hkm hkin hAsymp (τ := 1 / 2) (by norm_num) hγ'
  obtain ⟨B, hB, hT⟩ := hJ.exists_gaussianWeightedTestEnergy_redistributed_le (by linarith)
  obtain ⟨D, hD, hE⟩ := hJ.exists_schwartz_energy_le_weightedSobolev
  refine ⟨ENNReal.ofReal (1 / 2) * (2 * A) ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by finiteness)))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB), fun f g h => ?_⟩
  have hhE : nonIsotropicEnergy J h ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hE h)
  have hbnd := two_weight_pairing_bound J hkm hJ.measurable_angular
    (measurable_regularizedKineticRatio γ) (fun _ _ => regularizedKineticRatio_pos _ _)
    f.continuous.measurable g.continuous.measurable h.continuous.measurable
    (by rw [gaussianWeightedInputEnergy_regularizedKineticRatio_eq hkm hJ.measurable_angular
          hJ.kinetic_power f.continuous.measurable g.continuous.measurable]
        simpa only [gaussianWeightedInputEnergy, Pi.one_apply, one_mul, Real.sqrt_eq_rpow,
          weightedVelocityEnergy] using hI f g) (hT h.continuous.measurable hhE)
  rw [hK.collisionForm_eq_symmetricPairing]
  simpa only [symmetricPerturbationPairing, nonIsotropicEnergy, ← he,
    show (γ + 2 * s) / 2 = s + γ / 2 by ring] using hbnd

end KineticTheory.Boltzmann
