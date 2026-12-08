import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.TrilinearRange
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightedEnergy

/-! # The test-side kinetic factors of Proposition 3.4 and Corollary 3.5 -/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1
/-- The standard Maxwellian in dimension three. -/
local notation "M" => stdMaxwellian 3
/-- The square root of the standard Maxwellian. -/
local notation "q" => fun v : V => Real.sqrt (M v)
/-- The fourth root of the standard Maxwellian. -/
local notation "q₄" => fun v : V => Real.sqrt (Real.sqrt (M v))

/-- Replace the kinetic factor by a pure power while preserving the angular kernel. -/
private def AMUXY.JFA.purePower (K : CollisionKernel 3) (p : ℝ) : CollisionKernel 3 :=
  { K with kin := fun r => |r| ^ p, kin_nonneg := fun _ => Real.rpow_nonneg (abs_nonneg _) _ }

/-- A pure power of a nonnegative relative speed needs no absolute value. -/
private theorem AMUXY.JFA.purePower_kin {K : CollisionKernel 3} {p r : ℝ} (hr : 0 ≤ r) :
    (purePower K p).kin r = r ^ p := by
  simp only [purePower, abs_of_nonneg hr]

/-- A pointwise bound by two powers yields domination by the corresponding collision measures. -/
private theorem AMUXY.JFA.collisionMeasure_le_add_of_kin {K R : CollisionKernel 3} {a b A : ℝ}
    (hb : Measurable K.ang) (hAng : R.ang = K.ang) (hA : 0 ≤ A)
    (hkin : ∀ r > 0, R.kin r ≤ A * (r ^ a + r ^ b)) :
    R.collisionMeasure ≤ ENNReal.ofReal A • ((purePower K a).collisionMeasure +
      (purePower K b).collisionMeasure) := by
  let P := purePower K a
  let Q := purePower K b
  let μ := ((volume : Measure V).prod (volume : Measure V)).prod (sphereMeasure 3)
  let dens (J : CollisionKernel 3) (x : Z) := ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2)
  have hP : Measurable (dens P) :=
    (P.measurable_B_comp (continuous_abs.measurable.pow_const a) hb
      (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hQ : Measurable (dens Q) :=
    (Q.measurable_B_comp (continuous_abs.measurable.pow_const b) hb
      (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hd : MeasurableSet {p : V × V | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hpd : ∀ᵐ p : V × V ∂(volume.prod volume), p.1 ≠ p.2 := by
    rw [Measure.ae_prod_iff_ae_ae hd]
    exact ae_of_all _ fun v => ((volume : Measure V).ae_ne v).mono fun _ h => h.symm
  change μ.withDensity (dens R) ≤ ENNReal.ofReal A •
    (μ.withDensity (dens P) + μ.withDensity (dens Q))
  rw [← withDensity_add_left hP, ← withDensity_smul _ (hP.add hQ)]
  apply withDensity_mono
  filter_upwards [Measure.ae_prod_iff_ae_ae (hd.preimage measurable_fst) |>.mpr
    (hpd.mono fun p hp => ae_of_all (sphereMeasure 3) fun _ => hp)] with x hx
  let z := x.1.1 - x.1.2
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  let t := K.ang (inner ℝ z (x.2 : V) / r)
  have ht : 0 ≤ t := K.ang_nonneg _
  have he : dens R x = ENNReal.ofReal (R.kin r * t) := by
    simp only [dens, CollisionKernel.B, hAng, r, t, z]
  rw [he]
  change ENNReal.ofReal (R.kin r * t) ≤ ENNReal.ofReal A *
    (ENNReal.ofReal (P.kin r * t) + ENNReal.ofReal (Q.kin r * t))
  rw [purePower_kin hr.le, purePower_kin hr.le,
    ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hr.le _) ht)
      (mul_nonneg (Real.rpow_nonneg hr.le _) ht), ← ENNReal.ofReal_mul hA]
  exact ENNReal.ofReal_le_ofReal (by
    simpa only [add_mul, mul_assoc] using mul_le_mul_of_nonneg_right (hkin r hr) ht)

/-- Control the quarter-Maxwellian increment for a kinetic factor dominated by two powers. -/
private theorem NonCutoff.IsPowerLawNonCutoff.exists_quarterDifferenceEnergy_le_of_kin
    {K R : CollisionKernel 3} {s γ a b A : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hAng : R.ang = K.ang) (ha : -3 < a + 2 * s) (hb : -3 < b + 2 * s)
    (haγ : a ≤ γ) (hbγ : b ≤ γ) (hA : 0 ≤ A)
    (hkin : ∀ r > 0, R.kin r ≤ A * (r ^ a + r ^ b)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {g : V → ℝ}, Measurable g →
      (∫⁻ x : Z, ENNReal.ofReal (g x.1.2 ^ 2 *
        (q₄ (postVel x.1.1 x.1.2 x.2) - q₄ x.1.1) ^ 2) ∂(R.collisionMeasure)) ≤
        D * nonIsotropicEnergy K g := by
  obtain ⟨B, hB⟩ := hK.exists_angular_tail_bound
  obtain ⟨W, hW, hweight⟩ := hK.exists_weightedVelocityEnergy_le
  have hJ (p : ℝ) : HasAngularTailBound (purePower K p) s B :=
    ⟨hB.measurable_ang, hB.lintegral_Ioc_le⟩
  have hbound (p : ℝ) (hp : -3 < p + 2 * s) (hpγ : p ≤ γ) :
      ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ {g : V → ℝ}, Measurable g →
        (∫⁻ x : Z, ENNReal.ofReal (g x.1.2 ^ 2 *
          (q₄ (postVel x.1.1 x.1.2 x.2) - q₄ x.1.1) ^ 2)
            ∂(purePower K p).collisionMeasure) ≤ L * nonIsotropicEnergy K g := by
    obtain ⟨L, hL, he⟩ := (hJ p).exists_lintegral_maxwellianPowerDifferenceEnergy_le
      hK.forward_supported (by decide) hK.s_pos.le hK.s_lt_one (by exact_mod_cast hp)
      (fun _ hr => purePower_kin hr)
      (a := 1 / 4) (by norm_num)
    have hpow (v : V) : q₄ v = M v ^ (1 / 4 : ℝ) := by
      simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul (stdMaxwellian_pos v).le]
      congr 1
      norm_num
    refine ⟨L * W, ENNReal.mul_ne_top hL hW, fun {g} hg => ?_⟩
    simp_rw [hpow]
    refine (he g hg).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_right
    refine le_trans ?_ (hweight hg)
    apply lintegral_mono
    intro v
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (bracket_rpow_mono (by linarith)) (sq_nonneg _)
  obtain ⟨T, hT, ht⟩ := hbound a ha haγ
  obtain ⟨U, hU, hu⟩ := hbound b hb hbγ
  refine ⟨ENNReal.ofReal A * (T + U), by finiteness, fun {g} hg => ?_⟩
  refine (lintegral_mono' (collisionMeasure_le_add_of_kin hK.measurable_angular hAng hA hkin)
    (fun _ => le_rfl)).trans ?_
  rw [lintegral_smul_measure, lintegral_add_measure, smul_eq_mul,
    mul_assoc (ENNReal.ofReal A), add_mul]
  exact mul_le_mul_right (add_le_add (ht hg) (hu hg)) _

/-- For the regularized kernel, both test differences are bounded by the
original non-isotropic energy. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_gaussianWeightedTestEnergy_regularizedPower_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : 𝓢(V, ℝ),
      gaussianWeightedTestEnergy (K.regularizedPower γ) 1 g ≤ D * nonIsotropicEnergy K g := by
  obtain ⟨J, hJ, hkm, hkin, he, hAng⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨b, hb, hasymp⟩ := hJ.grazing_asymptotic
  let R := K.regularizedPower γ
  have hRm : Measurable R.kin := by
    change Measurable (fun r : ℝ => (1 + r ^ 2) ^ (γ / 2))
    fun_prop
  obtain ⟨A, hA, hfirst⟩ :=
    exists_collisionDifferenceEnergyWith_regularized_maxwellian_rpow_le_nonIsotropicEnergy
      J hJ.s_pos hJ.s_lt_one hJ.neg_three_lt_gamma hb hJ.forward_supported hJ.measurable_angular
      hJ.angular_mass_finite hkin hasymp (ρ := 1 / 2) (by norm_num)
  have hδ : -3 < min γ 0 + 2 * s := by
    rw [← min_add_add_right]
    exact lt_min (by linarith [hK.neg_three_lt_gamma, hK.s_pos]) (by linarith [hK.s_pos])
  obtain ⟨B, hB, hsecond⟩ := hK.exists_quarterDifferenceEnergy_le_of_kin
    (R := R) (a := γ) (b := min γ 0) (A := (2 : ℝ) ^ |γ|) rfl
    (by linarith [hK.neg_three_lt_gamma, hK.s_pos])
    hδ le_rfl (min_le_left _ _) (by positivity) (fun r hr => by
      have hkR : R.kin r = bracket r ^ γ := by
        simp only [R, CollisionKernel.regularizedPower, bracket_rpow_eq, Real.norm_eq_abs, sq_abs]
      rw [hkR]
      exact bracket_real_rpow_le_two_mul_add hr γ)
  refine ⟨2 * A + 3 * B, by finiteness, fun g => ?_⟩
  refine (gaussianWeightedTestEnergy_one_le R hRm hK.measurable_angular
    g.continuous.measurable).trans ?_
  rw [add_mul, mul_assoc 2, mul_assoc 3]
  have h₁ : collisionDifferenceEnergyWith R q g ≤ A * nonIsotropicEnergy K g := by
    have heR : J.regularizedPower γ = R := by
      unfold R CollisionKernel.regularizedPower
      simp only [hAng]
    simpa only [Real.sqrt_eq_rpow, heR, nonIsotropicEnergy, he] using hfirst g
  exact add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right (hsecond g.continuous.measurable) _)

/-- Separate the regular and singular velocity powers in the redistributed test factor. -/
private theorem AMUXY.JFA.redistributedTestPower_le {K : CollisionKernel 3} (γ : ℝ)
    {r : ℝ} (hr : 0 < r) :
    (K.redistributedTestPower γ).kin r ≤
      (2 : ℝ) ^ |γ| * (r ^ γ + r ^ min (2 * γ) γ) := by
  have hP : (K.redistributedTestPower γ).kin r = r ^ (2 * γ) * bracket r ^ (-γ) := by
    simp only [CollisionKernel.redistributedTestPower, abs_of_pos hr]
  rw [hP]
  have hR : 0 ≤ r ^ γ + r ^ min (2 * γ) γ := by positivity
  by_cases hγ : 0 ≤ γ
  · have hbr : r ≤ bracket r := by
      simpa only [Real.norm_eq_abs, abs_of_pos hr] using norm_le_bracket r
    have h := Real.rpow_le_rpow_of_nonpos hr hbr (neg_nonpos.mpr hγ)
    refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hr.le _)).trans ?_
    rw [← Real.rpow_add hr, show 2 * γ + -γ = γ by ring]
    exact le_trans (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _))
      (le_mul_of_one_le_left hR (Real.one_le_rpow (by norm_num) (abs_nonneg _)))
  · have hγ' : 0 ≤ -γ := by linarith
    rw [min_eq_left (by linarith : 2 * γ ≤ γ), abs_of_nonpos (le_of_not_ge hγ)]
    by_cases h₁ : r ≤ 1
    · have h := Real.rpow_le_rpow (bracket_pos r).le
        (bracket_le_two_of_norm_le_one (by simpa [Real.norm_eq_abs, abs_of_pos hr] using h₁)) hγ'
      refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hr.le _)).trans ?_
      rw [mul_comm (r ^ (2 * γ))]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hr.le _))
        (by positivity)
    · have h := Real.rpow_le_rpow (bracket_pos r).le
        (bracket_le_two_mul_norm (show 1 ≤ ‖r‖ by
          simpa [Real.norm_eq_abs, abs_of_pos hr] using (le_of_not_ge h₁))) hγ'
      rw [Real.norm_eq_abs, abs_of_pos hr, Real.mul_rpow (by norm_num) hr.le] at h
      refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hr.le _)).trans ?_
      rw [mul_left_comm, ← Real.rpow_add hr, show 2 * γ + -γ = γ by ring]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _))
        (by positivity)

/-- The redistributed test energy is bounded in the range where its
local kinetic exponent `2γ` is integrable. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_gaussianWeightedTestEnergy_redistributed_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hγ : -3 < 2 * γ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {g : V → ℝ}, Measurable g → nonIsotropicEnergy K g ≠ ⊤ →
      gaussianWeightedTestEnergy K (regularizedKineticRatio γ) g ≤
        D * nonIsotropicEnergy K g := by
  let R := K.redistributedTestPower γ
  obtain ⟨J, hJ, hkm, hkin, he, hAng⟩ := hK.exists_kinetic_representative_eq_ang
  have hRm : Measurable R.kin := by
    change Measurable (fun r : ℝ => |r| ^ (2 * γ) * bracket r ^ (-γ))
    exact (continuous_abs.measurable.pow_const _).mul (continuous_bracket_rpow _).measurable
  obtain ⟨ε, hε, c, C, hc, hC, hang⟩ := hJ.exists_angular_power_bounds
  obtain ⟨A, hA, hcmp⟩ :=
    exists_collisionDifferenceEnergyWith_gaussian_add_weighted_comparable_of_local_bounds
      J R (ρ := 1 / 4) (by norm_num) hJ.s_pos hJ.neg_three_lt_gamma hγ
      (by simpa only [add_zero] using hJ.neg_three_lt_gamma)
      (by ring : γ + 0 = 2 * γ + -γ) hε hc hC hkm hRm hJ.measurable_angular
      hJ.forward_supported hAng.symm
      (fun r hr => by simp only [Real.rpow_zero, mul_one, hkin r hr.le])
      (fun r hr => by simp only [R, CollisionKernel.redistributedTestPower, abs_of_pos hr])
      hang (hJ.angular_mass_finite _ hε.1)
  obtain ⟨B, hB, hBg⟩ := hJ.exists_collisionDifferenceEnergyWith_maxwellianPower_le
    (ρ := 1 / 2) (by norm_num)
  obtain ⟨U, hU, hW⟩ := hJ.exists_weightedVelocityEnergy_le
  have hδ : -3 < min (2 * γ) γ + 2 * s := by
    rw [← min_add_add_right]
    exact lt_min (by linarith [hK.s_pos]) (by linarith [hK.neg_three_lt_gamma, hK.s_pos])
  obtain ⟨H, hH, hHg⟩ := hK.exists_quarterDifferenceEnergy_le_of_kin
    (R := R) (a := γ) (b := min (2 * γ) γ) (A := (2 : ℝ) ^ |γ|) rfl
    (by linarith [hK.neg_three_lt_gamma, hK.s_pos])
    hδ le_rfl (min_le_right _ _)
    (by positivity) (fun r hr => redistributedTestPower_le γ hr)
  let c₀ : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  let P : ℝ := c₀ ^ (1 / 2 : ℝ) / c₀
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hQ : q = fun v => P * collisionGaussian 3 (1 / 4) v := by
    funext v
    rw [Real.sqrt_eq_rpow, stdMaxwellian_def, Real.mul_rpow (by positivity) (Real.exp_nonneg _),
      ← Real.exp_mul, collisionGaussian, Nat.cast_ofNat]
    change c₀ ^ (1 / 2 : ℝ) * Real.exp _ = P * (c₀ * Real.exp _)
    rw [← mul_assoc, div_mul_cancel₀ _ hc₀.ne']
    congr 2
    ring
  let D := A * (B + ENNReal.ofReal P * U)
  refine ⟨2 * D + 3 * H, by dsimp only [D]; finiteness, fun {g} hg hgE => ?_⟩
  have hgE' : nonIsotropicEnergy J g ≠ ⊤ := by simpa only [nonIsotropicEnergy, he] using hgE
  have h₁ : collisionDifferenceEnergyWith R q g ≤ D * nonIsotropicEnergy J g := by
    have h := mul_le_mul_right ((le_self_add : _ ≤ _ + weightedVelocityEnergy (γ + 2 * s) g).trans
      (by simpa only [add_zero, weightedVelocityEnergy] using (hcmp g hg).2))
      (ENNReal.ofReal P)
    have hBg' : collisionDifferenceEnergyWith J q g ≤ B * nonIsotropicEnergy J g := by
      simpa only [Real.sqrt_eq_rpow] using hBg hg hgE'
    rw [hQ, collisionDifferenceEnergyWith_mul_const_background R hP]
    rw [hQ, collisionDifferenceEnergyWith_mul_const_background J hP] at hBg'
    refine h.trans ?_
    rw [← mul_assoc, mul_comm (ENNReal.ofReal P) A, mul_assoc, mul_add]
    refine (mul_le_mul_right (add_le_add hBg' (mul_le_mul_right (hW hg) _)) A).trans_eq ?_
    simp only [D, add_mul, mul_assoc]
  refine (gaussianWeightedTestEnergy_regularizedKineticRatio_le K γ
    hK.measurable_angular hK.kinetic_power hg).trans ?_
  rw [add_mul, mul_assoc 2, mul_assoc 3]
  exact add_le_add (mul_le_mul_right
    (by simpa only [collisionDifferenceEnergyWith, R, nonIsotropicEnergy, he] using h₁) _)
    (mul_le_mul_right (hHg hg) _)

end KineticTheory.Boltzmann
