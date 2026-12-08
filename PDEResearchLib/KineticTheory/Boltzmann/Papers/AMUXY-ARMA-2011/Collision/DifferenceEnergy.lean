import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Collision.RelativePower
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestComparison
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.GaussianLocalization.GaussianInputEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.GaussianIntegration
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Kernel
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.Sobolev
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.NonIsotropicSobolev

/-! # Maxwellian-weighted backgrounds in the difference energy -/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "M" => stdMaxwellian 3

theorem exists_weightedLp_maxwellian_le_weightedL2
    {ρ : ℝ} (hρ : 0 < ρ) (b n : ℝ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f : S,
      let U (v : V) := bracket v ^ b * (M v ^ ρ * f v)
      eLpNorm U 1 volume + eLpNorm U 2 volume ≤
        D * eLpNorm (fun v => bracket v ^ n * f v) 2 volume := by
  let U := SchwartzMap.smulLeftCLM ℝ (fun v : V => bracket v ^ b)
  obtain ⟨D, hD, hbound⟩ := exists_eLpNorm_maxwellianPower_mul_le (d := 3) ρ hρ (n - b)
  refine ⟨D, hD, fun f => ?_⟩
  have hU (v : V) : U f v = bracket v ^ b * f v := by
    rw [SchwartzMap.smulLeftCLM_apply_apply (by simp_rw [bracket_rpow_eq]; fun_prop),
      smul_eq_mul]
  let F := SchwartzMap.smulLeftCLM ℂ
    (stdMaxwellianPowerSchwartz 3 ρ hρ : V → ℂ) ((U f).postcompCLM Complex.ofRealCLM)
  have hF (v : V) : F v = ((bracket v ^ b * (M v ^ ρ * f v) : ℝ) : ℂ) := by
    rw [SchwartzMap.smulLeftCLM_apply_apply
      (stdMaxwellianPowerSchwartz 3 ρ hρ).hasTemperateGrowth, stdMaxwellianPowerSchwartz_apply,
      SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, smul_eq_mul, hU]
    push_cast
    ring
  have hnorm (p : ℝ≥0∞) : eLpNorm F p volume =
      eLpNorm (fun v => bracket v ^ b * (M v ^ ρ * f v)) p volume :=
    eLpNorm_congr_norm_ae (ae_of_all _ fun v => by rw [hF, Complex.norm_real])
  have hW (v : V) : bracket v ^ (n - b) * U f v = bracket v ^ n * f v := by
    rw [hU, ← mul_assoc, ← Real.rpow_add (bracket_pos _), sub_add_cancel]
  have h := hbound (U f)
  change eLpNorm F 1 volume + eLpNorm F 2 volume ≤ _ at h
  simp_rw [hW, hnorm] at h
  exact h

private theorem exists_lintegral_maxwellian_abs_le_weightedL2
    {ρ : ℝ} (hρ : 0 < ρ) (b n : ℝ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f : S,
      (∫⁻ v : V, ENNReal.ofReal (bracket v ^ b * (M v ^ ρ * |f v|))) ≤
        D * eLpNorm (fun v => bracket v ^ n * f v) 2 volume := by
  obtain ⟨D, hD, h⟩ := exists_weightedLp_maxwellian_le_weightedL2 hρ b n
  refine ⟨D, hD, fun f => ?_⟩
  have he (v : V) : ENNReal.ofReal (bracket v ^ b * (M v ^ ρ * |f v|)) =
      ‖bracket v ^ b * (M v ^ ρ * f v)‖ₑ := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (bracket_rpow_nonneg _ _),
      abs_of_nonneg (Real.rpow_nonneg (stdMaxwellian_pos _).le _)]
  simp_rw [he]
  rw [← eLpNorm_one_eq_lintegral_enorm]
  exact le_self_add.trans (h f)

/-- On the forward hemisphere a regularized relative-velocity power can be
placed at the outgoing test velocity, with a polynomial partner weight. -/
theorem bracket_relative_rpow_le_outgoing {v u σ : V}
    (hσ : ‖σ‖ = 1) (hf : 0 ≤ ⟪v - u, σ⟫) (γ : ℝ) :
    bracket (v - u) ^ γ ≤ (5 : ℝ) ^ |γ| * bracket u ^ |γ| *
      bracket (postVel v u σ) ^ γ := by
  let w := postVel v u σ
  let A := 5 * bracket u
  have hA : 0 < A := mul_pos (by norm_num) (bracket_pos _)
  have hlo := half_norm_le_norm_postVel_zero hσ hf
  have hhi := norm_postVel_zero_le (u := v - u) hσ
  rw [← postVel_sub] at hlo hhi
  change ‖v - u‖ / 2 ≤ ‖w - u‖ at hlo
  change ‖w - u‖ ≤ ‖v - u‖ at hhi
  have hbr (x y : V) (hxy : ‖x‖ ≤ 2 * ‖y‖ + 2 * ‖u‖) :
      bracket x ≤ A * bracket y := by
    have h₁ := le_mul_of_one_le_left (bracket_pos y).le (one_le_bracket u)
    have h₂ := le_mul_of_one_le_right (bracket_pos u).le (one_le_bracket y)
    have h₃ := (one_le_bracket u).trans h₂
    dsimp only [A]
    linarith [bracket_le_one_add x, norm_le_bracket y, norm_le_bracket u]
  have h₁ : bracket (v - u) ≤ A * bracket w :=
    hbr _ _ (by linarith [norm_sub_le w u])
  have h₂ : bracket w ≤ A * bracket (v - u) :=
    hbr _ _ (by linarith [norm_le_norm_sub_add w u,
      norm_nonneg (v - u), norm_nonneg u])
  have hpow : bracket (v - u) ^ γ ≤ A ^ |γ| * bracket w ^ γ := by
    rcases le_or_gt 0 γ with hg | hg
    · simpa only [Real.mul_rpow hA.le (bracket_pos w).le, abs_of_nonneg hg] using
        Real.rpow_le_rpow (bracket_pos (v - u)).le h₁ hg
    · have hdiv : bracket w / A ≤ bracket (v - u) :=
        (div_le_iff₀ hA).2 (by simpa only [mul_comm] using h₂)
      have hpow := Real.rpow_le_rpow_of_nonpos (div_pos (bracket_pos w) hA) hdiv hg.le
      rw [Real.div_rpow (bracket_pos w).le hA.le, div_eq_mul_inv,
        ← Real.rpow_neg hA.le, mul_comm] at hpow
      simpa only [abs_of_neg hg] using hpow
  simpa only [A, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) (bracket_pos u).le] using hpow

/-- The regularized-kinetic part of Lemma 2.12. The first input's
Gaussian absorbs the partner moments in transferring the test weight. -/
theorem exists_regularized_differenceEnergy_maxwellian_abs_le
    {K : CollisionKernel 3} {s γ ρ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hρ : 0 < ρ) (n : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g : S,
      collisionDifferenceEnergyWith (K.regularizedPower γ) (fun v => M v ^ ρ * |f v|) g ≤
        C * eLpNorm (fun v => bracket v ^ n * f v) 2 volume * nonIsotropicEnergy K g := by
  let T := K.regularizedPower 0
  let R := K.regularizedPower γ
  have hkT (r : ℝ) : T.kin r = 1 := by simp [T, CollisionKernel.regularizedPower]
  have hkR : Measurable R.kin := by
    change Measurable fun r : ℝ => (1 + r ^ 2) ^ (γ / 2)
    fun_prop
  have hkT' : Measurable T.kin := by
    rw [show T.kin = fun _ => 1 from funext hkT]
    exact measurable_const
  have hR (r : ℝ) (hr : 0 ≤ r) : R.kin r = T.kin r * bracket r ^ γ := by
    simp only [R, hkT, CollisionKernel.regularizedPower, one_mul, bracket_rpow_eq,
      Real.norm_eq_abs, sq_abs]
  obtain ⟨b₀, hb₀, hasymp⟩ := hK.grazing_asymptotic
  obtain ⟨B, hB, a, ha, haπ, c, hc, hlo⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto
      K hK.s_pos hb₀ hK.measurable_angular hK.angular_mass_finite hasymp
  let a' := min a (Real.pi / 2)
  have ha' : 0 < a' := lt_min ha (by positivity)
  have hT : HasAngularTailBound T s B := ⟨hB.measurable_ang, hB.lintegral_Ioc_le⟩
  obtain ⟨A, hA, hdiff⟩ :=
    hT.exists_lintegral_postVel_bracket_mul_difference_le (by decide)
      hK.s_lt_one hK.forward_supported hkT (γ / 2)
  obtain ⟨D, hD, hsq⟩ := hT.exists_collisionDifferenceEnergyWith_sq_le_nonIsotropicEnergy
    (by decide) hK.s_pos hK.s_lt_one hK.forward_supported hkT
    ha' (min_le_right _ _) hc (fun θ hθ => hlo θ ⟨hθ.1, hθ.2.trans (min_le_left _ _)⟩)
  obtain ⟨P, hP, htransfer⟩ := exists_nonIsotropicEnergy_bracket_rpow_le
    K T hK.s_pos hK.s_lt_one hK.neg_three_lt_gamma (by norm_num : -3 < (0 : ℝ)) hb₀
    hK.forward_supported hK.measurable_angular rfl hK.angular_mass_finite
    hK.kinetic_power (fun r _ => (hkT r).trans (Real.rpow_zero _).symm) hasymp
  obtain ⟨E, hE, hweight⟩ := hK.exists_weightedVelocityEnergy_le
  let L (b : ℝ) (F : V → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * F v)
  let p := 2 * |γ / 2 - 1| + 2
  obtain ⟨M₁, hM₁, hm₁⟩ := exists_lintegral_maxwellian_abs_le_weightedL2 hρ
    (2 * s + |γ|) n
  obtain ⟨M₂, hM₂, hm₂⟩ := exists_lintegral_maxwellian_abs_le_weightedL2 hρ (p + |γ|) n
  obtain ⟨M₀, hM₀, hm₀⟩ := exists_lintegral_maxwellian_abs_le_weightedL2 hρ |γ| n
  let C₀ := ENNReal.ofReal ((5 : ℝ) ^ |γ|)
  refine ⟨C₀ * 2 * (D * M₁ * P + A * E * M₂),
    by dsimp only [C₀]; finiteness, fun f g => ?_⟩
  let F (v : V) := M v ^ ρ * |f v|
  let U (v : V) := Real.sqrt (bracket v ^ |γ| * F v)
  let G := SchwartzMap.smulLeftCLM ℝ (fun v : V => bracket v ^ (γ / 2)) g
  let N := eLpNorm (fun v => bracket v ^ n * f v) 2 volume
  let X := nonIsotropicEnergy K g
  have hF₀ (v : V) : 0 ≤ F v :=
    mul_nonneg (Real.rpow_nonneg (stdMaxwellian_pos v).le _) (abs_nonneg _)
  have hFm : Measurable F := ((continuous_maxwellian.rpow_const fun v =>
    Or.inl (stdMaxwellian_pos v).ne').mul f.continuous.abs).measurable
  have hUm : Measurable U := ((continuous_bracket_rpow _).measurable.mul hFm).sqrt
  have hU (v : V) : U v ^ 2 = bracket v ^ |γ| * F v :=
    Real.sq_sqrt (mul_nonneg (bracket_rpow_nonneg _ _) (hF₀ _))
  have hG (v : V) : G v = bracket v ^ (γ / 2) * g v := by
    rw [SchwartzMap.smulLeftCLM_apply_apply (by simp_rw [bracket_rpow_eq]; fun_prop),
      smul_eq_mul]
  have hL (q : ℝ) : L q (fun v => U v ^ 2) = L (q + |γ|) F := by
    unfold L
    simp_rw [hU, ← mul_assoc, ← Real.rpow_add (bracket_pos _)]
  have hM₁' : L (2 * s) (fun v => U v ^ 2) ≤ M₁ * N := by
    simpa only [hL, L, F, N] using hm₁ f
  have hM₂' : L p (fun v => U v ^ 2) ≤ M₂ * N := by
    simpa only [hL, L, F, N] using hm₂ f
  have hiU : Integrable (fun v => U v ^ 2) := by
    refine ⟨(hUm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    let W := SchwartzMap.smulLeftCLM ℝ (fun v : V => bracket v ^ n) f
    have hw : (W : V → ℝ) = fun v => bracket v ^ n * f v := by
      funext v
      rw [SchwartzMap.smulLeftCLM_apply_apply (by simp_rw [bracket_rpow_eq]; fun_prop),
        smul_eq_mul]
    have hN : N ≠ ⊤ := by
      change eLpNorm (fun v => bracket v ^ n * f v) 2 volume ≠ ⊤
      rw [← hw]
      exact (W.memLp 2 volume).2.ne
    simp_rw [hU]
    exact (hm₀ f).trans_lt (ENNReal.mul_lt_top hM₀.lt_top hN.lt_top)
  have hiG : Integrable (fun v => G v ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using (G.memLp 2 volume).integrable_norm_pow two_ne_zero
  have hFourier : Integrable (𝓕 (fun v => (G v : ℂ))) := by
    let H := G.postcompCLM Complex.ofRealCLM
    rw [show (fun v => (G v : ℂ)) = (H : V → ℂ) from rfl, ← SchwartzMap.fourier_coe]
    exact (𝓕 H : 𝓢(V, ℂ)).integrable
  have hEG : nonIsotropicEnergy T G ≤ P * X := by
    rw [show (G : V → ℝ) = _ from funext hG]
    simpa only [sub_zero, X] using htransfer g
  have hWg : weightedVelocityEnergy γ g ≤ E * X :=
    (lintegral_mono fun v => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (bracket_rpow_mono (by linarith [hK.s_pos] : γ ≤ γ + 2 * s)) (sq_nonneg (g v))))
      |>.trans (hweight g.continuous.measurable)
  let Z := (V × V) × sphere (0 : V) 1
  let v' (x : Z) := postVel x.1.1 x.1.2 x.2
  let Δ (x : Z) := (g (v' x) - g x.1.1) ^ 2
  let Q (x : Z) := ENNReal.ofReal (F x.1.2 * Δ x)
  have hQ : Measurable Q := by
    dsimp only [Q, Δ]
    have hv' : Measurable v' := by dsimp only [v']; fun_prop
    exact ((hFm.comp measurable_fst.snd).mul
      (((g.continuous.measurable.comp hv').sub
        (g.continuous.measurable.comp measurable_fst.fst)).pow_const 2)).ennreal_ofReal
  have hForward := JFA.collisionMeasure_ae_forward T hkT' hK.measurable_angular
    hK.forward_supported
  have hnear :
      (∫⁻ x, Q x ∂ R.collisionMeasure) ≤ C₀ *
        ∫⁻ x : Z, ENNReal.ofReal (bracket (v' x) ^ γ * U x.1.2 ^ 2 * Δ x)
          ∂T.collisionMeasure := by
    rw [lintegral_collisionMeasure_eq_of_kinetic_mul hkR hkT' hK.measurable_angular
      rfl (continuous_bracket_rpow _).measurable hR hQ, ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hForward] with x hx
    have hb := bracket_relative_rpow_le_outgoing (norm_eq_of_mem_sphere x.2) hx γ
    change ENNReal.ofReal (bracket ((‖x.1.1 - x.1.2‖ : ℝ)) ^ γ) * Q x ≤ _
    have he : bracket (‖x.1.1 - x.1.2‖ : ℝ) = bracket (x.1.1 - x.1.2) := by
      simp only [bracket, Real.norm_of_nonneg (norm_nonneg _)]
    dsimp only [Q, C₀]
    rw [he, hU, ← ENNReal.ofReal_mul (bracket_rpow_nonneg _ _),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (5 : ℝ) ^ |γ|)]
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_right hb
      (mul_nonneg (hF₀ x.1.2) (sq_nonneg (g (v' x) - g x.1.1)))
    simpa only [Δ, v', mul_assoc, mul_left_comm, mul_comm] using hh
  have hstep := hdiff hUm g.continuous.measurable
  simp only [show 2 * (γ / 2) = γ by ring, ← funext hG] at hstep
  have hs' := hsq hUm hiU G.continuous G.integrable hiG hFourier
  have hD₁ := hs'.trans (mul_le_mul' (mul_le_mul_right hM₁' D) hEG)
  have hD₂ := mul_le_mul' (mul_le_mul_right hWg A) hM₂'
  change (∫⁻ x, Q x ∂ R.collisionMeasure) ≤ _
  refine (hnear.trans (mul_le_mul_right hstep C₀)).trans ?_
  refine (mul_le_mul_right (mul_le_mul_right (add_le_add hD₁ hD₂) 2) C₀).trans_eq ?_
  change C₀ * (2 * ((D * (M₁ * N) * (P * X)) + A * (E * X) * (M₂ * N))) =
    C₀ * 2 * (D * M₁ * P + A * E * M₂) * N * X
  simp only [mul_add, add_mul]
  ac_rfl

/-- The large relative-velocity region of Lemma 2.12 is controlled
by the regularized-kinetic estimate. -/
theorem exists_far_differenceEnergy_maxwellian_abs_le
    {K : CollisionKernel 3} {s γ ρ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hρ : 0 < ρ) (n : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g : S,
      (∫⁻ x : (V × V) × sphere (0 : V) 1 in {x | 1 < ‖x.1.1 - x.1.2‖},
        ENNReal.ofReal (M x.1.2 ^ ρ * |f x.1.2| *
          (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2) ∂K.collisionMeasure) ≤
        C * eLpNorm (fun v => bracket v ^ n * f v) 2 volume * nonIsotropicEnergy K g := by
  obtain ⟨D, hD, hbound⟩ := exists_regularized_differenceEnergy_maxwellian_abs_le hK hρ n
  let A : ℝ := 2 ^ |γ|
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨ENNReal.ofReal A * D, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD, fun f g => ?_⟩
  let Z := (V × V) × sphere (0 : V) 1
  let R := K.regularizedPower γ
  let J : CollisionKernel 3 :=
    { K with kin := fun r => |r| ^ γ,
             kin_nonneg := fun r => Real.rpow_nonneg (abs_nonneg r) _ }
  let Far : Set Z := {x | 1 < ‖x.1.1 - x.1.2‖}
  have hS : MeasurableSet Far := measurableSet_lt measurable_const (by fun_prop)
  let U (x : Z) := ENNReal.ofReal (M x.1.2 ^ ρ * |f x.1.2| *
    (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2)
  let W (L : CollisionKernel 3) (x : Z) := ENNReal.ofReal (L.B (x.1.1 - x.1.2) x.2)
  have hW {L : CollisionKernel 3} (hk : Measurable L.kin) (hb : Measurable L.ang) :
      Measurable (W L) :=
    (L.measurable_B_comp hk hb (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hUm : Measurable U := by
    have hM : Measurable (M : V → ℝ) := continuous_maxwellian.measurable
    unfold U postVel
    fun_prop
  have hkJ : Measurable J.kin := continuous_abs.measurable.pow_const _
  have hkR : Measurable R.kin := by
    change Measurable fun r : ℝ => (1 + r ^ 2) ^ (γ / 2)
    fun_prop
  have hJ : J.collisionMeasure = K.collisionMeasure :=
    collisionMeasure_congr_kin_of_pos
      (fun r hr => by simp only [J, abs_of_nonneg hr.le, hK.kinetic_power r hr]) rfl
  have hWJ := hW hkJ hK.measurable_angular
  have hWR := hW hkR hK.measurable_angular
  let ν : Measure Z := (volume.prod volume).prod (sphereMeasure 3)
  have hle : (∫⁻ x in Far, U x ∂K.collisionMeasure) ≤
      ENNReal.ofReal A * ∫⁻ x, U x ∂ R.collisionMeasure := by
    rw [← hJ]
    change (∫⁻ x in Far, U x ∂ν.withDensity (W J)) ≤
      ENNReal.ofReal A * ∫⁻ x, U x ∂ν.withDensity (W R)
    rw [restrict_withDensity hS, lintegral_withDensity_eq_lintegral_mul _ hWJ hUm,
      lintegral_withDensity_eq_lintegral_mul _ hWR hUm, ← lintegral_const_mul _
        (hWR.mul hUm)]
    refine (lintegral_mono_ae ?_).trans (lintegral_mono' Measure.restrict_le_self fun _ => le_rfl)
    filter_upwards [ae_restrict_mem hS] with x hx
    let r := ‖x.1.1 - x.1.2‖
    have hr : 1 < r := hx
    have hr₀ : 0 < r := zero_lt_one.trans hr
    have hbr₁ : r ≤ bracket r := by
      simpa only [Real.norm_of_nonneg hr₀.le] using norm_le_bracket r
    have hbr₂ : bracket r ≤ 2 * r := by
      simpa only [Real.norm_of_nonneg hr₀.le] using
        bracket_le_two_mul_norm (ξ := r) (by simpa [Real.norm_of_nonneg hr₀.le] using hr.le)
    have hpow : r ^ γ ≤ A * bracket r ^ γ := by
      rcases le_or_gt 0 γ with hp | hn
      · exact (Real.rpow_le_rpow hr₀.le hbr₁ hp).trans
          (le_mul_of_one_le_left (bracket_rpow_nonneg _ _)
            (Real.one_le_rpow (by norm_num) (abs_nonneg _)))
      · have hpos : 0 < bracket r / 2 := div_pos (bracket_pos r) (by norm_num)
        have hs := Real.rpow_le_rpow_of_nonpos hpos
          (show bracket r / 2 ≤ r by linarith) hn.le
        rw [Real.div_rpow (bracket_pos r).le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm] at hs
        simpa only [A, abs_of_neg hn] using hs
    have hB : J.B (x.1.1 - x.1.2) x.2 ≤ A * R.B (x.1.1 - x.1.2) x.2 := by
      change |r| ^ γ * K.ang _ ≤ A * ((1 + r ^ 2) ^ (γ / 2) * K.ang _)
      rw [abs_of_nonneg hr₀.le, ← mul_assoc]
      simpa only [bracket_rpow_eq, Real.norm_eq_abs, sq_abs] using
        mul_le_mul_of_nonneg_right hpow (K.ang_nonneg _)
    have hWle : W J x ≤ ENNReal.ofReal A * W R x := by
      rw [← ENNReal.ofReal_mul hA]
      exact ENNReal.ofReal_le_ofReal hB
    exact (mul_le_mul_left hWle _).trans_eq (by
      simp only [Pi.mul_apply, mul_assoc])
  exact hle.trans ((mul_le_mul_right (hbound f g) _).trans_eq (by ac_rfl))

/-- The local test-increment bound without an angular cutoff. The kinetic
truncation at relative speed one is kept as a restriction of the measure. -/
theorem exists_lintegral_near_testDifference_le_full
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g : S,
      (∫⁻ x : (V × V) × sphere (0 : V) 1 in {x | ‖x.1.1 - x.1.2‖ ≤ 1},
        ENNReal.ofReal (|f x.1.2| *
          (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2) ∂K.collisionMeasure) ≤
        C * (eLpNorm f 1 volume + eLpNorm f 2 volume) *
          ‖(BesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM) :
            BesselPotentialSpace V ℂ s 2)‖ₑ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := hK.exists_lintegral_near_testDifference_le hβ
  refine ⟨C, hC, fun f g => ?_⟩
  let J : CollisionKernel 3 :=
    { K with kin := fun r => if r ≤ 1 then |r| ^ γ else 0,
             kin_nonneg := fun r => by split_ifs <;> positivity }
  let R : CollisionKernel 3 :=
    { K with kin := fun r => |r| ^ γ,
             kin_nonneg := fun r => Real.rpow_nonneg (abs_nonneg r) _ }
  let Z := (V × V) × sphere (0 : V) 1
  let Near : Set Z := {x | ‖x.1.1 - x.1.2‖ ≤ 1}
  have hNear : MeasurableSet Near := measurableSet_le (by fun_prop) measurable_const
  let ν : Measure Z := (volume.prod volume).prod (sphereMeasure 3)
  have hk : Measurable J.kin :=
    Measurable.ite (measurableSet_le measurable_id measurable_const)
      (continuous_abs.measurable.pow_const _) measurable_const
  have hmeasure (ε : ℝ) :
      (J.angularTruncation ε).collisionMeasure =
        (K.angularTruncation ε).collisionMeasure.restrict Near := by
    have hRK : (R.angularTruncation ε).collisionMeasure =
        (K.angularTruncation ε).collisionMeasure :=
      collisionMeasure_congr_kin_of_pos (fun r hr => by
        simp only [R, CollisionKernel.angularTruncation, abs_of_nonneg hr.le,
          hK.kinetic_power r hr]) rfl
    rw [← hRK]
    change ν.withDensity _ = (ν.withDensity _).restrict Near
    rw [restrict_withDensity hNear, ← withDensity_indicator hNear]
    congr 1
    funext x
    by_cases hx : x ∈ Near
    · rw [indicator_of_mem hx]
      change ‖x.1.1 - x.1.2‖ ≤ 1 at hx
      simp only [J, R, CollisionKernel.angularTruncation, CollisionKernel.B, if_pos hx]
    · rw [indicator_of_notMem hx]
      change ¬ ‖x.1.1 - x.1.2‖ ≤ 1 at hx
      simp only [J, CollisionKernel.angularTruncation, CollisionKernel.B, if_neg hx,
        zero_mul, ENNReal.ofReal_zero]
  have hmeasureFull : J.collisionMeasure = K.collisionMeasure.restrict Near := by
    have hRK : R.collisionMeasure = K.collisionMeasure :=
      collisionMeasure_congr_kin_of_pos (fun r hr => by
        simp only [R, abs_of_nonneg hr.le, hK.kinetic_power r hr]) rfl
    rw [← hRK]
    change ν.withDensity _ = (ν.withDensity _).restrict Near
    rw [restrict_withDensity hNear, ← withDensity_indicator hNear]
    congr 1
    funext x
    by_cases hx : x ∈ Near
    · rw [indicator_of_mem hx]
      change ‖x.1.1 - x.1.2‖ ≤ 1 at hx
      simp only [J, R, CollisionKernel.B, if_pos hx]
    · rw [indicator_of_notMem hx]
      change ¬ ‖x.1.1 - x.1.2‖ ≤ 1 at hx
      simp only [J, CollisionKernel.B, if_neg hx, zero_mul, ENNReal.ofReal_zero]
  change (∫⁻ x in Near, ENNReal.ofReal
    (|f x.1.2| * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2) ∂K.collisionMeasure) ≤ _
  rw [← hmeasureFull]
  apply collisionDifferenceEnergyWith_le_of_angularTruncation_le J hk hK.measurable_angular
    f.continuous.abs.measurable g.continuous.measurable
  intro ε _
  unfold collisionDifferenceEnergyWith
  rw [hmeasure ε]
  exact hbound ε f g

/-- The local quadratic displacement term is bounded in unweighted L².
Two displacement powers make the local relative power square integrable. -/
theorem exists_lintegral_near_displacement_sq_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {F G : V → ℝ}, Measurable F → Measurable G →
      (∫⁻ x : (V × V) × sphere (0 : V) 1 in {x | ‖x.1.1 - x.1.2‖ ≤ 1},
        ENNReal.ofReal (|F x.1.2| * G x.1.1 ^ 2 *
          ‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) ∂K.collisionMeasure) ≤
        C * eLpNorm F 2 volume * (eLpNorm G 2 volume) ^ 2 := by
  let Sph := sphere (0 : V) 1
  let Z := (V × V) × Sph
  let ν : Measure Z := (volume.prod volume).prod (sphereMeasure 3)
  let J : CollisionKernel 3 :=
    { K with kin := fun r => |r| ^ γ,
             kin_nonneg := fun r => Real.rpow_nonneg (abs_nonneg r) _ }
  have hJK : J.collisionMeasure = K.collisionMeasure :=
    collisionMeasure_congr_kin_of_pos
      (fun r hr => by simp only [J, abs_of_nonneg hr.le, hK.kinetic_power r hr]) rfl
  have hk : Measurable J.kin := continuous_abs.measurable.pow_const _
  obtain ⟨B, hB⟩ := hK.exists_angular_tail_bound
  have hγ : -(3 / 2 : ℝ) < γ + 2 := by linarith [hK.neg_three_lt_gamma]
  obtain ⟨A, hA, hradial⟩ := exists_lintegral_local_relative_power_mul_sq_le_l2 hγ
  let D := (B : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst 3 s)
  refine ⟨D * A, by dsimp only [D]; finiteness, fun {F G} hF hG => ?_⟩
  let Near : Set Z := {x | ‖x.1.1 - x.1.2‖ ≤ 1}
  have hNear : MeasurableSet Near := measurableSet_le (by fun_prop) measurable_const
  let Q (x : Z) := ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2)
  let P (x : Z) := ENNReal.ofReal (|F x.1.2| * G x.1.1 ^ 2 *
    ‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2)
  have hQ : Measurable Q :=
    (J.measurable_B_comp hk hK.measurable_angular (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hP : Measurable P := by unfold P postVel; fun_prop
  let A₀ (x : Z) := Near.indicator (fun x => Q x * P x) x
  have hA₀ : Measurable A₀ := (hQ.mul hP).indicator hNear
  have hsection (v u : V) :
      (∫⁻ σ : Sph, A₀ ((v, u), σ) ∂sphereMeasure 3) ≤
        D * ‖F u‖ₑ * (JFA.localRadial (γ + 2) v u * ‖G v‖ₑ ^ 2) := by
    by_cases hn : ‖v - u‖ ≤ 1
    · have he (σ : Sph) :
          A₀ ((v, u), σ) =
            ENNReal.ofReal (|F u| * G v ^ 2 * ‖v - u‖ ^ γ) *
              ENNReal.ofReal (K.ang (⟪v - u, (σ : V)⟫ / ‖v - u‖) *
                ‖postVelStar (v - u) 0 σ‖ ^ 2) := by
        rw [show A₀ ((v, u), σ) = Q ((v, u), σ) * P ((v, u), σ) from
          indicator_of_mem (show ((v, u), σ) ∈ Near from hn) _]
        simp only [Q, P, J, CollisionKernel.B, abs_of_nonneg (norm_nonneg (v - u))]
        rw [postVel_sub_self_eq_neg, norm_neg]
        have hr : 0 ≤ ‖v - u‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
        rw [← ENNReal.ofReal_mul (mul_nonneg hr (K.ang_nonneg _)),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) hr)]
        congr 1
        ring
      simp_rw [he]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, JFA.localRadial,
        if_pos (by simpa only [dist_eq_norm] using hn)]
      have hAng := hB.lintegral_sphere_postVelStar_sq_le (by decide) hK.s_lt_one (v - u)
      refine (mul_le_mul_right hAng _).trans ?_
      rcases (norm_nonneg (v - u)).eq_or_lt with hz | hz
      · rw [← hz, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, ENNReal.ofReal_zero,
          mul_zero, mul_zero]
        exact zero_le
      · apply le_of_eq
        dsimp only [D]
        have hGsq : ‖G v‖ₑ ^ 2 = ENNReal.ofReal (G v ^ 2) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
        rw [← ofReal_norm (v - u), ENNReal.ofReal_rpow_of_pos hz,
          ← ofReal_norm (F u), Real.norm_eq_abs, hGsq]
        have hpow : ‖v - u‖ ^ γ * ‖v - u‖ ^ (2 : ℕ) = ‖v - u‖ ^ (γ + 2) := by
          rw [← Real.rpow_two, ← Real.rpow_add hz]
        rw [ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (sq_nonneg _)),
          ENNReal.ofReal_mul (abs_nonneg _),
          ENNReal.ofReal_mul (angularMomentConst_nonneg hK.s_lt_one)]
        have hpow' : ENNReal.ofReal (‖v - u‖ ^ γ) * ENNReal.ofReal (‖v - u‖ ^ 2) =
            ENNReal.ofReal (‖v - u‖ ^ (γ + 2)) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hz.le _), hpow]
        rw [← hpow']
        simp only [mul_assoc, mul_left_comm, mul_comm]
    · have he (σ : Sph) : A₀ ((v, u), σ) = 0 :=
        indicator_of_notMem (show ((v, u), σ) ∉ Near from hn) _
      simp_rw [he]
      rw [lintegral_zero]
      exact zero_le
  change (∫⁻ x in Near, P x ∂K.collisionMeasure) ≤ _
  rw [← hJK]
  change (∫⁻ x in Near, P x ∂ν.withDensity Q) ≤ _
  rw [restrict_withDensity hNear, lintegral_withDensity_eq_lintegral_mul _ hQ hP,
    ← lintegral_indicator hNear]
  change (∫⁻ x, A₀ x ∂ν) ≤ _
  rw [lintegral_prod _ hA₀.aemeasurable]
  rw [lintegral_prod_symm' _ hA₀.lintegral_prod_right']
  refine (lintegral_mono fun u => lintegral_mono fun v => hsection v u).trans ?_
  have he (u : V) :
      (∫⁻ v, D * ‖F u‖ₑ * (JFA.localRadial (γ + 2) v u * ‖G v‖ₑ ^ 2)) =
        D * ‖F u‖ₑ * ∫⁻ v in closedBall u 1, ‖v - u‖ₑ ^ (γ + 2) * ‖G v‖ₑ ^ 2 := by
    have hm : Measurable (fun v => JFA.localRadial (γ + 2) v u) :=
      Measurable.ite (measurableSet_le (measurable_id.dist measurable_const) measurable_const)
        ((measurable_id.sub measurable_const).enorm.pow_const _) measurable_const
    have hmG : Measurable (fun v => JFA.localRadial (γ + 2) v u * ‖G v‖ₑ ^ 2) :=
      hm.mul (hG.enorm.pow_const 2)
    exact (lintegral_const_mul _ hmG).trans
      (congrArg (fun t => D * ‖F u‖ₑ * t)
        (JFA.lintegral_localRadial_mul_eq (γ + 2) u (fun v => ‖G v‖ₑ ^ 2)))
  simp_rw [he, mul_assoc]
  rw [lintegral_const_mul' _ _ (by dsimp only [D]; finiteness)]
  exact (mul_le_mul_right (hradial hF hG) D).trans_eq (by ac_rfl)

/-- The small relative-velocity region of Lemma 2.12. The test is first
conjugated by the kinetic weight, and the weight increment costs a square
of the collision displacement. -/
theorem exists_near_differenceEnergy_maxwellian_abs_le
    {K : CollisionKernel 3} {s γ ρ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    (hρ : 0 < ρ) (n : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g : S,
      (∫⁻ x : (V × V) × sphere (0 : V) 1 in {x | ‖x.1.1 - x.1.2‖ ≤ 1},
        ENNReal.ofReal (M x.1.2 ^ ρ * |f x.1.2| *
          (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2) ∂K.collisionMeasure) ≤
        C * eLpNorm (fun v => bracket v ^ n * f v) 2 volume * nonIsotropicEnergy K g := by
  obtain ⟨A, hA, hnear⟩ := exists_lintegral_near_testDifference_le_full hK hβ
  obtain ⟨B, hB, hdisp⟩ := exists_lintegral_near_displacement_sq_le hK
  obtain ⟨b, hb, hasymp⟩ := hK.grazing_asymptotic
  obtain ⟨E, hE, hbound⟩ := exists_weightedSobolev_add_velocityEnergy_le_nonIsotropicEnergy
    K hK.s_pos hK.s_lt_one hK.neg_three_lt_gamma hb hK.forward_supported
    hK.measurable_angular hK.angular_mass_finite hK.kinetic_power hasymp
  let a := -(γ / 2)
  let p := max (2 * a) 0
  let q := max (2 * (a - 1)) 0
  let r := 2 * |a - 1| + q
  let C₁ : ℝ := 2 * 2 ^ p
  let C₂ : ℝ := 2 * (|a| * 6 ^ |a - 1|) ^ 2 * 2 ^ q
  obtain ⟨D₁, hD₁, hM₁⟩ := exists_weightedLp_maxwellian_le_weightedL2 hρ p n
  obtain ⟨D₂, hD₂, hM₂⟩ := exists_weightedLp_maxwellian_le_weightedL2 hρ r n
  refine ⟨(ENNReal.ofReal C₁ * A * D₁ + ENNReal.ofReal C₂ * B * D₂) * E,
    by finiteness, fun f g => ?_⟩
  let G := weightedSchwartzCLM (γ / 2) g
  let Mρ := stdMaxwellianPowerRealSchwartz 3 ρ hρ
  let H := SchwartzMap.smulLeftCLM ℝ (Mρ : V → ℝ) f
  let F₁ := weightedSchwartzCLM p H
  let F₂ := weightedSchwartzCLM r H
  let N := eLpNorm (fun v => bracket v ^ n * f v) 2 volume
  let X := nonIsotropicEnergy K g
  have hH (v : V) : H v = M v ^ ρ * f v := by
    rw [SchwartzMap.smulLeftCLM_apply_apply Mρ.hasTemperateGrowth, smul_eq_mul,
      stdMaxwellianPowerRealSchwartz_apply]
  have hF₁ (v : V) : F₁ v = bracket v ^ p * (M v ^ ρ * f v) := by
    rw [weightedSchwartzCLM_apply, hH]
  have hF₂ (v : V) : F₂ v = bracket v ^ r * (M v ^ ρ * f v) := by
    rw [weightedSchwartzCLM_apply, hH]
  have hF₁' : eLpNorm F₁ 1 volume + eLpNorm F₁ 2 volume ≤ D₁ * N := by
    rw [show (F₁ : V → ℝ) = _ from funext hF₁]
    exact hM₁ f
  have hF₂' : eLpNorm F₂ 2 volume ≤ D₂ * N := by
    rw [show (F₂ : V → ℝ) = _ from funext hF₂]
    exact le_add_self.trans (hM₂ f)
  let Y₁ := ‖(BesselPotentialSpace.ofSchwartz (G.postcompCLM Complex.ofRealCLM) :
    BesselPotentialSpace V ℂ s 2)‖ₑ ^ 2
  let Y₂ := (eLpNorm G 2 volume) ^ 2
  have hY₁ : Y₁ ≤ E * X := by
    have h := (le_self_add : _ ≤ _ + weightedVelocityEnergy (γ + 2 * s) g).trans (hbound g)
    unfold Y₁ G X
    rw [WeightedBesselPotentialSpace.enorm_def,
      WeightedBesselPotentialSpace.toBessel_ofSchwartz] at h
    have he : (weightedSchwartzCLM (γ / 2) g).postcompCLM Complex.ofRealCLM =
        SchwartzMap.smulLeftCLM ℂ (bracketWeight (γ / 2))
          (g.postcompCLM Complex.ofRealCLM) := by
      ext v
      rw [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, weightedSchwartzCLM_apply,
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _),
        bracketWeight_eq, smul_eq_mul, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
        Complex.ofReal_mul]
    rwa [he]
  have hY₂ : Y₂ ≤ E * X := by
    unfold Y₂ G
    rw [show (weightedSchwartzCLM (γ / 2) g : V → ℝ) =
        fun v => bracket v ^ (γ / 2) * g v from funext (weightedSchwartzCLM_apply (γ / 2) g),
      ← weightedVelocityEnergy_eq_eLpNorm_sq]
    refine (lintegral_mono fun v => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (bracket_rpow_mono (by linarith [hK.s_pos] : γ ≤ γ + 2 * s)) (sq_nonneg (g v))))
        |>.trans (le_add_self.trans (hbound g))
  let Z := (V × V) × sphere (0 : V) 1
  let Near : Set Z := {x | ‖x.1.1 - x.1.2‖ ≤ 1}
  let R : CollisionKernel 3 :=
    { K with kin := fun z => |z| ^ γ,
             kin_nonneg := fun _ => Real.rpow_nonneg (abs_nonneg _) _ }
  have hmeasure : R.collisionMeasure = K.collisionMeasure :=
    collisionMeasure_congr_kin_of_pos (fun z hz => by
      simp only [R, abs_of_nonneg hz.le, hK.kinetic_power z hz]) rfl
  have hForward := JFA.collisionMeasure_ae_forward R (continuous_abs.measurable.pow_const _)
    hK.measurable_angular hK.forward_supported
  let U₀ (x : Z) := ENNReal.ofReal (M x.1.2 ^ ρ * |f x.1.2| *
    (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2)
  let U₁ (x : Z) := ENNReal.ofReal (|F₁ x.1.2| *
    (G (postVel x.1.1 x.1.2 x.2) - G x.1.1) ^ 2)
  let U₂ (x : Z) := ENNReal.ofReal (|F₂ x.1.2| * G x.1.1 ^ 2 *
    ‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2)
  have hU₁ : Measurable U₁ := by unfold U₁ postVel; fun_prop
  have hU₂ : Measurable U₂ := by unfold U₂ postVel; fun_prop
  have hsplit : (∫⁻ x in Near, U₀ x ∂K.collisionMeasure) ≤
      ENNReal.ofReal C₁ * (∫⁻ x in Near, U₁ x ∂K.collisionMeasure) +
        ENNReal.ofReal C₂ * (∫⁻ x in Near, U₂ x ∂K.collisionMeasure) := by
    have hNear : MeasurableSet Near := measurableSet_le (by fun_prop) measurable_const
    have hadd := lintegral_add_left (μ := K.collisionMeasure.restrict Near)
      (g := fun x => ENNReal.ofReal C₂ * U₂ x) (measurable_const.mul hU₁ :
        Measurable (fun x => ENNReal.ofReal C₁ * U₁ x))
    simp only [Pi.mul_apply] at hadd
    rw [← lintegral_const_mul _ hU₁, ← lintegral_const_mul _ hU₂, ← hadd, ← hmeasure]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hForward, ae_restrict_mem hNear] with x hx hN
    let v := x.1.1
    let u := x.1.2
    let w := postVel v u x.2
    have hrel : ‖v - u‖ ≤ 1 := hN
    have hrel' : ‖w - u‖ ≤ 1 := by
      have hn := norm_postVel_zero_le (u := v - u) (norm_eq_of_mem_sphere x.2)
      rw [← postVel_sub] at hn
      exact hn.trans hrel
    have hnearPow (z : V) (hz : ‖z - u‖ ≤ 1) (b : ℝ) :
        bracket z ^ b ≤ 2 ^ max b 0 * bracket u ^ max b 0 := by
      have hbr := bracket_le_add_norm_sub z u
      refine (bracket_rpow_mono (ξ := z) (le_max_left b 0)).trans ?_
      rw [← Real.mul_rpow (by norm_num) (bracket_pos u).le]
      exact Real.rpow_le_rpow (bracket_pos z).le
        (by linarith [one_le_bracket u]) (le_max_right _ _)
    have h₁ : (bracket w ^ a) ^ 2 ≤ 2 ^ p * bracket u ^ p := by
      rw [← Real.rpow_two (bracket w ^ a), ← Real.rpow_mul (bracket_pos w).le]
      simpa only [mul_comm a] using hnearPow w hrel' (2 * a)
    have h₂ : (bracket w ^ a - bracket v ^ a) ^ 2 ≤
        ((|a| * 6 ^ |a - 1|) ^ 2 * 2 ^ q) * bracket u ^ r * ‖w - v‖ ^ 2 := by
      have h := abs_bracket_rpow_postVel_sub_le (norm_eq_of_mem_sphere x.2) hx a
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hsq
      simp only [mul_pow] at hsq
      rw [← Real.rpow_two (bracket u ^ |a - 1|),
        ← Real.rpow_mul (bracket_pos u).le, ← Real.rpow_two (bracket v ^ (a - 1)),
        ← Real.rpow_mul (bracket_pos v).le] at hsq
      have hcoeff : 0 ≤ (|a| * 6 ^ |a - 1|) ^ 2 * bracket u ^ (|a - 1| * 2) :=
        mul_nonneg (sq_nonneg _) (bracket_rpow_nonneg _ _)
      have hsq' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hnearPow v hrel (2 * (a - 1))) hcoeff) (sq_nonneg ‖w - v‖)
      have hpow : bracket u ^ (|a - 1| * 2) * bracket u ^ q = bracket u ^ r := by
        rw [← Real.rpow_add (bracket_pos _)]
        congr 1
        dsimp only [r]
        ring
      refine hsq.trans ?_
      calc
        _ = (|a| * 6 ^ |a - 1|) ^ 2 * bracket u ^ (|a - 1| * 2) *
            bracket v ^ (2 * (a - 1)) * ‖w - v‖ ^ 2 := by
              rw [mul_comm (2 : ℝ) (a - 1), mul_pow]
        _ ≤ _ := hsq'.trans_eq (by rw [← hpow]; ring)
    have hinv (z : V) : bracket z ^ a * G z = g z := by
      rw [weightedSchwartzCLM_apply, ← mul_assoc, ← Real.rpow_add (bracket_pos _),
        show a + γ / 2 = 0 by simp [a], Real.rpow_zero, one_mul]
    have hd : g w - g v =
        bracket w ^ a * (G w - G v) + (bracket w ^ a - bracket v ^ a) * G v := by
      rw [← hinv w, ← hinv v]
      ring
    have hgSq : (g w - g v) ^ 2 ≤
        C₁ * bracket u ^ p * (G w - G v) ^ 2 +
        C₂ * bracket u ^ r * (G v ^ 2 * ‖w - v‖ ^ 2) := by
      rw [hd]
      have hhalf (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
        nlinarith [sq_nonneg (x - y)]
      refine (hhalf _ _).trans ?_
      rw [mul_pow, mul_pow]
      refine (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
        (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))) (show (0 : ℝ) ≤ 2 by norm_num)).trans_eq ?_
      dsimp only [C₁, C₂]
      ring
    let F₀ := M u ^ ρ * |f u|
    have hF₀ : 0 ≤ F₀ := mul_nonneg
      (Real.rpow_nonneg (stdMaxwellian_pos u).le _) (abs_nonneg _)
    have hAbs₁ : |F₁ u| = bracket u ^ p * F₀ := by
      rw [hF₁, abs_mul, abs_mul, abs_of_nonneg (bracket_rpow_nonneg _ _),
        abs_of_nonneg (Real.rpow_nonneg (stdMaxwellian_pos u).le _)]
    have hAbs₂ : |F₂ u| = bracket u ^ r * F₀ := by
      rw [hF₂, abs_mul, abs_mul, abs_of_nonneg (bracket_rpow_nonneg _ _),
        abs_of_nonneg (Real.rpow_nonneg (stdMaxwellian_pos u).le _)]
    have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
    have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
    change ENNReal.ofReal (F₀ * (g w - g v) ^ 2) ≤
      ENNReal.ofReal C₁ * ENNReal.ofReal (|F₁ u| * (G w - G v) ^ 2) +
        ENNReal.ofReal C₂ * ENNReal.ofReal (|F₂ u| * G v ^ 2 * ‖w - v‖ ^ 2)
    rw [← ENNReal.ofReal_mul hC₁, ← ENNReal.ofReal_mul hC₂, ← ENNReal.ofReal_add
      (mul_nonneg hC₁ (mul_nonneg (abs_nonneg (F₁ u)) (sq_nonneg (G w - G v))))
      (mul_nonneg hC₂ (mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))
        (sq_nonneg _))), hAbs₁, hAbs₂]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left hgSq hF₀).trans_eq ?_
    ring
  refine hsplit.trans ?_
  have hTerm₁ := (hnear F₁ G).trans
    (mul_le_mul' (mul_le_mul_right hF₁' A) hY₁)
  have hTerm₂ := (hdisp F₂.continuous.measurable G.continuous.measurable).trans
    (mul_le_mul' (mul_le_mul_right hF₂' B) hY₂)
  refine (add_le_add (mul_le_mul_right hTerm₁ _) (mul_le_mul_right hTerm₂ _)).trans_eq ?_
  change ENNReal.ofReal C₁ * (A * (D₁ * N) * (E * X)) +
      ENNReal.ofReal C₂ * (B * (D₂ * N) * (E * X)) =
    (ENNReal.ofReal C₁ * A * D₁ + ENNReal.ofReal C₂ * B * D₂) * E * N * X
  simp only [add_mul]
  ac_rfl

/-- Lemma 2.12 on the Schwartz core, with any positive Maxwellian power
and any polynomial first-input weight. -/
theorem exists_differenceEnergy_maxwellian_abs_le
    {K : CollisionKernel 3} {s γ ρ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    (hρ : 0 < ρ) (n : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g : S,
      collisionDifferenceEnergyWith K (fun v => M v ^ ρ * |f v|) g ≤
        C * eLpNorm (fun v => bracket v ^ n * f v) 2 volume * nonIsotropicEnergy K g := by
  obtain ⟨A, hA, hnear⟩ := exists_near_differenceEnergy_maxwellian_abs_le hK hβ hρ n
  obtain ⟨B, hB, hfar⟩ := exists_far_differenceEnergy_maxwellian_abs_le hK hρ n
  refine ⟨A + B, ENNReal.add_ne_top.mpr ⟨hA, hB⟩, fun f g => ?_⟩
  let Z := (V × V) × sphere (0 : V) 1
  let Near : Set Z := {x | ‖x.1.1 - x.1.2‖ ≤ 1}
  have hNear : MeasurableSet Near := measurableSet_le (by fun_prop) measurable_const
  unfold collisionDifferenceEnergyWith
  rw [← lintegral_add_compl _ hNear, add_mul, add_mul]
  have hcompl : Nearᶜ = {x : Z | 1 < ‖x.1.1 - x.1.2‖} := by
    ext x
    change ¬ ‖x.1.1 - x.1.2‖ ≤ 1 ↔ 1 < ‖x.1.1 - x.1.2‖
    exact not_le
  rw [hcompl]
  exact add_le_add (hnear f g) (hfar f g)

/-- Lemma 2.12 when the kinetic exponent is zero. A positive Maxwellian
power absorbs any prescribed polynomial loss in the background L² norm. -/
theorem exists_differenceEnergy_maxwellian_abs_le_of_zero_gamma
    {K : CollisionKernel 3} {s ρ : ℝ}
    (hK : IsPowerLawNonCutoff K s 0) (hρ : 0 < ρ) (n : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g : S,
      collisionDifferenceEnergyWith K (fun v => M v ^ ρ * |f v|) g ≤
        C * eLpNorm (fun v => bracket v ^ n * f v) 2 volume * nonIsotropicEnergy K g := by
  let J : CollisionKernel 3 := { K with kin := fun _ => 1, kin_nonneg := fun _ => zero_le_one }
  have hkin (r : ℝ) (hr : 0 < r) : K.kin r = J.kin r := by
    rw [hK.kinetic_power r hr, Real.rpow_zero]
  have hmeasure : K.collisionMeasure = J.collisionMeasure :=
    collisionMeasure_congr_kin_of_pos hkin rfl
  obtain ⟨b, hb, hgraze⟩ := hK.grazing_asymptotic
  obtain ⟨B, hB, a, ha, haπ, c, hc, hlow⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto
      K hK.s_pos hb hK.measurable_angular hK.angular_mass_finite hgraze
  have hJ : HasAngularTailBound J s B := ⟨hB.measurable_ang, hB.lintegral_Ioc_le⟩
  let a' := min a (Real.pi / 2)
  have ha' : 0 < a' := lt_min ha (by positivity)
  obtain ⟨A, hA, hbound⟩ := hJ.exists_collisionDifferenceEnergyWith_sq_le_nonIsotropicEnergy
    (by decide) hK.s_pos hK.s_lt_one hK.forward_supported (fun _ => rfl)
    ha' (min_le_right _ _) hc (fun θ hθ => hlow θ ⟨hθ.1, hθ.2.trans (min_le_left _ _)⟩)
  obtain ⟨D, hD, hmoment⟩ := exists_lintegral_maxwellian_abs_le_weightedL2 hρ (2 * s) n
  obtain ⟨E, hE, hmass⟩ := exists_lintegral_maxwellian_abs_le_weightedL2 hρ 0 n
  refine ⟨A * D, ENNReal.mul_ne_top hA hD, fun f g => ?_⟩
  let F (v : V) := M v ^ ρ * |f v|
  let U (v : V) := Real.sqrt (F v)
  have hF₀ (v : V) : 0 ≤ F v :=
    mul_nonneg (Real.rpow_nonneg (stdMaxwellian_pos v).le _) (abs_nonneg _)
  have hFm : Measurable F := ((continuous_maxwellian.rpow_const fun v =>
    Or.inl (stdMaxwellian_pos v).ne').mul f.continuous.abs).measurable
  have hU (v : V) : U v ^ 2 = F v := Real.sq_sqrt (hF₀ v)
  have hiU : Integrable (fun v => U v ^ 2) := by
    simp_rw [hU]
    refine ⟨hFm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hF₀)).2 ?_⟩
    let W := SchwartzMap.smulLeftCLM ℝ (fun v : V => bracket v ^ n) f
    have hW (v : V) : W v = bracket v ^ n * f v := by
      rw [SchwartzMap.smulLeftCLM_apply_apply (by simp_rw [bracket_rpow_eq]; fun_prop),
        smul_eq_mul]
    have hn : eLpNorm (fun v => bracket v ^ n * f v) 2 volume ≠ ⊤ := by
      rw [← show (W : V → ℝ) = _ from funext hW]
      exact (W.memLp 2 volume).2.ne
    have hmassF : (∫⁻ v, ENNReal.ofReal (F v)) ≤
        E * eLpNorm (fun v => bracket v ^ n * f v) 2 volume := by
      simpa only [Real.rpow_zero, one_mul, F] using hmass f
    exact hmassF.trans_lt (ENNReal.mul_lt_top hE.lt_top hn.lt_top)
  have hg₂ : Integrable (fun v => g v ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using (g.memLp 2 volume).integrable_norm_pow two_ne_zero
  have hFourier : Integrable (𝓕 (fun v => (g v : ℂ))) := by
    let G := g.postcompCLM Complex.ofRealCLM
    rw [show (fun v => (g v : ℂ)) = (G : V → ℂ) from rfl, ← SchwartzMap.fourier_coe]
    exact (𝓕 G : 𝓢(V, ℂ)).integrable
  have h := hbound (f := U) hFm.sqrt hiU g.continuous g.integrable hg₂ hFourier
  simp_rw [hU] at h
  have he : nonIsotropicEnergy K g = nonIsotropicEnergy J g := by
    simp only [nonIsotropicEnergy, hmeasure]
  rw [he]
  change (∫⁻ x, ENNReal.ofReal
    (F x.1.2 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2) ∂K.collisionMeasure) ≤ _
  rw [hmeasure]
  exact h.trans ((mul_le_mul_left (mul_le_mul_right (hmoment f) A) _).trans_eq
    (by rw [mul_assoc A D]))

end KineticTheory.Boltzmann.AMUXY.ARMA
