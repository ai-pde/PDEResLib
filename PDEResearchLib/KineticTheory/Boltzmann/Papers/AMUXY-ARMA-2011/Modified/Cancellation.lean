import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.DyadicProfile
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.ComparisonRemainders
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.Gaussian
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Collision.GaussianCancellation

/-! # The raw cancellation term for the time-dependent Gaussian -/

open MeasureTheory PDEResLib Set
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "M" => stdMaxwellian 3

/-- Split off a fixed positive Maxwellian power from the time-dependent
Gaussian. The remaining multiplier is uniformly bounded on velocity L². -/
theorem exists_muKappa_split_maxwellianPower
    {ρ κ T : ℝ} (hκ : 0 ≤ κ) (hT : 0 < ρ - κ * T) :
    ∃ a : ℝ, 0 < a ∧ ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ t ≤ T, ∀ f : S, ∃ F : S,
      (∀ v, muKappa ρ κ t v * f v = M v ^ (2 * a) * F v) ∧
      eLpNorm F 2 (volume : Measure V) ≤ D * eLpNorm f 2 (volume : Measure V) := by
  let a := (ρ - κ * T) / 2
  let c := Real.exp (-a) / ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (2 * a)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  refine ⟨a, ha, ENNReal.ofReal c, ENNReal.ofReal_ne_top, fun t ht f => ?_⟩
  have hpos : 0 < ρ - a - κ * t := by
    have h := mul_le_mul_of_nonneg_left ht hκ
    dsimp only [a]
    linarith only [h, hT]
  obtain ⟨G, hG⟩ := exists_schwartz_mul_muKappa hpos f
  refine ⟨c • G, ?_, ?_⟩
  · intro v
    have h₁ : muKappa a 0 0 v = c * M v ^ (2 * a) := by
      simpa only [zero_mul, sub_zero, c] using muKappa_eq_maxwellianPower a 0 0 v
    have h₂ : muKappa ρ κ t v = muKappa a 0 0 v * muKappa (ρ - a) κ t v := by
      simp only [muKappa, zero_mul, sub_zero, ← Real.exp_add]
      congr 1
      ring
    rw [h₂, h₁, smul_apply, smul_eq_mul, hG]
    ring
  · have hGnorm : eLpNorm G 2 (volume : Measure V) ≤ eLpNorm f 2 (volume : Measure V) := by
      apply eLpNorm_mono
      intro v
      rw [hG, norm_mul, Real.norm_of_nonneg (muKappa_pos _ _ _ _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hpos.le (by positivity))))
    rw [show ((c • G : S) : V → ℝ) = c • (G : V → ℝ) from rfl, eLpNorm_const_smul,
      Real.enorm_of_nonneg hc]
    exact mul_le_mul_right hGnorm _

/-- The weighted L² cancellation bound of Lemma 2.11 for the Gaussian of §4.1. -/
theorem exists_enorm_muKappa_cancellation_le_l2
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : -(3 / 2 : ℝ) < γ) (hκ : 0 ≤ κ) (hT : 0 < ρ - κ * T) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ t ≤ T, ∀ ε ≥ 0, ∀ f h : S,
      ‖∫ v : V, h v ^ 2 * ∫ u : V, muKappa ρ κ t u * f u *
          cancellationKernel 3 (fun r θ => r ^ γ * K.ang θ) ε ‖v - u‖‖ₑ ≤
        A * eLpNorm f 2 (volume : Measure V) * weightedVelocityEnergy γ h := by
  obtain ⟨a, ha, D, hD, hsplit⟩ := exists_muKappa_split_maxwellianPower hκ hT
  obtain ⟨B, hB⟩ := hK.exists_angular_tail_bound
  obtain ⟨A, hA, hbound⟩ := exists_enorm_maxwellianPower_cancellation_le_l2 hB hK.s_lt_one
    hγ (show 0 < 2 * a by positivity)
  refine ⟨A * D, ENNReal.mul_ne_top hA hD, fun t ht ε hε f h => ?_⟩
  obtain ⟨F, hF, hFN⟩ := hsplit t ht f
  simp_rw [hF]
  exact (hbound ε hε F.continuous.measurable h.continuous.measurable).trans
    ((mul_le_mul_left (mul_le_mul_right hFN A) _).trans_eq (by ac_rfl))

/-- The singular range of the cancellation bound with the loss placed on
the test Sobolev order, uniformly for the time-dependent Gaussian. -/
theorem exists_enorm_muKappa_cancellation_le_test_sobolev
    {K : CollisionKernel 3} {s γ ρ κ T s' : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : γ ≤ 0) (hκ : 0 ≤ κ) (hT : 0 < ρ - κ * T)
    (hs' : 0 < s') (hs'₃ : s' < 3 / 4) (hγs' : -(3 / 2 : ℝ) ≤ γ + 2 * s') :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ t ≤ T, ∀ ε ≥ 0, ∀ f h : S,
      ‖∫ v : V, h v ^ 2 * ∫ u : V, muKappa ρ κ t u * f u *
          cancellationKernel 3 (fun r θ => r ^ γ * K.ang θ) ε ‖v - u‖‖ₑ ≤
        A * eLpNorm f 2 (volume : Measure V) *
          (‖(WeightedBesselPotentialSpace.ofSchwartz (h.postcompCLM Complex.ofRealCLM) :
            WeightedBesselPotentialSpace V ℂ s' (γ / 2) 2)‖ₑ ^ 2 +
              weightedVelocityEnergy γ h) := by
  let b := -2 * s' - 3 / 2
  have hb₀ : -3 < b := by dsimp [b]; linarith
  have hb₁ : b < -(3 / 2 : ℝ) := by dsimp [b]; linarith
  have hb : b ≤ γ := by dsimp [b]; linarith
  have horder : -b / 2 - 3 / 4 = s' := by dsimp only [b]; ring
  obtain ⟨a, ha, D, hD, hsplit⟩ := exists_muKappa_split_maxwellianPower hκ hT
  obtain ⟨B, hB⟩ := hK.exists_angular_tail_bound
  obtain ⟨A, hA, hbound⟩ := exists_enorm_maxwellianPower_cancellation_le_sobolev hB
    hK.s_lt_one hγ hb₀ hb₁ hb ha
  refine ⟨A * D, ENNReal.mul_ne_top hA hD, fun t ht ε hε f h => ?_⟩
  obtain ⟨F, hF, hFN⟩ := hsplit t ht f
  simp_rw [hF]
  have he := hbound ε hε F h
  rw [horder] at he
  exact he.trans ((mul_le_mul_left (mul_le_mul_right hFN A) _).trans_eq (by ac_rfl))

/-- A polynomial times the time-dependent Gaussian preserves the relative
power convolution estimate uniformly up to the terminal time. -/
theorem exists_lintegral_muKappa_relativePower_le
    {ρ κ T γ σ : ℝ} (hκ : 0 ≤ κ) (hT : 0 < ρ - κ * T)
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 3 / 2) (hγ : -(3 / 2 : ℝ) < γ + σ) (p : ℝ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ t ≤ T, ∀ (f : S) (v : V),
      let N := ‖(BesselPotentialSpace.ofSchwartz (f.postcompCLM Complex.ofRealCLM) :
          BesselPotentialSpace V ℂ σ 2)‖ₑ
      (∫⁻ u : V, ENNReal.ofReal (‖u - v‖ ^ γ * (bracket u ^ p * muKappa ρ κ t u)) *
        ‖f u‖ₑ) ≤
        A * N * ENNReal.ofReal (bracket v ^ (γ + σ)) := by
  let a := ρ - κ * T
  let c : ℝ := ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ a
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨D, hD, hpoly⟩ := exists_bracket_rpow_mul_exp_le p hT
  have hM (u : V) : M u ^ a = c * Real.exp (-(a / 2 * ‖u‖ ^ 2)) := by
    rw [stdMaxwellian_def, Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul]
    simp only [c, Nat.cast_ofNat]
    congr 2
    ring
  have hμ (t : ℝ) (ht : t ≤ T) (u : V) :
      bracket u ^ p * muKappa ρ κ t u ≤ D / c * M u ^ a := by
    have ha : a ≤ ρ - κ * t := sub_le_sub_left (mul_le_mul_of_nonneg_left ht hκ) ρ
    have hExp : muKappa ρ κ t u ≤ Real.exp (-(a * ‖u‖ ^ 2)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_le_neg_iff]
      exact (mul_le_mul_of_nonneg_left (by linarith) hT.le).trans
        (mul_le_mul_of_nonneg_right ha (by positivity))
    rw [hM, ← mul_assoc, div_mul_cancel₀ D hc.ne']
    exact (mul_le_mul_of_nonneg_left hExp (bracket_rpow_nonneg _ _)).trans (hpoly u)
  have hconv : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ (f : S) (v : V),
      let N := ‖(BesselPotentialSpace.ofSchwartz (f.postcompCLM Complex.ofRealCLM) :
          BesselPotentialSpace V ℂ σ 2)‖ₑ
      (∫⁻ u : V, ENNReal.ofReal (‖u - v‖ ^ γ * M u ^ a) * ‖f u‖ₑ) ≤
        B * N * ENNReal.ofReal (bracket v ^ (γ + σ)) := by
    rcases hσ₀.eq_or_lt with h | h
    · subst σ
      obtain ⟨B, hB, hb⟩ := exists_lintegral_gaussian_relativePower_mul_le_l2
        (by simpa only [add_zero] using hγ) hT
      refine ⟨B, hB, ?_⟩
      intro f v N
      have hN : N = eLpNorm f 2 (volume : Measure V) := by
        dsimp only [N]
        rw [BesselPotentialSpace.enorm_ofSchwartz_zero]
        apply eLpNorm_congr_norm_ae
        exact ae_of_all _ fun u => Complex.norm_real _
      rw [hN, add_zero]
      exact hb f.continuous.measurable v
    · obtain ⟨B, hB, hb⟩ :=
      exists_lintegral_gaussian_relativePower_mul_le_sobolev h hσ₁ hγ hT
      exact ⟨B, hB, hb⟩
  obtain ⟨B, hB, hb⟩ := hconv
  refine ⟨ENNReal.ofReal (D / c) * B, by finiteness, ?_⟩
  intro t ht f v N
  let F (u : V) := ENNReal.ofReal (‖u - v‖ ^ γ * M u ^ a) * ‖f u‖ₑ
  have hF : Measurable F :=
    ((((continuous_id.sub continuous_const).norm.measurable.pow_const _).mul
      (continuous_maxwellian.measurable.pow_const _)).ennreal_ofReal).mul
        f.continuous.measurable.enorm
  have he (u : V) :
      ENNReal.ofReal (‖u - v‖ ^ γ * (bracket u ^ p * muKappa ρ κ t u)) * ‖f u‖ₑ ≤
        ENNReal.ofReal (D / c) * F u := by
    refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hμ t ht u) (Real.rpow_nonneg (norm_nonneg _) _))) _).trans_eq ?_
    dsimp only [F]
    rw [← mul_assoc (ENNReal.ofReal (D / c)), ← ENNReal.ofReal_mul (div_nonneg hD hc.le)]
    congr 2
    ring
  refine (lintegral_mono he).trans ?_
  rw [lintegral_const_mul _ hF]
  have hb' : (∫⁻ u, F u) ≤ B * N * ENNReal.ofReal (bracket v ^ (γ + σ)) := hb f v
  exact (mul_le_mul_right hb' _).trans_eq (by ac_rfl)

/-- The background Sobolev cancellation bound in Lemma 4.6. -/
theorem exists_enorm_muKappa_cancellation_le_background_sobolev
    {K : CollisionKernel 3} {s γ ρ κ T σ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hκ : 0 ≤ κ) (hT : 0 < ρ - κ * T)
    (hσ : 0 < σ) (hσ₁ : σ < 3 / 2) (hγ : -(3 / 2 : ℝ) < γ + σ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ t ≤ T, ∀ ε ≥ 0, ∀ (f h : S),
      ‖∫ v : V, h v ^ 2 * ∫ u : V, muKappa ρ κ t u * f u *
          cancellationKernel 3 (fun r θ => r ^ γ * K.ang θ) ε ‖v - u‖‖ₑ ≤
        A * ‖(BesselPotentialSpace.ofSchwartz (f.postcompCLM Complex.ofRealCLM) :
          BesselPotentialSpace V ℂ σ 2)‖ₑ * weightedVelocityEnergy (γ + σ) h := by
  obtain ⟨B, hB⟩ := hK.exists_angular_tail_bound
  obtain ⟨A, hA, hker⟩ := hB.exists_enorm_cancellationKernel_power_le hK.s_lt_one γ
  obtain ⟨D, hD, hconv⟩ := exists_lintegral_muKappa_relativePower_le hκ hT hσ.le hσ₁ hγ 0
  refine ⟨A * D, by finiteness, fun t ht ε hε f h => ?_⟩
  have hp := hconv t ht f
  simp only [Real.rpow_zero, one_mul] at hp
  simpa only [mul_assoc] using enorm_gaussian_cancellation_le_of_relative_power
    (Q := muKappa ρ κ t)
    f.continuous.measurable h.continuous.measurable (by unfold muKappa; fun_prop)
    (fun v => (muKappa_pos ρ κ t v).le) (hker ε hε) hp

end KineticTheory.Boltzmann.AMUXY.ARMA
