import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.AngularLimit
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.Cancellation

/-! # Mixed Sobolev upper estimates for the Gaussian-modified pairing -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM
local notation "H[" a ", " w "]" => WeightedBesselPotentialSpace V ℂ a w 2
def weightedSobolevENorm (a w : ℝ) (f : S) : ℝ≥0∞ :=
  ‖(WeightedBesselPotentialSpace.ofSchwartz (cS f) : H[a, w])‖ₑ

private theorem weakCollision_complexify_test (K : CollisionKernel 3) (f g h : S) :
    weakCollision K f g (cS h) = ((weakCollision K f g h : ℝ) : ℂ) := by
  rw [weakCollision_eq_signedWeakCollision, weakCollision_eq_signedWeakCollision]
  have hder (v w : V) :
      fderiv ℝ (cS h : V → ℂ) v w = (fderiv ℝ (h : V → ℝ) v w : ℂ) := by
    have he : (cS h : V → ℂ) = Complex.ofRealCLM ∘ (h : V → ℝ) := rfl
    rw [he, fderiv_comp v Complex.ofRealCLM.differentiableAt h.differentiable.differentiableAt,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  have hrem (v u : V) (σ : Metric.sphere (0 : V) 1) :
      angularRemainder K.angularKernel (cS h) v u σ =
        (↑(angularRemainder K.angularKernel (h : V → ℝ) v u σ) : ℂ) := by
    unfold angularRemainder
    simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, hder]
    split_ifs <;> simp [Complex.real_smul]
  unfold signedWeakCollision
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  simp_rw [hrem]
  rw [integral_complex_ofReal, hder]
  simp [Complex.real_smul] <;> ring

/-- Gaussian localization supplies all the first-input moments of the
raw form, including at zero kinetic order and for negative test weights. -/
private theorem exists_enorm_raw_muKappa_upper
    {K : CollisionKernel 3} {s γ ρ κ T ℓ m : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : AdmissibleGamma s γ) (hκ : 0 ≤ κ) (hT : 0 < ρ - κ * T)
    (hm₀ : 0 ≤ m) (hm₁ : m ≤ s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ≤ T, ∀ f g h : S,
      ‖weakCollision K (fun v => muKappa ρ κ t v * f v) g h‖ₑ ≤
        C * eLpNorm f 2 (volume : Measure V) *
          weightedSobolevENorm (s + m) (ℓ + max (γ + 2 * s) 0) g *
          weightedSobolevENorm (s - m) (-ℓ) h := by
  let β := γ + 2 * s
  let w := ℓ + max β 0
  let p := 1 + |β| + |w| + |ℓ|
  have hw : max ℓ (ℓ + β) ≤ w := by
    have h₁ : β ≤ max β 0 := le_max_left _ _
    have h₂ : 0 ≤ max β 0 := le_max_right _ _
    exact max_le (by dsimp [w]; linarith) (by dsimp [w]; linarith)
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hw' : 0 ≤ w + -ℓ := by linarith [(le_max_left ℓ (ℓ + β)).trans hw]
  have hp₁ : β + (if 0 < β then 0 else if β = 0 then (1 : ℝ) else -β)
    ≤ p + (w + -ℓ) := by
    rcases lt_trichotomy β 0 with hn | hz | hpos
    · simp only [if_neg hn.not_gt, if_neg hn.ne, add_neg_cancel]
      exact add_nonneg hp hw'
    · simp only [hz, lt_irrefl, if_false, if_true, zero_add]
      dsimp only [p]
      linarith [abs_nonneg β, abs_nonneg w, abs_nonneg ℓ]
    · simp only [if_pos hpos, add_zero]
      dsimp only [p]
      linarith [le_abs_self β, abs_nonneg w, abs_nonneg ℓ]
  have hp₂ : β + max (-w) 0 + max ℓ 0 ≤ p := by
    have h₁ : max (-w) 0 ≤ |w| := max_le (neg_le_abs _) (abs_nonneg _)
    have h₂ : max ℓ 0 ≤ |ℓ| := max_le (le_abs_self _) (abs_nonneg _)
    dsimp only [p]
    linarith [le_abs_self β]
  obtain ⟨A, hA, hraw⟩ := exists_enorm_weakCollision_of_weight_summability
    hK hγ (show s - 1 ≤ m by linarith [hK.s_lt_one]) hm₁ (by norm_num : 0 < (1 : ℝ))
    hp hw hp₁ hp₂
  obtain ⟨a, ha, D, hD, hsplit⟩ := exists_muKappa_split_maxwellianPower hκ hT
  obtain ⟨B, hB, hmom⟩ := exists_weightedLp_maxwellian_le_weightedL2
    (show 0 < 2 * a by positivity) p 0
  refine ⟨A * B * D, by finiteness, fun t ht f g h => ?_⟩
  have ht' : 0 < ρ - κ * t := hT.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left ht hκ) ρ)
  obtain ⟨F, hF⟩ := exists_schwartz_mul_muKappa ht' f
  obtain ⟨G, hG, hN⟩ := hsplit t ht f
  have he : (F : V → ℝ) = fun v => stdMaxwellian 3 v ^ (2 * a) * G v :=
    funext fun v => (hF v).trans (hG v)
  have hf₀ : eLpNorm F 2 (volume : Measure V) ≤
      eLpNorm (fun v => bracket v ^ p * F v) 2 volume := by
    apply eLpNorm_mono
    intro v
    rw [norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow (one_le_bracket v) hp)
  have hM := hmom G
  change eLpNorm (fun v => bracket v ^ p * (stdMaxwellian 3 v ^ (2 * a) * G v)) 1 volume +
    eLpNorm (fun v => bracket v ^ p * (stdMaxwellian 3 v ^ (2 * a) * G v)) 2 volume ≤ _ at hM
  simp only [Real.rpow_zero, one_mul] at hM
  have hfEq (v : V) : stdMaxwellian 3 v ^ (2 * a) * G v = F v := (congrFun he v).symm
  simp_rw [hfEq] at hM
  have hfm : eLpNorm (fun v => bracket v ^ p * F v) 1 volume + eLpNorm F 2 volume ≤
      B * (D * eLpNorm f 2 volume) :=
    (add_le_add_right hf₀ _).trans (hM.trans (mul_le_mul_right hN _))
  rw [← funext hF]
  have hform := hraw F g h
  rw [weakCollision_complexify_test, ← ofReal_norm, Complex.norm_real, ofReal_norm] at hform
  refine (hform.trans (mul_le_mul_left (mul_le_mul_right hfm _) _)).trans_eq ?_
  dsimp only [weightedSobolevENorm, w, β]
  ac_rfl

/-- Lemma 4.5 after removing the angular cutoff on Schwartz inputs. -/
theorem exists_enorm_modifiedWeakCollision_sub_raw_weighted_le
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T)
    (hT : 0 < ρ - κ * T) (β : ℝ) :
    ∃ A B : ℝ≥0∞, A ≠ ⊤ ∧ B ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ f g h : S,
      let m := muKappa ρ κ t
      let E (p : ℝ) (w : S) := weightedVelocityEnergy p w ^ (1 / 2 : ℝ)
      let N := eLpNorm f 2 (volume : Measure V)
      ‖modifiedWeakCollision K ρ κ t f g h -
        weakCollision K (fun v => m v * f v) g h‖ₑ ≤
        A * (collisionDifferenceEnergyWith K (fun v => m v * |f v|) (weightedSchwartzCLM β g)) ^
          (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) * E (γ + 2 * s - 2 * β) h +
        B * N * E (γ + 2 * s + 2 * β) g * E (γ + 2 * s - 2 * β) h := by
  obtain ⟨A, B, hA, hB, hb⟩ :=
    exists_enorm_modifiedCutoffWeakCollision_sub_raw_weighted_le hK hβ hκ hT₀ hT β
  refine ⟨A, B, hA, hB, ?_⟩
  intro t ht f g h m E N
  obtain ⟨F, hF⟩ := exists_schwartz_mul_muKappa
    (hT.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 hκ) ρ)) f
  rw [← funext hF]
  apply le_of_tendsto ((tendsto_modifiedWeakCollision hK hβ hκ hT₀ hT t ht f g h).sub
    (tendsto_raw_cutoff_pairing hK F g h)).enorm
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simpa only [show (F : V → ℝ) = fun v => m v * f v from funext hF] using hb t ht ε hε f g h

private theorem weightedSobolevENorm_shift (a b c : ℝ) (f : S) :
    weightedSobolevENorm a b (weightedSchwartzCLM c f) = weightedSobolevENorm a (b + c) f := by
  unfold weightedSobolevENorm
  rw [WeightedBesselPotentialSpace.enorm_def, WeightedBesselPotentialSpace.enorm_def,
    WeightedBesselPotentialSpace.toBessel_ofSchwartz,
      WeightedBesselPotentialSpace.toBessel_ofSchwartz]
  congr 2
  ext v
  simp only [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _),
    SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, weightedSchwartzCLM_apply,
    bracketWeight_eq, ← Complex.ofReal_mul, smul_eq_mul, ← mul_assoc,
    ← Real.rpow_add (bracket_pos _)]

private theorem weightedSobolevENorm_mono_order {a b : ℝ} (hab : a ≤ b) (w : ℝ) (f : S) :
    weightedSobolevENorm a w f ≤ weightedSobolevENorm b w f := by
  unfold weightedSobolevENorm
  rw [WeightedBesselPotentialSpace.enorm_def, WeightedBesselPotentialSpace.enorm_def,
    WeightedBesselPotentialSpace.toBessel_ofSchwartz,
      WeightedBesselPotentialSpace.toBessel_ofSchwartz]
  apply BesselPotentialSpace.enorm_le_enorm_of_le hab
  simp only [BesselPotentialSpace.toDistribution_ofSchwartz]

private theorem weightedVelocityEnergy_root_le {p a w : ℝ} (hp : p ≤ 2 * w)
    (ha : 0 ≤ a) (f : S) :
    weightedVelocityEnergy p f ^ (1 / 2 : ℝ) ≤ weightedSobolevENorm a w f := by
  refine (ENNReal.rpow_le_rpow (y := weightedVelocityEnergy (2 * w) f)
    (lintegral_mono fun v => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (bracket_rpow_mono hp) (sq_nonneg _)))
    (by norm_num)).trans ?_
  rw [weightedVelocityEnergy_eq_eLpNorm_sq, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  refine le_trans (b := weightedSobolevENorm 0 w f) ?_ (weightedSobolevENorm_mono_order ha w f)
  unfold weightedSobolevENorm
  rw [WeightedBesselPotentialSpace.enorm_def, WeightedBesselPotentialSpace.toBessel_ofSchwartz,
    BesselPotentialSpace.enorm_ofSchwartz_zero]
  apply le_of_eq
  apply eLpNorm_congr_norm_ae
  exact ae_of_all _ fun v => by
    simp only [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _),
      bracketWeight_eq, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
      smul_eq_mul, ← Complex.ofReal_mul, Complex.norm_real]
    rw [show 2 * w / 2 = w by ring]

/-- The mixed weighted Sobolev estimate (4.9) of Lemma 4.7. -/
theorem exists_enorm_modifiedWeakCollision_upper
    {K : CollisionKernel 3} {s γ ρ κ T ℓ m : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : AdmissibleGamma s γ) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T)
    (hm₀ : 0 ≤ m) (hm₁ : m ≤ s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ f g h : S,
      ‖modifiedWeakCollision K ρ κ t f g h‖ₑ ≤ C * eLpNorm f 2 (volume : Measure V) *
        weightedSobolevENorm (s + m) (ℓ + max (γ + 2 * s) 0) g *
        weightedSobolevENorm (s - m) (-ℓ) h := by
  let δ := γ + 2 * s
  let w := ℓ + max δ 0
  let β := w - δ / 2
  let q : ℝ := 1 / 2
  have hq : 0 ≤ q := by norm_num [q]
  have hδ : -(3 / 2 : ℝ) < γ + 2 * s := by
    linarith [(max_lt_iff.mp hγ).2]
  obtain ⟨A, B, hA, hB, hcmp⟩ :=
    exists_enorm_modifiedWeakCollision_sub_raw_weighted_le hK hδ hκ hT₀ hT β
  obtain ⟨D, hD, hd⟩ := exists_modified_background_differenceEnergy_le hK hδ hκ hT
  obtain ⟨E, hE, he⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  obtain ⟨R, hR, hr⟩ := exists_enorm_raw_muKappa_upper (ℓ := ℓ) hK hγ hκ hT hm₀ hm₁
  refine ⟨R + (A * (D * E) ^ q + B), by finiteness, fun t ht f g h => ?_⟩
  let M := muKappa ρ κ t
  let N := eLpNorm f 2 (volume : Measure V)
  let G := weightedSobolevENorm (s + m) w g
  let H := weightedSobolevENorm (s - m) (-ℓ) h
  let U := weightedSchwartzCLM β g
  let Q := weakCollision K (fun v => M v * f v) g h
  let P := modifiedWeakCollision K ρ κ t f g h
  have hshift : s + γ / 2 + β = w := by dsimp only [β, δ]; ring
  have hEg : nonIsotropicEnergy K U ≤ E * G ^ 2 := by
    have hu := he U
    change nonIsotropicEnergy K U ≤ E * weightedSobolevENorm s (s + γ / 2) U ^ 2 at hu
    rw [weightedSobolevENorm_shift, hshift] at hu
    exact hu.trans (mul_le_mul_right (pow_le_pow_left'
      (weightedSobolevENorm_mono_order (by linarith : s ≤ s + m) w g) 2) _)
  have hDg : collisionDifferenceEnergyWith K (fun v => M v * |f v|) U ≤ D * E * N * G ^ 2 :=
    ((hd t ht.2 f U).trans (mul_le_mul_right hEg _)).trans_eq (by dsimp only [N]; ac_rfl)
  have hg := weightedVelocityEnergy_root_le
    (show γ + 2 * s + 2 * β ≤ 2 * w by dsimp only [β, δ]; linarith)
    (show 0 ≤ s + m by linarith [hK.s_pos]) g
  have hh := weightedVelocityEnergy_root_le
    (show γ + 2 * s - 2 * β ≤ 2 * -ℓ by
      dsimp only [β, w]
      linarith [le_max_left δ 0])
    (sub_nonneg.mpr hm₁) h
  have hpow (x : ℝ≥0∞) : x ^ q * x ^ q = x := by
    rw [← ENNReal.rpow_add_of_nonneg q q hq hq, show q + q = 1 by norm_num [q], ENNReal.rpow_one]
  have hroot (x : ℝ≥0∞) : (x ^ (2 : ℕ)) ^ q = x := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * q = 1 by norm_num [q],
      ENNReal.rpow_one]
  have h₁ : A * (D * E * N * G ^ 2) ^ q * N ^ q * H =
      A * (D * E) ^ q * N * G * H := by
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hq, hroot]
    calc
      _ = A * ((D ^ q * E ^ q) * (N ^ q * N ^ q)) * G * H := by ac_rfl
      _ = _ := by rw [hpow]; ac_rfl
  have hc := hcmp t ht f g h
  change ‖P - Q‖ₑ ≤ _ at hc
  have hFirst : A * (collisionDifferenceEnergyWith K (fun v => M v * |f v|) U) ^ q *
      N ^ q * weightedVelocityEnergy (γ + 2 * s - 2 * β) h ^ q ≤
      A * (D * E) ^ q * N * G * H :=
    (mul_le_mul' (mul_le_mul_left
      (mul_le_mul_right (ENNReal.rpow_le_rpow hDg hq) A) (N ^ q)) hh).trans_eq h₁
  have hSecond : B * N * weightedVelocityEnergy (γ + 2 * s + 2 * β) g ^ q *
      weightedVelocityEnergy (γ + 2 * s - 2 * β) h ^ q ≤ B * N * G * H :=
    mul_le_mul' (mul_le_mul_right hg _) hh
  have hdiff : ‖P - Q‖ₑ ≤ (A * (D * E) ^ q + B) * N * G * H :=
    (hc.trans (add_le_add hFirst hSecond)).trans_eq (by simp only [add_mul])
  have hraw : ‖Q‖ₑ ≤ R * N * G * H := hr t ht.2 f g h
  change ‖P‖ₑ ≤ _
  rw [show P = Q + (P - Q) by ring]
  exact (enorm_add_le _ _).trans ((add_le_add hraw hdiff).trans_eq (by
    simp only [add_mul, N, G, H, w, δ, q]))

end KineticTheory.Boltzmann.AMUXY.ARMA
