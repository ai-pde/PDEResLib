import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.AngularLimit
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.Cancellation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.ComparisonBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Collision.MaxwellianCoercivity
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.Sobolev

/-! # Diagonal estimates for the Gaussian-modified collision pairing -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Z" => (V × V) × sphere (0 : V) 1

private theorem exists_enorm_muKappa_cancellation_le_nonIsotropicEnergy
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT : 0 < ρ - κ * T) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ≤ T, ∀ ε ≥ 0, ∀ f h : S,
      ‖∫ v : V, h v ^ 2 * ∫ u : V, muKappa ρ κ t u * f u *
          cancellationKernel 3 (fun r θ => r ^ γ * K.ang θ) ε ‖v - u‖‖ₑ ≤
        C * eLpNorm f 2 (volume : Measure V) * nonIsotropicEnergy K h := by
  obtain ⟨b, hb, hasymp⟩ := hK.grazing_asymptotic
  obtain ⟨D, hD, henergy⟩ := exists_weightedSobolev_add_velocityEnergy_le_nonIsotropicEnergy
    K hK.s_pos hK.s_lt_one hK.neg_three_lt_gamma hb hK.forward_supported
    hK.measurable_angular hK.angular_mass_finite hK.kinetic_power hasymp
  have hW (h : S) : weightedVelocityEnergy γ h ≤ weightedVelocityEnergy (γ + 2 * s) h :=
    lintegral_mono fun v => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (bracket_rpow_mono (by linarith [hK.s_pos] : γ ≤ γ + 2 * s)) (sq_nonneg (h v)))
  by_cases hγ : -(3 / 2 : ℝ) < γ
  · obtain ⟨A, hA, hbound⟩ := exists_enorm_muKappa_cancellation_le_l2 hK hγ hκ hT
    refine ⟨A * D, ENNReal.mul_ne_top hA hD, fun t ht ε hε f h => ?_⟩
    exact (hbound t ht ε hε f h).trans ((mul_le_mul_right
      ((hW h).trans (le_add_self.trans (henergy h))) _).trans_eq (by ac_rfl))
  · obtain ⟨s', hs', hss', hs'₃, hγs'⟩ :=
      exists_gaussian_cancellation_order hK.s_pos hK.neg_three_lt_gamma hβ
    obtain ⟨A, hA, hbound⟩ := exists_enorm_muKappa_cancellation_le_test_sobolev hK
      (by linarith) hκ hT hs' hs'₃ hγs'.le
    refine ⟨A * D, ENNReal.mul_ne_top hA hD, fun t ht ε hε f h => ?_⟩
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
    exact (hbound t ht ε hε f h).trans ((mul_le_mul_right
      ((add_le_add (pow_le_pow_left' hSob 2) (hW h)).trans (henergy h)) _).trans_eq (by ac_rfl))

/-- Raw diagonal upper bound with the time-dependent background, uniformly
over positive cutoffs on the whole time interval. -/
theorem exists_enorm_cutoff_muKappa_diagonal_le
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT : 0 < ρ - κ * T) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ≤ T, ∀ ε > 0, ∀ f h : S,
      ‖Cutoff.weakCollision (K.angularTruncation ε)
        (fun v => muKappa ρ κ t v * f v) h h‖ₑ ≤
        C * eLpNorm f 2 (volume : Measure V) * nonIsotropicEnergy K h := by
  obtain ⟨R, hR, hk, hkin, hμ, hang⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨A, hA, hcan⟩ := exists_enorm_muKappa_cancellation_le_nonIsotropicEnergy hR hβ hκ hT
  obtain ⟨B, hB, hdiff⟩ := exists_modified_background_differenceEnergy_le hR hβ hκ hT
  refine ⟨A + B, ENNReal.add_ne_top.mpr ⟨hA, hB⟩, fun t ht ε hε f h => ?_⟩
  let m := muKappa ρ κ t
  let J := R.angularTruncation ε
  have hpos : 0 < ρ - κ * t := hT.trans_le
    (sub_le_sub_left (mul_le_mul_of_nonneg_left ht hκ) ρ)
  obtain ⟨F, hF⟩ := exists_schwartz_mul_muKappa hpos f
  have hEnvelope (v : V) : ‖F v‖ ≤ SchwartzMap.seminorm ℝ 0 0 f *
      Real.exp (-((ρ - κ * t) * ‖v‖ ^ 2)) := by
    rw [hF, norm_mul, Real.norm_of_nonneg (muKappa_pos ρ κ t v).le, mul_comm]
    refine mul_le_mul (SchwartzMap.norm_le_seminorm ℝ f v) ?_
      (muKappa_pos ρ κ t v).le (apply_nonneg _ _)
    exact Real.exp_le_exp.mpr (by linarith only [hpos])
  have heq : Cutoff.weakCollision (K.angularTruncation ε) (fun v => m v * f v) h h =
      Cutoff.weakCollision J F h h := by
    rw [show (fun v => m v * f v) = (F : V → ℝ) from (funext hF).symm]
    apply cutoffWeakCollision_congr_kin_of_pos
    · intro r hr
      exact (hK.kinetic_power r hr).trans (hkin r hr.le).symm
    · dsimp only [J, CollisionKernel.angularTruncation]
      rw [hang]
  have hE : nonIsotropicEnergy K (h : V → ℝ) = nonIsotropicEnergy R h := by
    simp only [nonIsotropicEnergy, hμ]
  rw [heq, hE]
  let D (x : Z) := F x.1.2 * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1) ^ 2
  have hD (x : Z) : ‖D x‖ₑ = ENNReal.ofReal
      (m x.1.2 * |f x.1.2| * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1) ^ 2) := by
    rw [← ofReal_norm, Real.norm_eq_abs]
    simp only [D, hF, abs_mul, abs_of_nonneg (muKappa_pos ρ κ t x.1.2).le,
      abs_of_nonneg (sq_nonneg ((h (postVel x.1.1 x.1.2 x.2) - h x.1.1) : ℝ)), m]
  have hI : ‖∫ x, D x ∂J.collisionMeasure‖ₑ ≤
      B * eLpNorm f 2 (volume : Measure V) * nonIsotropicEnergy R h := by
    refine (enorm_integral_le_lintegral_enorm _).trans
      ((lintegral_mono' (collisionMeasure_angularTruncation_le R ε) le_rfl).trans ?_)
    simp_rw [hD]
    exact hdiff t ht f h
  have hW := cutoffWeakCollision_schwartz_diagonal_split hR hk hkin hε hpos F h hEnvelope
  change 2 * Cutoff.weakCollision J F h h = _ - ∫ x, D x ∂J.collisionMeasure at hW
  have htwo : ‖Cutoff.weakCollision J F h h‖ₑ
    ≤ ‖2 * Cutoff.weakCollision J F h h‖ₑ := by
    rw [enorm_mul, Real.enorm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply le_mul_of_one_le_left'
    norm_num
  refine htwo.trans ?_
  rw [hW]
  have hC := hcan t ht ε hε.le f h
  simp_rw [← hF] at hC
  exact enorm_sub_le.trans ((add_le_add hC hI).trans_eq (by rw [add_mul, add_mul]))

/-- Equation (4.10) on Schwartz inputs, in a form uniform in positive cutoff. -/
theorem exists_enorm_modifiedCutoffWeakCollision_diagonal_le
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T)
    (hT : 0 < ρ - κ * T) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ ε > 0, ∀ f h : S,
      ‖modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ t f h h‖ₑ ≤
        C * eLpNorm f 2 (volume : Measure V) * nonIsotropicEnergy K h := by
  obtain ⟨A, B, hA, hB, hdiff⟩ :=
    exists_enorm_modifiedCutoffWeakCollision_sub_raw_le hK hβ hκ hT₀ hT
  obtain ⟨C, hC, hraw⟩ := exists_enorm_cutoff_muKappa_diagonal_le hK hβ hκ hT
  obtain ⟨D, hD, henergy⟩ := exists_modified_background_differenceEnergy_le hK hβ hκ hT
  obtain ⟨b, hb, hasymp⟩ := hK.grazing_asymptotic
  obtain ⟨P, hP, hSob⟩ := exists_weightedSobolev_add_velocityEnergy_le_nonIsotropicEnergy
    K hK.s_pos hK.s_lt_one hK.neg_three_lt_gamma hb hK.forward_supported
    hK.measurable_angular hK.angular_mass_finite hK.kinetic_power hasymp
  let q : ℝ := 1 / 2
  have hq : 0 ≤ q := by norm_num [q]
  refine ⟨C + (A * D ^ q * P ^ q + B * P), by finiteness, fun t ht ε hε f h => ?_⟩
  let Q := Cutoff.weakCollision (K.angularTruncation ε) (fun v => muKappa ρ κ t v * f v) h h
  let Γ := modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ t f h h
  let N := eLpNorm f 2 (volume : Measure V)
  let E := nonIsotropicEnergy K h
  let W := weightedVelocityEnergy (γ + 2 * s) h
  let D₀ := collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f v|) h
  have hW : W ≤ P * E := le_add_self.trans (hSob h)
  have hDD : D₀ ≤ D * N * E := henergy t ht.2 f h
  have hpow (x : ℝ≥0∞) : x ^ q * x ^ q = x := by
    rw [← ENNReal.rpow_add_of_nonneg q q hq hq, show q + q = 1 by norm_num [q],
      ENNReal.rpow_one]
  have h₁ : A * D₀ ^ q * N ^ q * W ^ q ≤ (A * D ^ q * P ^ q) * N * E := by
    refine (mul_le_mul' (mul_le_mul_left
      (mul_le_mul_right (ENNReal.rpow_le_rpow hDD hq) _) _)
      (ENNReal.rpow_le_rpow hW hq)).trans_eq ?_
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hq]
    calc
      _ = (A * D ^ q * P ^ q) * (N ^ q * N ^ q) * (E ^ q * E ^ q) := by ac_rfl
      _ = _ := by rw [hpow, hpow]
  have h₂ : B * N * W ^ q * W ^ q ≤ (B * P) * N * E := by
    rw [mul_assoc (B * N), hpow]
    exact (mul_le_mul_right hW _).trans_eq (by ac_rfl)
  have hd : ‖Γ - Q‖ₑ ≤ A * D₀ ^ q * N ^ q * W ^ q + B * N * W ^ q * W ^ q :=
    hdiff t ht ε hε f h h
  change ‖Γ‖ₑ ≤ _
  rw [show Γ = Q + (Γ - Q) by ring]
  exact (enorm_add_le _ _).trans ((add_le_add (hraw t ht.2 ε hε f h)
    (hd.trans (add_le_add h₁ h₂))).trans_eq (by simp only [add_mul, N, E]))

private theorem exists_modified_diagonal_limit_le_of_cancellation
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T)
    (hT : 0 < ρ - κ * T) (U : S → S → ℝ≥0∞)
    (hU : ∀ f h, U f h ≠ ⊤)
    (hcontrol : ∀ f h : S, eLpNorm f 2 (volume : Measure V) *
      weightedVelocityEnergy (γ + 2 * s) h ≤ U f h)
    {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (hcan : ∀ t ≤ T, ∀ ε ≥ 0, ∀ f h : S,
      ‖∫ v : V, h v ^ 2 * ∫ u : V, muKappa ρ κ t u * f u *
          cancellationKernel 3 (fun r θ => r ^ γ * K.ang θ) ε ‖v - u‖‖ₑ ≤ D * U f h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ f h : S,
      ∀ q : ℝ, Tendsto (fun ε => modifiedCutoffWeakCollision (K.angularTruncation ε)
        ρ κ t f h h) (𝓝[>] 0) (𝓝 q) →
      let m := muKappa ρ κ t
      let D := collisionDifferenceEnergyWith K (fun v => m v * |f v|) h
      let E := collisionDifferenceEnergyWith K (fun v => m v * |f v - (|f v|)|) h
      let W := weightedVelocityEnergy (γ + 2 * s) h
      q ≤ -(1 / 4 : ℝ) * D.toReal + C * (U f h).toReal + E.toReal / 2 := by
  obtain ⟨A, B, hA, hB, hcomp⟩ :=
    exists_enorm_modifiedCutoffWeakCollision_sub_raw_le hK hβ hκ hT₀ hT
  obtain ⟨R, hR, hk, hkin, hμ, hAng⟩ := hK.exists_kinetic_representative_eq_ang
  refine ⟨D.toReal / 2 + A.toReal ^ 2 + B.toReal, by positivity, ?_⟩
  intro t ht f h q hq m D₀ E₀ W₀
  let N := eLpNorm f 2 (volume : Measure V)
  let F₀ (v : V) := m v * f v
  have hpos : 0 < ρ - κ * t := hT.trans_le
    (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 hκ) ρ)
  obtain ⟨F, hF⟩ := exists_schwartz_mul_muKappa hpos f
  have heF : (F : V → ℝ) = F₀ := funext hF
  have hEnvelope (v : V) : ‖F v‖ ≤ SchwartzMap.seminorm ℝ 0 0 f *
      Real.exp (-((ρ - κ * t) * ‖v‖ ^ 2)) := by
    rw [hF, norm_mul, Real.norm_of_nonneg (muKappa_pos ρ κ t v).le, mul_comm]
    refine mul_le_mul (SchwartzMap.norm_le_seminorm ℝ f v) ?_
      (muKappa_pos ρ κ t v).le (apply_nonneg _ _)
    exact Real.exp_le_exp.mpr (by linarith only [hpos])
  have hN : N ≠ ⊤ := (f.memLp 2 (volume : Measure V)).eLpNorm_ne_top
  have hW : W₀ ≠ ⊤ := weightedVelocityEnergy_ne_top_ofSchwartz _ _
  have hrem₀ : eLpNorm f 2 (volume : Measure V) * W₀ ≤ U f h := hcontrol f h
  have hWU : N.toReal * W₀.toReal ≤ (U f h).toReal := by
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (hU f h) hrem₀
  have hD₀ : D₀ ≠ ⊤ := by
    obtain ⟨A', hA', hbound⟩ := exists_modified_background_differenceEnergy_le hK hβ hκ hT
    obtain ⟨B', hB', hcore⟩ := hK.exists_schwartz_energy_le_weightedSobolev
    have hE : nonIsotropicEnergy K h ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hcore h)
    have he := hbound t ht.2 f h
    exact ne_top_of_le_ne_top (by finiteness) he
  let A₀ (v : V) := m v * |f v|
  let B₀ (v : V) := m v * |f v - (|f v|)|
  have hm : Measurable m := by unfold m muKappa; fun_prop
  have hfa : Measurable (fun v => |f v|) :=
    continuous_abs.measurable.comp f.continuous.measurable
  have hAm : Measurable A₀ := hm.mul hfa
  have hBm : Measurable B₀ := hm.mul
    (continuous_abs.measurable.comp (f.continuous.measurable.sub hfa))
  have hA₀ (v : V) : 0 ≤ A₀ v := mul_nonneg (muKappa_pos _ _ _ _).le (abs_nonneg _)
  have hB₀ (v : V) : 0 ≤ B₀ v := mul_nonneg (muKappa_pos _ _ _ _).le (abs_nonneg _)
  have hsign (v : V) : F v = A₀ v - B₀ v := by
    rw [hF]
    dsimp only [m, A₀, B₀]
    rcases le_total 0 (f v) with hv | hv
    · simp [abs_of_nonneg hv]
    · rw [abs_of_nonpos hv, abs_of_nonpos (by linarith : f v - -f v ≤ 0)]
      ring
  have hDF : collisionDifferenceEnergyWith R A₀ h = D₀ := by
    unfold D₀ collisionDifferenceEnergyWith
    rw [hμ]
  have hEF : collisionDifferenceEnergyWith R B₀ h = E₀ := by
    unfold E₀ collisionDifferenceEnergyWith
    rw [hμ]
  have hE₀ : E₀ ≠ ⊤ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hD₀)
    unfold E₀ D₀ collisionDifferenceEnergyWith
    rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    refine lintegral_mono fun x => ?_
    have htwo (u : ℝ) : (2 : ℝ≥0∞) * ENNReal.ofReal u = ENNReal.ofReal (2 * u) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [htwo]
    apply ENNReal.ofReal_le_ofReal
    have h : |f x.1.2 - (|f x.1.2|)| ≤ 2 * |f x.1.2| :=
      (abs_sub _ _).trans_eq (by rw [abs_abs]; ring)
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (muKappa_pos _ _ _ _).le) (sq_nonneg _)).trans_eq (by ring)
  let E (ε : ℝ) := (collisionDifferenceEnergyWith (R.angularTruncation ε) A₀ h).toReal
  have hlim : Tendsto E (𝓝[>] 0) (𝓝 D₀.toReal) := by
    rw [← hDF]
    apply tendsto_collisionDifferenceEnergyWith_toReal hk hR.measurable_angular
      hAm hA₀ h.continuous.measurable
    rwa [hDF]
  have hcut ε : Cutoff.weakCollision (K.angularTruncation ε) F₀ h h =
      Cutoff.weakCollision (R.angularTruncation ε) (F : V → ℝ) h h := by
    rw [← heF]
    apply cutoffWeakCollision_congr_kin_of_pos
    · intro r hr
      exact (hK.kinetic_power r hr).trans (hkin r hr.le).symm
    · change (angularTruncation (fun _ θ => K.ang θ) ε 0) = _
      simp only [CollisionKernel.angularTruncation, hAng]
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ t f h h ≤
        -(1 / 2 : ℝ) * E ε + D₀.toReal / 4 +
          (D.toReal / 2 + A.toReal ^ 2 + B.toReal) * (U f h).toReal + E₀.toReal / 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    let J := R.angularTruncation ε
    let Q := Cutoff.weakCollision J (F : V → ℝ) h h
    let S₀ (q : V → ℝ) (x : Z) := q x.1.2 * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1) ^ 2
    have hi (q : V → ℝ) (hq : Measurable q) (hq₀ : ∀ v, 0 ≤ q v)
        (hqf : collisionDifferenceEnergyWith R q h ≠ ⊤) :
        Integrable (S₀ q) J.collisionMeasure := by
      have hS : Measurable (S₀ q) := by unfold S₀; fun_prop
      refine ⟨hS.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (ae_of_all _ fun x => mul_nonneg (hq₀ _) (sq_nonneg _))).2 ?_⟩
      exact (lintegral_mono' (collisionMeasure_angularTruncation_le R ε) le_rfl).trans_lt
        hqf.lt_top
    have hia := hi A₀ hAm hA₀ (hDF ▸ hD₀)
    have hib := hi B₀ hBm hB₀ (hEF ▸ hE₀)
    have he (q : V → ℝ) (hq₀ : ∀ v, 0 ≤ q v)
        (hi : Integrable (S₀ q) J.collisionMeasure) :
        (∫ x, S₀ q x ∂J.collisionMeasure) = (collisionDifferenceEnergyWith J q h).toReal := by
      have hn (x : Z) : 0 ≤ S₀ q x := mul_nonneg (hq₀ _) (sq_nonneg _)
      unfold collisionDifferenceEnergyWith
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),
        ENNReal.toReal_ofReal (integral_nonneg hn)]
    have heB : (∫ x, S₀ B₀ x ∂J.collisionMeasure) ≤ E₀.toReal := by
      rw [he B₀ hB₀ hib, ← hEF]
      exact ENNReal.toReal_mono (hEF ▸ hE₀)
        (lintegral_mono' (collisionMeasure_angularTruncation_le R ε) le_rfl)
    have hsplit := cutoffWeakCollision_schwartz_diagonal_split hR hk hkin hε hpos F h hEnvelope
    change 2 * Q = _ - ∫ x, S₀ F x ∂J.collisionMeasure at hsplit
    have hsplit' : (S₀ F) = fun x => S₀ A₀ x - S₀ B₀ x := by
      funext x
      simp only [S₀, hsign, sub_mul]
    rw [hsplit', integral_sub hia hib, he A₀ hA₀ hia] at hsplit
    simp_rw [hF] at hsplit
    have hcan' := hcan t ht.2 ε hε.le f h
    rw [← hAng] at hcan'
    have hC := ENNReal.toReal_mono (ENNReal.mul_ne_top hD (hU f h)) hcan'
    rw [toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_mul] at hC
    have hQ : Q ≤ -(1 / 2 : ℝ) * E ε + D.toReal / 2 * (U f h).toReal + E₀.toReal / 2 := by
      linarith only [hsplit, (abs_le.mp hC).2, heB]
    have hdiff := hcomp t ht ε hε f h h
    change ‖modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ t f h h -
      Cutoff.weakCollision (K.angularTruncation ε) F₀ h h‖ₑ ≤
        A * D₀ ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) * W₀ ^ (1 / 2 : ℝ) +
        B * N * W₀ ^ (1 / 2 : ℝ) * W₀ ^ (1 / 2 : ℝ) at hdiff
    rw [hcut ε] at hdiff
    have hC₁ : A * D₀ ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) * W₀ ^ (1 / 2 : ℝ) ≠ ⊤ :=
      by finiteness
    have hC₂ : B * N * W₀ ^ (1 / 2 : ℝ) * W₀ ^ (1 / 2 : ℝ) ≠ ⊤ := by finiteness
    have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hC₁, hC₂⟩) hdiff
    rw [toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_add hC₁ hC₂] at hh
    simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at hh
    have hYoung : A.toReal * √D₀.toReal * √N.toReal * √W₀.toReal ≤
        D₀.toReal / 4 + A.toReal ^ 2 * N.toReal * W₀.toReal := by
      have he := sq_nonneg (√D₀.toReal / 2 - A.toReal * √N.toReal * √W₀.toReal)
      ring_nf at he
      rw [Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg,
        Real.sq_sqrt ENNReal.toReal_nonneg] at he
      linarith only [he]
    have hrem := (abs_le.mp hh).2
    have hB' : B.toReal * N.toReal * √W₀.toReal * √W₀.toReal =
        B.toReal * N.toReal * W₀.toReal := by
      rw [mul_assoc (B.toReal * N.toReal), ← pow_two, Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [hB'] at hrem
    have hcoeff := mul_le_mul_of_nonneg_left hWU
      (show 0 ≤ A.toReal ^ 2 + B.toReal by positivity)
    nlinarith only [hQ, hYoung, hrem, hcoeff]
  have hfinal := le_of_tendsto_of_tendsto hq
    ((((tendsto_const_nhds.mul hlim).add_const _).add_const _).add_const _) hev
  linarith only [hfinal]

/-- The test-side branch of Lemma 4.6 for the angular limit. For
`γ > -3/2` the cancellation remainder uses only weighted L². -/
theorem exists_modified_diagonal_limit_le_dissipation_signed
    {K : CollisionKernel 3} {s γ ρ κ T s' : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T)
    (hs' : 0 < s') (hss' : s' < s) (hs'₃ : s' < 3 / 4)
    (hβ' : -(3 / 2 : ℝ) < γ + 2 * s') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ f h : S,
      ∀ q : ℝ, Tendsto (fun ε => modifiedCutoffWeakCollision (K.angularTruncation ε)
        ρ κ t f h h) (𝓝[>] 0) (𝓝 q) →
      let m := muKappa ρ κ t
      let D := collisionDifferenceEnergyWith K (fun v => m v * |f v|) h
      let E := collisionDifferenceEnergyWith K (fun v => m v * |f v - (|f v|)|) h
      let W := weightedVelocityEnergy (γ + 2 * s) h
      let H := (‖(WeightedBesselPotentialSpace.ofSchwartz (h.postcompCLM Complex.ofRealCLM) :
        WeightedBesselPotentialSpace V ℂ s' (γ / 2) 2)‖ₑ ^ 2)
      q ≤ -(1 / 4 : ℝ) * D.toReal + C * (eLpNorm f 2 (volume : Measure V)).toReal *
          (if -(3 / 2 : ℝ) < γ then W.toReal else H.toReal + W.toReal) + E.toReal / 2 := by
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by linarith
  let W (h : S) := weightedVelocityEnergy (γ + 2 * s) h
  let H (h : S) := ‖(WeightedBesselPotentialSpace.ofSchwartz (h.postcompCLM Complex.ofRealCLM) :
    WeightedBesselPotentialSpace V ℂ s' (γ / 2) 2)‖ₑ ^ 2
  let U (h : S) := if -(3 / 2 : ℝ) < γ then W h else H h + W h
  have hγW (h : S) : weightedVelocityEnergy γ h ≤ W h :=
    lintegral_mono fun v => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (bracket_rpow_mono (by linarith [hK.s_pos] : γ ≤ γ + 2 * s)) (sq_nonneg (h v)))
  have hcan : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ t ≤ T, ∀ ε ≥ 0, ∀ f h : S,
      ‖∫ v : V, h v ^ 2 * ∫ u : V, muKappa ρ κ t u * f u *
          cancellationKernel 3 (fun r θ => r ^ γ * K.ang θ) ε ‖v - u‖‖ₑ ≤
        D * eLpNorm f 2 (volume : Measure V) * U h := by
    by_cases hγ : -(3 / 2 : ℝ) < γ
    · obtain ⟨D, hD, hd⟩ := exists_enorm_muKappa_cancellation_le_l2 hK hγ hκ hT
      refine ⟨D, hD, fun t ht ε hε f h => ?_⟩
      simpa only [U, if_pos hγ] using
        (hd t ht ε hε f h).trans (mul_le_mul_right (hγW h) _)
    · obtain ⟨D, hD, hd⟩ := exists_enorm_muKappa_cancellation_le_test_sobolev hK
        (by linarith) hκ hT hs' hs'₃ hβ'.le
      refine ⟨D, hD, fun t ht ε hε f h => ?_⟩
      simpa only [U, H, if_neg hγ] using
        (hd t ht ε hε f h).trans (mul_le_mul_right (add_le_add le_rfl (hγW h)) _)
  obtain ⟨D, hD, hcan⟩ := hcan
  have hWfin (h : S) : W h ≠ ⊤ := weightedVelocityEnergy_ne_top_ofSchwartz _ _
  have hUfin (h : S) : U h ≠ ⊤ := by
    unfold U
    split_ifs
    · exact hWfin h
    · exact ENNReal.add_ne_top.mpr ⟨by finiteness, hWfin h⟩
  have hWU (h : S) : W h ≤ U h := by unfold U; split_ifs <;> simp [le_add_self]
  obtain ⟨C, hC, hb⟩ := exists_modified_diagonal_limit_le_of_cancellation hK hβ hκ hT₀ hT
    (fun f h => eLpNorm f 2 (volume : Measure V) * U h)
    (fun f h => ENNReal.mul_ne_top ((f.memLp 2 _).eLpNorm_ne_top) (hUfin h))
    (fun f h => mul_le_mul_right (hWU h) _) hD
    (fun t ht ε hε f h => (hcan t ht ε hε f h).trans_eq (mul_assoc _ _ _))
  refine ⟨C, hC, ?_⟩
  intro t ht f h q hq m D₀ E₀ W₀ H₀
  have he := hb t ht f h q hq
  rw [ENNReal.toReal_mul, ← mul_assoc] at he
  have heU : (U h).toReal =
      if -(3 / 2 : ℝ) < γ then W₀.toReal else H₀.toReal + W₀.toReal :=
    by
    unfold U
    split_ifs
    · rfl
    · exact ENNReal.toReal_add (by finiteness) (hWfin h)
  rw [← heU]
  exact he

/-- Dissipation for nonnegative Schwartz backgrounds. -/
theorem exists_modified_diagonal_limit_le_dissipation
    {K : CollisionKernel 3} {s γ ρ κ T s' : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T)
    (hs' : 0 < s') (hss' : s' < s) (hs'₃ : s' < 3 / 4)
    (hβ' : -(3 / 2 : ℝ) < γ + 2 * s') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ f h : S, (∀ v, 0 ≤ f v) →
      ∀ q : ℝ, Tendsto (fun ε => modifiedCutoffWeakCollision (K.angularTruncation ε)
        ρ κ t f h h) (𝓝[>] 0) (𝓝 q) →
      let m := muKappa ρ κ t
      let D := collisionDifferenceEnergyWith K (fun v => m v * f v) h
      let W := weightedVelocityEnergy (γ + 2 * s) h
      let H := (‖(WeightedBesselPotentialSpace.ofSchwartz (h.postcompCLM Complex.ofRealCLM) :
        WeightedBesselPotentialSpace V ℂ s' (γ / 2) 2)‖ₑ ^ 2)
      q ≤ -(1 / 4 : ℝ) * D.toReal + C * (eLpNorm f 2 (volume : Measure V)).toReal *
          (if -(3 / 2 : ℝ) < γ then W.toReal else H.toReal + W.toReal) := by
  obtain ⟨C, hC, hb⟩ := exists_modified_diagonal_limit_le_dissipation_signed
    hK hκ hT₀ hT hs' hss' hs'₃ hβ'
  refine ⟨C, hC, fun t ht f h hf q hq => ?_⟩
  simpa only [abs_of_nonneg (hf _), sub_self, abs_zero, mul_zero, zero_mul,
    ENNReal.ofReal_zero, collisionDifferenceEnergyWith, lintegral_zero,
    ENNReal.toReal_zero, zero_div, add_zero] using hb t ht f h q hq

/-- Lemma 4.6 on the Schwartz core, with both placements of the
Sobolev loss and the improved remainder for `γ > -3/2`. -/
theorem exists_modifiedWeakCollision_diagonal_le_dissipation_signed
    {K : CollisionKernel 3} {s γ ρ κ T s' : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T)
    (hs' : 0 < s') (hss' : s' < s) (hs'₃ : s' < 3 / 4)
    (hβ' : -(3 / 2 : ℝ) < γ + 2 * s') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ f h : S,
      let D := collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f v|) h
      let E := collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f v - (|f v|)|) h
      let W := (weightedVelocityEnergy (γ + 2 * s) h).toReal
      let N := (eLpNorm f 2 (volume : Measure V)).toReal
      let H := (‖(WeightedBesselPotentialSpace.ofSchwartz (h.postcompCLM Complex.ofRealCLM) :
        WeightedBesselPotentialSpace V ℂ s' (γ / 2) 2)‖ₑ ^ 2).toReal
      let B := ‖(BesselPotentialSpace.ofSchwartz (f.postcompCLM Complex.ofRealCLM) :
        BesselPotentialSpace V ℂ (2 * s') 2)‖
      modifiedWeakCollision K ρ κ t f h h ≤ -(1 / 4 : ℝ) * D.toReal +
        C * (if -(3 / 2 : ℝ) < γ then N * W else min (N * (H + W)) (B * W)) + E.toReal / 2 := by
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by linarith
  let W (h : S) := weightedVelocityEnergy (γ + 2 * s) h
  let B (f : S) := ‖(BesselPotentialSpace.ofSchwartz (f.postcompCLM Complex.ofRealCLM) :
    BesselPotentialSpace V ℂ (2 * s') 2)‖ₑ
  have hB (f : S) : eLpNorm f 2 (volume : Measure V) ≤ B f := by
    have he : eLpNorm (f.postcompCLM Complex.ofRealCLM : V → ℂ) 2 volume =
        eLpNorm f 2 volume := eLpNorm_congr_norm_ae (ae_of_all _ fun v => Complex.norm_real _)
    rw [← he, ← BesselPotentialSpace.enorm_ofSchwartz_zero]
    apply BesselPotentialSpace.enorm_le_enorm_of_le (by linarith : 0 ≤ 2 * s')
    simp only [BesselPotentialSpace.toDistribution_ofSchwartz]
  obtain ⟨D, hD, hcan⟩ := exists_enorm_muKappa_cancellation_le_background_sobolev
    hK hκ hT (show 0 < 2 * s' by linarith) (show 2 * s' < 3 / 2 by linarith) hβ'
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_modified_diagonal_limit_le_of_cancellation
    hK hβ hκ hT₀ hT (fun f h => B f * W h)
    (fun f h => ENNReal.mul_ne_top (by dsimp only [B]; finiteness)
      (weightedVelocityEnergy_ne_top_ofSchwartz _ _))
    (fun f h => mul_le_mul_left (hB f) _) hD (fun t ht ε hε f h => by
      refine (hcan t ht ε hε f h).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_right (lintegral_mono fun v => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (bracket_rpow_mono (by linarith : γ + 2 * s' ≤ γ + 2 * s))
          (sq_nonneg _))) _)
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_modified_diagonal_limit_le_dissipation_signed
    hK hκ hT₀ hT hs' hss' hs'₃ hβ'
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), ?_⟩
  intro t ht f h D₀ E₀ W₀ N₀ H₀ B₀
  have hlim := tendsto_modifiedWeakCollision hK hβ hκ hT₀ hT t ht f h h
  have h₁ := hb₁ t ht f h _ hlim
  have h₂ := hb₂ t ht f h _ hlim
  dsimp only at h₁
  rw [ENNReal.toReal_mul, toReal_enorm] at h₂
  change _ ≤ -(1 / 4 : ℝ) * D₀.toReal + C₂ * (B₀ * W₀) + E₀.toReal / 2 at h₂
  have hCmax : 0 ≤ max C₁ C₂ := hC₁.trans (le_max_left _ _)
  have hweak (u : ℝ) (hu : 0 ≤ u) : C₁ * u ≤ max C₁ C₂ * u :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hu
  by_cases hγ : -(3 / 2 : ℝ) < γ
  · rw [if_pos hγ] at h₁ ⊢
    have hc := hweak (N₀ * W₀) (by dsimp only [N₀, W₀]; positivity)
    change _ ≤ -(1 / 4 : ℝ) * D₀.toReal + C₁ * N₀ * W₀ + E₀.toReal / 2 at h₁
    linarith only [h₁, hc]
  · rw [if_neg hγ] at h₁ ⊢
    rw [mul_min_of_nonneg _ _ hCmax]
    have he (a b : ℝ) : -(1 / 4 : ℝ) * D₀.toReal + min a b + E₀.toReal / 2 =
        min (-(1 / 4 : ℝ) * D₀.toReal + a + E₀.toReal / 2)
          (-(1 / 4 : ℝ) * D₀.toReal + b + E₀.toReal / 2) := by
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab, min_eq_left (by linarith)]
      · rw [min_eq_right hba, min_eq_right (by linarith)]
    rw [he]
    refine le_min ?_ ?_
    · have hc := hweak (N₀ * (H₀ + W₀)) (by dsimp only [N₀, H₀, W₀]; positivity)
      change _ ≤
        -(1 / 4 : ℝ) * D₀.toReal + C₁ * N₀ * (H₀ + W₀) + E₀.toReal / 2 at h₁
      linarith only [h₁, hc]
    · have hc := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
        (by dsimp only [B₀, W₀]; positivity : 0 ≤ B₀ * W₀)
      linarith only [h₂, hc]

/-- Dissipation for nonnegative Schwartz backgrounds. -/
theorem exists_modifiedWeakCollision_diagonal_le_dissipation
    {K : CollisionKernel 3} {s γ ρ κ T s' : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T)
    (hs' : 0 < s') (hss' : s' < s) (hs'₃ : s' < 3 / 4)
    (hβ' : -(3 / 2 : ℝ) < γ + 2 * s') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ f h : S, (∀ v, 0 ≤ f v) →
      let D := collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * f v) h
      let W := (weightedVelocityEnergy (γ + 2 * s) h).toReal
      let N := (eLpNorm f 2 (volume : Measure V)).toReal
      let H := (‖(WeightedBesselPotentialSpace.ofSchwartz (h.postcompCLM Complex.ofRealCLM) :
        WeightedBesselPotentialSpace V ℂ s' (γ / 2) 2)‖ₑ ^ 2).toReal
      let B := ‖(BesselPotentialSpace.ofSchwartz (f.postcompCLM Complex.ofRealCLM) :
        BesselPotentialSpace V ℂ (2 * s') 2)‖
      modifiedWeakCollision K ρ κ t f h h ≤ -(1 / 4 : ℝ) * D.toReal +
        C * (if -(3 / 2 : ℝ) < γ then N * W else min (N * (H + W)) (B * W)) := by
  obtain ⟨C, hC, hb⟩ := exists_modifiedWeakCollision_diagonal_le_dissipation_signed
    hK hκ hT₀ hT hs' hss' hs'₃ hβ'
  refine ⟨C, hC, fun t ht f h hf => ?_⟩
  simpa only [abs_of_nonneg (hf _), sub_self, abs_zero, mul_zero, zero_mul,
    ENNReal.ofReal_zero, collisionDifferenceEnergyWith, lintegral_zero,
    ENNReal.toReal_zero, zero_div, add_zero] using hb t ht f h

/-- Equation (4.10) for the non-cutoff modified collision pairing. -/
theorem exists_enorm_modifiedWeakCollision_diagonal_le
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T)
    (hT : 0 < ρ - κ * T) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ f h : S,
      ‖modifiedWeakCollision K ρ κ t f h h‖ₑ ≤
        C * eLpNorm f 2 (volume : Measure V) * nonIsotropicEnergy K h := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_enorm_modifiedCutoffWeakCollision_diagonal_le hK hβ hκ hT₀ hT
  refine ⟨C, hC, fun t ht f h => ?_⟩
  apply le_of_tendsto (tendsto_modifiedWeakCollision hK hβ hκ hT₀ hT t ht f h h).enorm
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hbound t ht ε hε f h

end KineticTheory.Boltzmann.AMUXY.ARMA
