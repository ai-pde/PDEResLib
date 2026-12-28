import PDEResLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.NonIsotropicSobolev
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.KineticBlocks.SchwartzRelativePower
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.WeakForm.SchwartzTruncation
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.SharpUpperBound
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.PowerCancellation
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.MaxwellKernel
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.TrilinearRange
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation

/-! # The Maxwell-molecule upper bound used in Lemma 2.13 -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal SchwartzMap Topology RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1
/-- The standard Maxwellian in dimension three. -/
local notation "M" => stdMaxwellian 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ s l 2`. -/
local notation "H" "[" s "," l "]" => WeightedBesselPotentialSpace V ℂ s l 2

/-- Convert the nonnegative cutoff collision energy to a real integral. -/
private theorem cutoff_collisionDifference_eq_integral {J : CollisionKernel 3}
    (hk : Measurable J.kin) (hj : Measurable J.ang) (g : V → ℝ) :
    let ν : Measure Z := (volume.prod volume).prod (sphereMeasure 3)
    let D (x : Z) := J.B (x.1.1 - x.1.2) x.2 * M x.1.2
    let F (x : Z) := (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2
    Measurable F → Integrable (fun x => D x * F x) ν →
    collisionDifferenceEnergyWith J M g = ENNReal.ofReal (∫ x, D x * F x ∂ν) := by
  intro ν D F hF hi
  have hD₀ (x : Z) : 0 ≤ D x := mul_nonneg (J.B_nonneg _ _) (stdMaxwellian_pos _).le
  unfold collisionDifferenceEnergyWith CollisionKernel.collisionMeasure
  have hB : Measurable (fun x : Z => ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2)) :=
    (J.measurable_B_comp hk hj (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hm : Measurable (fun x : Z => ENNReal.ofReal (M x.1.2 * F x)) :=
    ((show Measurable M from continuous_maxwellian.measurable).comp
      measurable_fst.snd |>.mul hF).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hB hm,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x =>
      mul_nonneg (hD₀ x) (sq_nonneg _))]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (J.B_nonneg _ _), ← mul_assoc]

/-- At a positive angular cutoff the Maxwell collision-difference square
is controlled by the weak pairing and a uniform cancellation remainder. -/
private theorem exists_cutoff_maxwell_difference_le
    {K : CollisionKernel 3} {s : ℝ} (hK : IsPowerLawNonCutoff K s 0) (hk : ∀ r, K.kin r = 1)
    (hfwd : ∀ t < 0, K.ang t = 0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ε ∈ Ioc 0 Real.pi, ∀ g : 𝓢(V, ℝ),
      collisionDifferenceEnergyWith (K.angularTruncation ε) M g ≤
        2 * ‖Cutoff.weakCollision (K.angularTruncation ε) M g g‖ₑ +
          C * weightedVelocityEnergy 0 g := by
  obtain ⟨A, hA⟩ := hK.exists_angular_tail_bound
  obtain ⟨C, hC, hcan⟩ := hA.exists_enorm_cancellationKernel_power_le hK.s_lt_one 0
  refine ⟨C, hC, fun ε hε g => ?_⟩
  let J := K.angularTruncation ε
  let ν : Measure Z := (volume.prod volume).prod (sphereMeasure 3)
  let D (x : Z) := J.B (x.1.1 - x.1.2) x.2 * M x.1.2
  let F (x : Z) := (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2
  let U (x : Z) := D x * g (postVel x.1.1 x.1.2 x.2) ^ 2
  let W (x : Z) := D x * g x.1.1 ^ 2
  have hd : 2 ≤ (3 : ℕ) := by decide
  have hkm : Measurable J.kin := by
    change Measurable K.kin
    rw [show K.kin = (fun _ => 1) from funext hk]
    exact measurable_const
  have hj : Measurable J.ang := K.measurable_angularTruncation_ang hK.measurable_angular ε
  have hg := g.continuous.measurable
  have hg₂ : Integrable (fun v => g v ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (g.memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero
  obtain ⟨hG, hL⟩ := hA.integrableOn_maxwellian_cancellationGain_loss hε
  have hMi : Integrable M (volume : Measure V) :=
    integrable_maxwellian (ρ := 1) (u := (0 : V)) (θ := 1) (by norm_num)
  obtain ⟨hiU, hiW, hUeq, hWeq⟩ := integrable_and_integral_maxwellian_gain_loss hd
    hK.measurable_angular K.ang_nonneg hfwd hε.1.le hMi (hg.pow_const 2) hg₂ hG hL
  have hDe (x : Z) : angularTruncation (fun _ t => K.ang t) ε ‖x.1.1 - x.1.2‖
      (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖) * M x.1.2 = D x := by
    simp [D, J, CollisionKernel.B, CollisionKernel.angularTruncation, hk, angularTruncation]
  simp only [hDe] at hiU hiW hUeq hWeq
  have hU : Integrable U ν := hiU
  have hW : Integrable W ν := hiW
  have hD₀ (x : Z) : 0 ≤ D x := mul_nonneg (J.B_nonneg _ _) (stdMaxwellian_pos _).le
  have hD : Measurable D := (J.measurable_B_comp hkm hj (by fun_prop) (by fun_prop)).mul
    (continuous_maxwellian.measurable.comp measurable_fst.snd)
  have hF : Measurable F := by dsimp only [F]; fun_prop
  have hi : Integrable (fun x => D x * F x) ν := by
    refine ((hU.add hW).const_mul 2).mono' (hD.mul hF).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hD₀ x) (sq_nonneg _))]
    change D x * F x ≤ 2 * (U x + W x)
    dsimp only [F, U, W]
    rw [← mul_add, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hD₀ x)
    nlinarith [sq_nonneg (g (postVel x.1.1 x.1.2 x.2) + g x.1.1)]
  have htr := cutoff_collisionDifference_eq_integral hkm hj g hF hi
  have hcancel :
      (∫ x : Z, D x * (g (postVel x.1.1 x.1.2 x.2) ^ 2 - g x.1.1 ^ 2) ∂ν) =
        (∫ w : V, M w) * (cancellationKernel 3 (fun _ t => K.ang t) ε 0 * ∫ w : V, g w ^ 2) := by
    simp_rw [mul_sub]
    change (∫ x, U x - W x ∂ν) = _
    rw [integral_sub hU hW, hUeq, hWeq, ← mul_sub, ← sub_mul, ← mul_sub,
      ← integral_sub hG hL]
    simp_rw [← cancellationIntegrand_eq_sub]
    rfl
  have hweak := Cutoff.integral_collisionDifference_sq_eq J M g
    continuous_maxwellian.measurable hg hkm hj hW hU
  change (∫ x, D x * F x ∂ν) = _ at hweak
  rw [hcancel] at hweak
  have hm : (∫ w : V, M w) = 1 := integral_stdMaxwellian
  have hsg : 0 ≤ ∫ w : V, g w ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hCanc : ‖cancellationKernel 3 (fun _ t => K.ang t) ε 0‖ₑ ≤ C := by
    simpa only [Real.rpow_zero, one_mul, ENNReal.ofReal_one, mul_one] using
      hcan ε hε.1.le 0 le_rfl
  have hInt : ENNReal.ofReal (∫ w : V, g w ^ 2) = weightedVelocityEnergy 0 g := by
    rw [ofReal_integral_eq_lintegral_ofReal hg₂ (Eventually.of_forall fun _ => sq_nonneg _)]
    simp only [weightedVelocityEnergy, Real.rpow_zero, one_mul]
  rw [htr, hweak, hm, one_mul]
  have hreal : cancellationKernel 3 (fun _ t => K.ang t) ε 0 * (∫ w : V, g w ^ 2) -
      2 * Cutoff.weakCollision J M g g ≤
      2 * |Cutoff.weakCollision J M g g| +
        |cancellationKernel 3 (fun _ t => K.ang t) ε 0| * (∫ w : V, g w ^ 2) := by
    linarith only [mul_le_mul_of_nonneg_right
      (le_abs_self (cancellationKernel 3 (fun _ t => K.ang t) ε 0)) hsg,
      neg_le_abs (Cutoff.weakCollision J M g g)]
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (abs_nonneg _), hInt]
  simp only [ENNReal.ofReal_ofNat, ← Real.norm_eq_abs, ofReal_norm]
  exact add_le_add_right (mul_le_mul_left hCanc _) _

/-- If `0 ≤ s`, then `weightedVelocityEnergy (2 * ℓ) g` is bounded above by
`‖(WeightedBesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM) : H[s, ℓ])‖ₑ ^ 2`. -/
private theorem weightedSchwartz_toL2_le {s : ℝ} (hs : 0 ≤ s) (ℓ : ℝ) (g : 𝓢(V, ℝ)) :
    weightedVelocityEnergy (2 * ℓ) g ≤
      ‖(WeightedBesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM) :
        H[s, ℓ])‖ₑ ^ 2 := by
  let U : H[s, ℓ] := WeightedBesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM)
  let f := SchwartzMap.smulLeftCLM ℂ (bracketWeight ℓ) (g.postcompCLM Complex.ofRealCLM)
  have he : ‖WeightedBesselPotentialSpace.toBessel U‖ₑ = ‖U‖ₑ :=
    (WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ s ℓ 2).enorm_map U
  have h := ENNReal.ofReal_le_ofReal (BesselPotentialSpace.norm_toL2_le hs
    (WeightedBesselPotentialSpace.toBessel U))
  rw [ofReal_norm, ofReal_norm, he] at h
  refine le_trans ?_ (pow_le_pow_left' h 2)
  rw [show WeightedBesselPotentialSpace.toBessel U = BesselPotentialSpace.ofSchwartz f
    from WeightedBesselPotentialSpace.toBessel_ofSchwartz _,
    BesselPotentialSpace.toL2_ofSchwartz, Lp.enorm_def,
    weightedVelocityEnergy_eq_eLpNorm_sq _ g.continuous.aestronglyMeasurable]
  apply pow_le_pow_left'
  rw [← eLpNorm_norm (fun v => bracket v ^ (2 * ℓ / 2) * g v)
      ((continuous_bracket_rpow _).mul g.continuous).aestronglyMeasurable,
    ← eLpNorm_norm (⇑(f.toLp 2 (volume : Measure V))) (Lp.aestronglyMeasurable _)]
  apply le_of_eq
  apply eLpNorm_congr_ae
  filter_upwards [SchwartzMap.coeFn_toLp f two_ne_zero (volume : Measure V)] with v hv
  simp only [hv, show 2 * ℓ / 2 = ℓ by ring]
  dsimp only [f]
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _)]
  simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, bracketWeight_eq,
    smul_eq_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]

/-- `Cutoff.weakCollision K f g (fun v => (h v : ℂ))` equals `((Cutoff.weakCollision K f g h : ℝ)
: ℂ)`. -/
private theorem cutoff_weakCollision_real (K : CollisionKernel 3) (f g h : V → ℝ) :
    Cutoff.weakCollision K f g (fun v => (h v : ℂ)) =
      ((Cutoff.weakCollision K f g h : ℝ) : ℂ) := by
  simp only [Cutoff.weakCollision, ← integral_complex_ofReal, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.real_smul, smul_eq_mul]

/-- Pass a cutoff bound into the collision energy using monotonicity in the cutoff. -/
private theorem collisionDifferenceEnergyWith_le_of_cutoffLimit
    {K : CollisionKernel 3} (hkm : Measurable K.kin) (hb : Measurable K.ang)
    (g : 𝓢(V, ℝ)) (hg : Measurable (g : V → ℝ)) {B L C N Q : ℝ≥0∞}
    (hQb : Q ≤ B * L * N) (hW0 : weightedVelocityEnergy 0 g ≤ N)
    (hlimQ : Tendsto (fun ε => ‖Cutoff.weakCollision (K.angularTruncation ε) M g g‖ₑ)
      (𝓝[>] 0) (𝓝 Q))
    (hcut : ∀ ε ∈ Ioc 0 Real.pi, ∀ g : 𝓢(V, ℝ),
      collisionDifferenceEnergyWith (K.angularTruncation ε) M g ≤
        2 * ‖Cutoff.weakCollision (K.angularTruncation ε) M g g‖ₑ +
          C * weightedVelocityEnergy 0 g) :
    collisionDifferenceEnergyWith K M g ≤ (2 * B * L + C) * N := by
  apply ENNReal.le_of_forall_pos_le_add
  intro η hη hfin
  have hη' : 0 < (η : ℝ≥0∞) := by exact_mod_cast hη
  have hlim' := ENNReal.Tendsto.const_mul (a := 2) hlimQ (Or.inr (by simp))
  have hlim'' := hlim'.add tendsto_const_nhds (b := C * weightedVelocityEnergy 0 g)
  have hlt : 2 * Q + C * weightedVelocityEnergy 0 g < (2 * B * L + C) * N + η := by
    refine lt_of_le_of_lt ?_ (ENNReal.lt_add_right hfin.ne hη'.ne')
    rw [add_mul]
    exact add_le_add (by simpa only [mul_assoc] using mul_le_mul_right hQb 2)
      (mul_le_mul_right hW0 _)
  have eventual := hlim''.eventually (eventually_lt_nhds hlt)
  apply collisionDifferenceEnergyWith_le_of_angularTruncation_le K hkm hb
    continuous_maxwellian.measurable hg
  intro ε hε
  have hnear : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < ε := mem_nhdsWithin_of_mem_nhds
    (eventually_lt_nhds hε.1)
  obtain ⟨δ, hδ' , hδ, hδ0⟩ := (eventual.and (hnear.and self_mem_nhdsWithin)).exists
  have hδ1 : 0 < δ := hδ0
  have hmono : (K.angularTruncation ε).collisionMeasure ≤
      (K.angularTruncation δ).collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    refine withDensity_mono (Eventually.of_forall fun x => ?_)
    dsimp only [CollisionKernel.B, CollisionKernel.angularTruncation, angularTruncation]
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact (h₂ (hδ.trans h₁)).elim
    · simp
    · simp
  exact (lintegral_mono' hmono le_rfl).trans
    ((hcut δ ⟨hδ1, hδ.le.trans hε.2⟩ g).trans hδ'.le)

/-- Maxwell molecules in Proposition 2.2. He (1.27) supplies the
weighted Sobolev bound on the collision pairing in AMUXY Lemma 2.13. -/
private theorem exists_maxwellSchwartz_energy_le_forward
    {K : CollisionKernel 3} {s : ℝ} (hK : IsPowerLawNonCutoff K s 0) (hk : ∀ r, K.kin r = 1)
    (hfwd : ∀ t < 0, K.ang t = 0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : 𝓢(V, ℝ),
      nonIsotropicEnergy K g ≤
        C * ‖(WeightedBesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM) :
          H[s, s])‖ₑ ^ 2 := by
  obtain ⟨A, hA⟩ := hK.exists_angular_tail_bound
  obtain ⟨C, hC, hcut⟩ := exists_cutoff_maxwell_difference_le hK hk hfwd
  obtain ⟨B, hB, hQ⟩ := hA.exists_enorm_weakCollision_maxwell_le
    (a := s) (b := s) hK.forward_supported hK.s_pos hK.s_lt_one (by ring) (fun r _ => hk r)
    (w₁ := s) (w₂ := s) (by ring)
  obtain ⟨D, hD, hsecond⟩ := hA.exists_lintegral_maxwellianDifferenceEnergy_le
    (γ := 0) hK.forward_supported (by decide) hK.s_pos.le hK.s_lt_one
    (by norm_num; linarith [hK.s_pos]) (fun r _ => (hk r).trans (Real.rpow_zero _).symm)
  let m := stdMaxwellianPowerRealSchwartz 3 1 (by norm_num)
  have hm (v : V) : m v = M v := by simp [m, stdMaxwellianPowerRealSchwartz_apply]
  let mW := SchwartzMap.smulLeftCLM ℝ (fun v : V => bracket v ^ (2 * s)) m
  have hmW (v : V) : mW v = bracket v ^ (2 * s) * M v := by
    have hw : (fun v : V => bracket v ^ (2 * s)).HasTemperateGrowth := by
      simp_rw [bracket_rpow_eq]
      fun_prop
    exact (SchwartzMap.smulLeftCLM_apply_apply hw m v).trans (congrArg _ (hm v))
  let L := eLpNorm (mW : V → ℝ) 1 volume
  have hL : L ≠ ⊤ := (mW.memLp 1 one_ne_zero volume).eLpNorm_ne_top
  have hkm : Measurable K.kin := by
    rw [show K.kin = (fun _ => 1) from funext hk]
    exact measurable_const
  refine ⟨2 * B * L + C + D, by finiteness, fun g => ?_⟩
  let G := g.postcompCLM Complex.ofRealCLM
  let N : ℝ≥0∞ := ‖(WeightedBesselPotentialSpace.ofSchwartz G : H[s, s])‖ₑ ^ 2
  let Q : ℂ := weakCollision K M g G
  have hs : max (-s) 0 = 0 := max_eq_right (by linarith [hK.s_pos])
  have hQb : ‖Q‖ₑ ≤ B * L * N := by
    have ht := hQ (m.postcompCLM Complex.ofRealCLM) G G
      (fun v => by simp) (fun v => by simp [G]) (fun v => by simp [G])
    simpa only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re,
      G, Q, hs, add_zero, ← hmW, hm, L, N, pow_two] using ht
  have hmoment : Integrable (fun p : V × V => M p.2 * g p.1 *
      ((1 : ℝ) * (‖p.1 - p.2‖ + ‖p.1 - p.2‖ ^ (2 * s)))) (volume.prod volume) := by
    have ha := integrable_schwartz_mul_schwartz_relative_rpow m g (γ := 1)
      (by rw [finrank_euclideanSpace_fin]; norm_num)
    have hb := integrable_schwartz_mul_schwartz_relative_rpow m g (γ := 2 * s)
      (by rw [finrank_euclideanSpace_fin]; push_cast; linarith [hK.s_pos])
    exact (ha.add hb).congr (Eventually.of_forall fun p =>
      by simp only [Pi.add_apply, mul_add, one_mul, hm, Real.rpow_one])
  have hlim := hA.tendsto_signedWeakCollision_angularTruncation_schwartz_test (by decide)
    hK.s_lt_one (show Measurable (fun _ : ℝ => (1 : ℝ)) from measurable_const)
    (show Measurable M from continuous_maxwellian.measurable).aemeasurable
    g.continuous.measurable.aemeasurable G hmoment
  have hlimQ : Tendsto (fun ε => ‖Cutoff.weakCollision (K.angularTruncation ε) M g g‖ₑ)
      (𝓝[>] 0) (𝓝 ‖Q‖ₑ) := by
    have hc (ε : ℝ) : Cutoff.signedWeakCollision (K.angularTruncation ε)
        (fun _ => 1) M g G = Cutoff.weakCollision (K.angularTruncation ε) M g G := by
      rw [Cutoff.weakCollision_eq_signedWeakCollision]
      exact congrArg (fun f => Cutoff.signedWeakCollision (K.angularTruncation ε) f M g G)
        (funext hk).symm
    have hq : signedWeakCollision K (fun _ => 1) M g G = Q := by
      dsimp only [Q]
      rw [weakCollision_eq_signedWeakCollision, funext hk]
    have he (ε : ℝ) : ‖Cutoff.signedWeakCollision (K.angularTruncation ε)
        (fun _ => 1) M g G‖ₑ = ‖Cutoff.weakCollision (K.angularTruncation ε) M g g‖ₑ := by
      rw [hc, show (G : V → ℂ) = fun v => (g v : ℂ) by
        funext v
        simp only [G, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply],
        cutoff_weakCollision_real, ← ofReal_norm, Complex.norm_real, ofReal_norm]
    simpa only [he, hq] using hlim.enorm
  have hW2 : weightedVelocityEnergy (2 * s) g ≤ N :=
    weightedSchwartz_toL2_le hK.s_pos.le s g
  have hW0 : weightedVelocityEnergy 0 g ≤ N :=
    (lintegral_mono fun v : V => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (bracket_rpow_mono (by linarith [hK.s_pos])) (sq_nonneg _)))
      |>.trans hW2
  have hfirst := collisionDifferenceEnergyWith_le_of_cutoffLimit hkm hK.measurable_angular g
    g.continuous.measurable hQb hW0 hlimQ hcut
  rw [nonIsotropicEnergy_eq_add, ← collisionDifferenceEnergyWith_stdMaxwellian, add_mul]
  exact add_le_add hfirst ((by
    simpa only [zero_add, maxwellianDifferenceEnergy, weightedVelocityEnergy]
      using hsecond g g.continuous.measurable :
      maxwellianDifferenceEnergy K g ≤ D * weightedVelocityEnergy (2 * s) g).trans
        (mul_le_mul_right hW2 D))

/-- Maxwellian Sobolev upper estimate for a kernel supported on the
forward hemisphere of the actual collision geometry. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_maxwellSchwartz_energy_le
    {K : CollisionKernel 3} {s : ℝ} (hK : IsPowerLawNonCutoff K s 0) (hk : ∀ r, K.kin r = 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : 𝓢(V, ℝ),
      nonIsotropicEnergy K g ≤
        C * ‖(WeightedBesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM) :
          H[s, s])‖ₑ ^ 2 := by
  obtain ⟨A, hA⟩ := hK.exists_angular_tail_bound
  obtain ⟨J, hj, hJ, hfwd, hpos, he⟩ :=
    hA.exists_forward_representative hK.forward_supported
  have hJf : IsForwardSupported J := by
    intro θ hθ
    exact hfwd _ (Real.cos_neg_of_pi_div_two_lt_of_lt
      hθ.1 (hθ.2.trans_lt (by linarith [Real.pi_pos])))
  have hJm (ε : ℝ) (hε : 0 < ε) :
      (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal (Real.sin θ * J.ang (Real.cos θ))) ≠ ⊤ := by
    by_cases hεπ : ε ≤ Real.pi
    · simpa only [show (3 - 2 : ℕ) = 1 by decide, pow_one] using
        ne_top_of_le_ne_top (by finiteness : (A : ℝ≥0∞) * ENNReal.ofReal (ε ^ (-2 * s)) ≠ ⊤)
          (hJ.lintegral_Ioc_le ε ⟨hε, hεπ⟩)
    · simp [Ioc_eq_empty (not_lt.mpr (lt_of_not_ge hεπ).le)]
  obtain ⟨b, hb, hb'⟩ := hK.grazing_asymptotic
  have hsmall : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ < Real.pi / 2 :=
    mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds (by positivity))
  have ha : Tendsto (fun θ => θ ^ (2 + 2 * s) * J.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b) := hb'.congr' (by
    filter_upwards [hsmall, self_mem_nhdsWithin] with θ hθ hθ₀
    have hθ' : 0 < θ := hθ₀
    rw [hpos _ (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ.le⟩)])
  have hJ' : IsPowerLawNonCutoff J s 0 := ⟨hK.s_pos, hK.s_lt_one, hK.neg_three_lt_gamma,
    hJf, hJ.measurable_ang, hJm, fun r hr => hj ▸ hK.kinetic_power r hr, ⟨b, hb, ha⟩⟩
  simpa only [nonIsotropicEnergy, he] using
    exists_maxwellSchwartz_energy_le_forward hJ' (fun r => hj ▸ hk r) hfwd

end KineticTheory.Boltzmann.AMUXY.JFA
