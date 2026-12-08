import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GaussianCollisionEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GaussianCrossEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GaussianDifferenceSource
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GaussianFromPolynomial
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GaussianUniqueness
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.PhaseWork
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.WeightedClass

/-! # Uniqueness in the nonnegative Gaussian branch -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V

theorem gaussianWeightedSlice_mul (r : ℝ) (W f : Phase → ℝ) (x v : V) :
    gaussianWeightedSlice r (fun z => W z * f z) x v =
      W (x, v) * gaussianWeightedSlice r f x v := by
  unfold gaussianWeightedSlice
  ring

theorem velocityEnergy_congr {f g : V → ℝ} (h : f =ᵐ[volume] g) (p : ℝ) :
    weightedVelocityEnergy p f = weightedVelocityEnergy p g :=
  lintegral_congr_ae (h.mono fun _ hv => by simp only [hv])

theorem ae_sections_of_ae_phase {K : CollisionKernel 3} (u : PlainCollisionGraph K)
    {f : Phase → ℝ} (hf : (plainFieldL2 K u : Phase → ℝ) =ᵐ[volume] f) :
    ∀ᵐ x : V, (((plainGraphSections K u) x).toL2 : V → ℝ) =ᵐ[volume] fun v => f (x, v) := by
  have hprod : (plainFieldL2 K u : Phase → ℝ) =ᵐ[(volume : Measure V).prod volume] f := hf
  have hf' := Measure.ae_ae_of_ae_prod hprod
  filter_upwards [ae_plainGraphSections_toL2 u, hf'] with x hx hy
  exact hx.trans hy

theorem exists_uniform_bound_lower_gaussian {T a r ρ₀ M : ℝ} (ha : 0 ≤ a) (hr : r < ρ₀)
    {F : ℝ → Phase → ℝ} (hF : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      VelocitySobolevBound a (gaussianWeightedSlice ρ₀ (F t) x) M) :
    ∃ N : ℝ, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      VelocitySobolevBound a (gaussianWeightedSlice r (F t) x) N := by
  obtain ⟨C, _, hLift⟩ := exists_weightedVelocitySobolev_of_gaussianSlice
    (ρ := r) (b := a) le_rfl hr 0
  refine ⟨C * M, hF.mono fun t ht => ht.mono fun x hx => ?_⟩
  obtain ⟨v, U, hv, hU, hN⟩ := hLift hx
  refine velocitySobolevBound_of_toL2_zero ha U ?_ hN
  simpa only [Real.rpow_zero, one_mul] using weightedRepresentation_of_distribution ha hv hU

theorem exists_velocityEnergy_toReal_le_damping
    {p ε A : ℝ} (hp : p < 2) (hε : 0 < ε) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : V → ℝ}, Measurable f → weightedVelocityEnergy 2 f ≠ ⊤ →
      A * (weightedVelocityEnergy p f).toReal ≤
        C * (weightedVelocityEnergy 0 f).toReal + ε * (weightedVelocityEnergy 2 f).toReal := by
  let η := ε / (A + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨C, hC, hD⟩ := exists_weightedVelocityEnergy_le_damping (p := p / 2) (by linarith) hη
  refine ⟨A * C, mul_nonneg hA hC, ?_⟩
  intro f hf h₂
  have h₀ := ne_top_of_le_ne_top h₂ (velocityEnergy_mono (by norm_num : (0 : ℝ) ≤ 2) f)
  have h := hD hf
  rw [show (2 : ℝ) * (p / 2) = p by ring] at h
  have h' := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hη.le, ENNReal.toReal_ofReal hC] at h'
  have hηA : A * η ≤ ε := by
    dsimp [η]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity : 0 < A + 1)).2 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h' hA,
    mul_le_mul_of_nonneg_right hηA (ENNReal.toReal_nonneg (a := weightedVelocityEnergy 2 f))]

set_option maxHeartbeats 800000 in
/-- Gaussian uniqueness against an order-2s solution when the nonnegative
reference has enough velocity regularity for the background diagonal bound. -/
theorem ae_eq_of_gaussian_nonnegative_of_background_order {K : CollisionKernel 3}
    {s γ m T ρ₀ ρ κ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ) (hβ₂ : γ + 2 * s < 2)
    (hsm : s ≤ m) (hm : -(3 / 2 : ℝ) < γ + m)
    (hT : 0 < T) (hκ : 0 < κ) (hρT : 0 < ρ - κ * T) (hρ : ρ < ρ₀)
    {F₀ : Phase → ℝ} {F G : ℝ → Phase → ℝ}
    (hf : IsWeakSolutionF K T F₀ F) (hg : IsWeakSolutionF K T F₀ G)
    (hF : HasGaussianVelocitySlices T m ρ₀ F)
    (hG : HasGaussianVelocitySlices T (2 * s) ρ₀ G)
    {M N : ℝ}
    (hFS : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      VelocitySobolevBound m (gaussianWeightedSlice ρ₀ (F t) x) M)
    (hGS : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      VelocitySobolevBound (2 * s) (gaussianWeightedSlice ρ₀ (G t) x) N)
    (hpos : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod (volume : Measure Phase), 0 ≤ F p.1 p.2)
    (h₀ : LocallyIntegrable (fun z => gaussianGauge ρ κ (0, z) * F₀ z) volume) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), F t =ᵐ[volume] G t := by
  let ν := volume.restrict (Ioo 0 T)
  let α : ℝ := 7 / 4
  let ℓ : ℝ := 1
  let W := phaseVelocityWeight α ℓ
  let β := γ + 2 * s
  let L := ℓ - γ / 2
  let w := L + max β 0
  let z := γ / 2 - ℓ
  let r := (ρ + ρ₀) / 2
  let r' := (r + ρ₀) / 2
  have hs := hK.s_pos.le
  have hs₂ : s ≤ 2 * s := by linarith
  have hα : 3 / 2 < α := by norm_num [α]
  have hα₀ : 0 ≤ α := by norm_num [α]
  have hz : -L = z := by dsimp [z, L]; ring
  have hr : ρ < r := by dsimp [r]; linarith
  have hrr' : r < r' := by dsimp [r', r]; linarith
  have hr' : r' < ρ₀ := by dsimp [r', r]; linarith
  let time := projIcc 0 T hT.le
  obtain ⟨C, hC, R, hR, hRep⟩ := exists_weightedVelocityGraphTest hK α ℓ hα₀
  have hfam := exists_measurable_modifiedWeakCollision_extension (ℓ := L) hK hγ hκ.le hT.le hρT
    (le_rfl : (0 : ℝ) ≤ 0) hs
  dsimp only at hfam
  rw [add_zero s, sub_zero s, hz] at hfam
  obtain ⟨A, hA, Γ, hΓ, hΓS, hΓmeas⟩ := hfam
  obtain ⟨Q, u₁, uΔ, UΔ, U₂, hQ, hEval, hSource, hTest⟩ :=
    exists_gaussianWeightedDifferenceSource hK hγ hT hκ.le hρT hρ hα hsm hs₂
      hA hC R hR hRep Γ hΓ hΓS (hΓmeas (continuous_projIcc.measurable.comp measurable_fst)) hF hG
  obtain ⟨u, p, q, hu, hp, hq, hEnergyRep, hEnergy⟩ :=
    exists_energy_of_weightedGaussianSource hK hT hκ.le hρT hρ hα hsm hs₂ hf hg hF hG h₀ hQ hTest
  have hd := (hF.mono_order hsm).sub (hG.mono_order hs₂)
  let H (t : ℝ) (z : Phase) := W z * (F - G) t z
  let I (t : ℝ) (z : Phase) := W z * H t z
  have hH := hd.mul_phaseVelocityWeight (ℓ := ℓ) hK.s_pos hK.s_lt_one hr' hα₀
  have hI := hH.mul_phaseVelocityWeight (ℓ := ℓ) hK.s_pos hK.s_lt_one hrr' hα₀
  obtain ⟨_, _, _, hHS⟩ := (hH.lower_gaussian hrr').2
  obtain ⟨_, _, _, hIS⟩ := hI.2
  obtain ⟨_, _, _, hDS⟩ := (hd.lower_gaussian (hrr'.trans hr')).2
  obtain ⟨M', hFS'⟩ := exists_uniform_bound_lower_gaussian (hs.trans hsm) (hrr'.trans hr') hFS
  obtain ⟨N', hGS'⟩ := exists_uniform_bound_lower_gaussian (by positivity) (hrr'.trans hr') hGS
  obtain ⟨_, _, lift⟩ := exists_weightedVelocitySobolev_of_gaussianSlice_uniform
    (ρ₁ := ρ - κ * T) (a := s) le_rfl hr 1
  have hγ₃ : -3 < γ := (max_lt_iff.mp hγ).1
  have hβ : -(3 / 2 : ℝ) < β := by dsimp [β]; linarith [(max_lt_iff.mp hγ).2]
  obtain ⟨d, hd₀, hds, hd₃, hdm, hdβ⟩ :=
    exists_diagonal_order_of_background_order hK.s_pos hγ₃ hβ hsm hm
  obtain ⟨_, c, hc, hcs, hcβ⟩ := exists_diagonal_commutator_orders hK.s_pos hK.s_lt_one hγ₃ hβ
  obtain ⟨C₁, hC₁, hB₁⟩ := exists_nonnegative_energyCollision_le_of_background_order
    (w := w) (z := z) (M := M') (ℓ := ℓ) hK hγ hκ.le hT.le hρT hr hα (by norm_num [ℓ])
    hsm hdm hd₀ hds hd₃ hdβ hc hcs hcβ
  obtain ⟨C₁', hC₁', hDamp⟩ :=
    exists_velocityEnergy_toReal_le_damping hβ₂ (half_pos hκ) hC₁
  obtain ⟨C₂, hC₂, hB₂⟩ := exists_crossCollision_le_gaussianSlices_of_order_two
    (w := w) (z := z) (M := N') (ℓ := ℓ) hK hγ hκ.le hT.le hρT hr
    hα₀ (by norm_num [α, ℓ]) (half_pos hκ)
  obtain ⟨C₀, hC₀, hTr⟩ := exists_inner_weightedTransport_le α ℓ
  let k := 2 * (C₀ + C₁' + C₂)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioo]⟩
  refine ae_eq_of_weightedGaussian_energyWork_le (k := fun _ => k)
    hT (hEnergyRep.mono fun _ ht => ht.1)
    hEnergy (integrable_const _) (integrable_gaussianGraphWork hK hQ hp hq hu)
    (ae_of_all _ fun _ => by dsimp [k]; positivity) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hEnergyRep, hEval, hSource,
    Measure.ae_ae_of_ae_prod hpos, hFS', hGS', hHS, hIS, hDS] with
    t ht hEn hQe hRe hP hFt hGt hHt hIt hDt
  have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have htt : (time t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem _ htI)
  have ht' : ρ - κ * t ∈ Icc (ρ - κ * T) ρ :=
    ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left htI.2 hκ.le) _,
      sub_le_self _ (mul_nonneg hκ.le htI.1)⟩
  have hΓt (a b c : S) := hΓS (time t) a b c
  simp only [htt] at hΓt
  have hqr : (q t : Phase → ℝ) =ᵐ[volume]
      (fun y => κ * (1 + ‖y.2‖ ^ 2) * plainFieldL2 K (u t) y) :=
    hEn.2.2.trans (hEn.1.symm.mono fun y hy => congrArg (fun a => κ * (1 + ‖y.2‖ ^ 2) * a) hy)
  have hFmeas : Measurable (F t) := hF.1.comp (measurable_const.prodMk measurable_id)
  have hGmeas : Measurable (G t) := hG.1.comp (measurable_const.prodMk measurable_id)
  have hHmeas : Measurable (H t) := by
    change Measurable (fun v => W v * (F t v - G t v))
    exact (contDiff_phaseVelocityWeight α ℓ).continuous.measurable.mul (hFmeas.sub hGmeas)
  have hsection : ∀ᵐ x : V, (((plainGraphSections K (u t)) x).toL2 : V → ℝ) =ᵐ[volume]
      gaussianWeightedSlice (ρ - κ * t) (H t) x := by
    refine (ae_sections_of_ae_phase (u t) hEn.1).mono fun x hx => hx.trans (ae_of_all _ fun v => ?_)
    exact (congrArg (W (x, v) * ·)
      (gaussianProfile_eq_gaussianWeightedSlice ρ κ (F - G) t x v)).trans
      (gaussianWeightedSlice_mul (ρ - κ * t) W ((F - G) t) x v).symm
  let d (x : V) := (plainGraphSections K (u t)) x
  let b₁ (x : V) := Γ (time t) (u₁ (t, x)) (UΔ (t, x)) (R x (d x))
  let b₂ (x : V) := Γ (time t) (uΔ (t, x)) (U₂ (t, x)) (R x (d x))
  let E (m : ℝ) (x : V) := (weightedVelocityEnergy m (d x).toL2).toReal
  have hPt : ∀ᵐ y ∂(volume : Measure V).prod volume, 0 ≤ F t y := hP
  have hb : ∀ᵐ x : V, b₁ x ≤ C₁' * E 0 x + (κ / 2) * E 2 x ∧
      b₂ x ≤ C₂ * E 0 x + (κ / 2) * E 2 x := by
    filter_upwards [hsection, hRe, Measure.ae_ae_of_ae_prod hPt, hFt, hGt, hHt, hIt, hDt] with
      x hx hrepr hxpos hFtx hGtx hHtx hItx hDtx
    let dₓ := d x
    let f₀ := gaussianWeightedSlice (ρ - κ * t) (F t) x
    let h₀ := gaussianWeightedSlice (ρ - κ * t) (H t) x
    have h₀W := gaussianWeightedSlice_mul (ρ - κ * t) W ((F - G) t) x
    have hi₀W := gaussianWeightedSlice_mul (ρ - κ * t) W (H t) x
    have hY : (weightedSobolevToL2 hs (R x dₓ).1 : V → ℂ) =ᵐ[volume]
        (fun v => ((bracket v ^ z * gaussianWeightedSlice (ρ - κ * t) (I t) x v : ℝ) : ℂ)) :=
      (hRep x dₓ).trans (hx.mono fun v hv =>
        congrArg (fun a => ((bracket v ^ z * a : ℝ) : ℂ))
          ((congrArg (W (x, v) * ·) hv).trans (hi₀W v).symm))
    obtain ⟨y, Z, hy, hZ, _⟩ := lift _ ht' hHtx.2
    have hE₂ : weightedVelocityEnergy 2 dₓ.toL2 ≠ ⊤ := by
      rw [velocityEnergy_congr hx]
      simpa only [mul_one] using weightedVelocityEnergy_ne_top_of_repr hs Z
        (weightedRepresentation_of_distribution hs hy hZ)
    constructor
    · have hxpos' : 0 ≤ᵐ[volume] f₀ :=
        hxpos.mono fun v hv => mul_nonneg (Real.exp_nonneg _) hv
      have hX := weightedRepresentation_of_distribution hs hrepr.2.1 hrepr.2.2.1
      exact (hB₁ t htI x hFmeas hHmeas hFtx hDtx.2 hHtx.2 hItx.2 hxpos' h₀W hi₀W
        (Γ (time t)) hΓt hrepr.1 hX hY).trans
        (by simpa only [← velocityEnergy_congr hx] using hDamp dₓ.measurable_toL2 hE₂)
    · obtain ⟨v, hv, hV⟩ := hrepr.2.2.2
      have hX := weightedRepresentation_of_distribution hs hv hV
      have hW := hx.trans (ae_of_all _ h₀W)
      have hWW (v : V) : gaussianWeightedSlice (ρ - κ * t) (I t) x v =
          W (x, v) ^ 2 * gaussianWeightedSlice (ρ - κ * t) ((F - G) t) x v := by
        rw [hi₀W, h₀W, pow_two, mul_assoc]
      exact hB₂ t htI x dₓ hDtx.2 hGtx hItx.2 hW hWW hE₂ (Γ (time t)) hΓt hrepr.2.1 hX hY
  simpa only [k, mul_assoc] using mul_le_mul_of_nonneg_left
    (gaussianGraphWork_le_of_spatialBounds hK hκ C₀ hTr (u t) (p t) (q t) (Q t)
      hEn.1 hEn.2.1 hqr (hQe (u t)).1 hC₁' hC₂ (half_pos hκ).le (half_pos hκ).le
      (by linarith) (hb.mono fun _ hx => hx.1) (hb.mono fun _ hx => hx.2))
    (by norm_num : (0 : ℝ) ≤ 2)

/-- The continuous representatives agree at every time. -/
theorem eq_of_gaussian_nonnegative_of_background_order {K : CollisionKernel 3} {s γ m T ρ₀ ρ κ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ) (hβ₂ : γ + 2 * s < 2)
    (hsm : s ≤ m) (hm : -(3 / 2 : ℝ) < γ + m)
    (hT : 0 < T) (hκ : 0 < κ) (hρT : 0 < ρ - κ * T) (hρ : ρ < ρ₀)
    {F₀ : Phase → ℝ} {F G : ℝ → Phase → ℝ}
    (hf : IsWeakSolutionF K T F₀ F) (hg : IsWeakSolutionF K T F₀ G)
    (hF : HasGaussianVelocitySlices T m ρ₀ F)
    (hG : HasGaussianVelocitySlices T (2 * s) ρ₀ G)
    (hFc : DistributionContinuous T F) (hGc : DistributionContinuous T G)
    {M N : ℝ}
    (hFS : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      VelocitySobolevBound m (gaussianWeightedSlice ρ₀ (F t) x) M)
    (hGS : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      VelocitySobolevBound (2 * s) (gaussianWeightedSlice ρ₀ (G t) x) N)
    (hpos : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod (volume : Measure Phase), 0 ≤ F p.1 p.2)
    (h₀ : LocallyIntegrable (fun z => gaussianGauge ρ κ (0, z) * F₀ z) volume) :
    ∀ t ∈ Icc 0 T, F t =ᵐ[volume] G t :=
  hFc.ae_eq_at_each_time hT hGc
    (ae_eq_of_gaussian_nonnegative_of_background_order hK hγ hβ₂ hsm hm hT hκ hρT hρ
      hf hg hF hG hFS hGS hpos h₀)

/-- The order-2s Gaussian comparison. -/
theorem eq_of_gaussian_nonnegative_order_two {K : CollisionKernel 3} {s γ T ρ₀ ρ κ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ) (hβ₂ : γ + 2 * s < 2)
    (hT : 0 < T) (hκ : 0 < κ) (hρT : 0 < ρ - κ * T) (hρ : ρ < ρ₀)
    {F₀ : Phase → ℝ} {F G : ℝ → Phase → ℝ}
    (hf : IsWeakSolutionF K T F₀ F) (hg : IsWeakSolutionF K T F₀ G)
    (hF : HasGaussianVelocitySlices T (2 * s) ρ₀ F)
    (hG : HasGaussianVelocitySlices T (2 * s) ρ₀ G)
    (hFc : DistributionContinuous T F) (hGc : DistributionContinuous T G)
    {M N : ℝ}
    (hFS : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      VelocitySobolevBound (2 * s) (gaussianWeightedSlice ρ₀ (F t) x) M)
    (hGS : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      VelocitySobolevBound (2 * s) (gaussianWeightedSlice ρ₀ (G t) x) N)
    (hpos : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod (volume : Measure Phase), 0 ≤ F p.1 p.2)
    (h₀ : LocallyIntegrable (fun z => gaussianGauge ρ κ (0, z) * F₀ z) volume) :
    ∀ t ∈ Icc 0 T, F t =ᵐ[volume] G t :=
  eq_of_gaussian_nonnegative_of_background_order hK hγ hβ₂ (by linarith [hK.s_pos])
    (by linarith [(max_lt_iff.mp hγ).2]) hT hκ hρT hρ hf hg hF hG hFc hGc hFS hGS hpos h₀

theorem locallyIntegrable_gaussianInitial_of_sliceBounds {ρ ρ₀ κ M : ℝ}
    {F₀ : Phase → ℝ} (hf₀ : Measurable F₀) (hρ : ρ ≤ ρ₀)
    (hF₀ : ∀ᵐ x : V, VelocitySobolevBound 0 (gaussianWeightedSlice ρ₀ F₀ x) M) :
    LocallyIntegrable (fun z => gaussianGauge ρ κ (0, z) * F₀ z) volume := by
  let f (z : Phase) := gaussianGauge ρ κ (0, z) * F₀ z
  let W := phaseVelocityWeight 2 0
  have hf : Measurable f :=
    ((contDiff_gaussianGauge ρ κ).continuous.measurable.comp
      (measurable_const.prodMk measurable_id)).mul hf₀
  have hw : MemLp (fun z => W z * f z) 2 volume := by
    apply memLp_mul_phaseVelocityWeight (by norm_num : (3 : ℝ) / 2 < 2) hf
      (M := ENNReal.ofReal M) ENNReal.ofReal_ne_top
    filter_upwards [hF₀] with x hx
    simp only [Real.rpow_zero, one_mul]
    refine (eLpNorm_mono fun v => ?_).trans (hx.eLpNorm_le le_rfl)
    simp only [f, gaussianGauge, gaussianWeightedSlice, bracket_sq, mul_zero, sub_zero,
      norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hρ (by positivity))) (abs_nonneg _)
  refine locallyIntegrable_iff.mpr fun U hU => ?_
  have hW : Continuous (fun z => (W z)⁻¹) :=
    (contDiff_phaseVelocityWeight 2 0).continuous.inv₀
      (fun z => (phaseVelocityWeight_pos 2 0 z).ne')
  obtain ⟨C, hC⟩ := hU.bddAbove_image hW.norm.continuousOn
  have hB : ∀ᵐ z ∂volume.restrict U, ‖(W z)⁻¹‖ ≤ C :=
    (ae_restrict_mem hU.measurableSet).mono fun z hz => hC (mem_image_of_mem _ hz)
  have hi := ((hw.locallyIntegrable (by norm_num)).integrableOn_isCompact hU).bdd_mul
    hW.measurable.aestronglyMeasurable hB
  exact hi.congr (ae_of_all _ fun z => by
    change (W z)⁻¹ * (W z * f z) = f z
    rw [← mul_assoc, inv_mul_cancel₀ (phaseVelocityWeight_pos 2 0 z).ne', one_mul])

/-- The nonnegative comparison in Theorem 4.1 for a reference of order m
with γ+m > -3/2 and a competing solution of order 2s. -/
theorem Etilde.eq_of_nonnegative_of_background_order {K : CollisionKernel 3} {s γ m T : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ) (hβ : γ + 2 * s < 2)
    (hsm : s ≤ m) (hm : -(3 / 2 : ℝ) < γ + m)
    (hT : 0 < T) {F₀ : Phase → ℝ} {F G : ℝ → Phase → ℝ} (h₀ : Etilde0 0 F₀)
    (hf : IsWeakSolutionF K T F₀ F) (hg : IsWeakSolutionF K T F₀ G)
    (hF : Etilde T m F) (hG : Etilde T (2 * s) G)
    (hpos : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod (volume : Measure Phase), 0 ≤ F p.1 p.2) :
    ∀ t ∈ Icc 0 T, F t =ᵐ[volume] G t := by
  obtain ⟨_, hFc, rF, hrF, M, hFS⟩ := hF
  obtain ⟨_, hGc, rG, hrG, N, hGS⟩ := hG
  obtain ⟨hm₀, r₀, hr₀, A, hF₀⟩ := h₀
  have hs₂ : 0 ≤ 2 * s := by linarith [hK.s_pos]
  let rmin := min r₀ (min rF rG)
  let r := rmin / 2
  let ρ := r / 2
  let κ := ρ / (2 * T)
  have hmin : 0 < rmin := lt_min hr₀ (lt_min hrF hrG)
  have hr : 0 < r := half_pos hmin
  have hρ : 0 < ρ := half_pos hr
  have hrF' : r < rF := (show r < rmin by dsimp [r]; linarith).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hrG' : r < rG := (show r < rmin by dsimp [r]; linarith).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  have hρ₀ : ρ ≤ r₀ := (show ρ ≤ rmin by dsimp [ρ, r]; linarith).trans (min_le_left _ _)
  obtain ⟨M', hFS'⟩ := exists_uniform_bound_lower_gaussian (hK.s_pos.le.trans hsm) hrF' hFS
  obtain ⟨N', hGS'⟩ := exists_uniform_bound_lower_gaussian hs₂ hrG' hGS
  have hν : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioo]⟩
  have hClass {a : ℝ} (ha : 0 ≤ a) (P : ℝ → Phase → ℝ)
      (hP : Measurable (fun z : ℝ × Phase => P z.1 z.2))
      (B : ℝ) (hPS : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
        VelocitySobolevBound a (gaussianWeightedSlice r (P t) x) B) :
      HasGaussianVelocitySlices T a r P :=
    ⟨hP, B, fun _ => B, memLp_const _, hPS.mono fun _ ht => ht.mono fun _ hx =>
      ⟨hx.mono_order ha, hx⟩⟩
  have hκ : 0 < κ := div_pos hρ (by positivity)
  have hκT : κ * T = ρ / 2 := by dsimp [κ]; field_simp
  exact eq_of_gaussian_nonnegative_of_background_order hK hγ hβ hsm hm hT hκ (by rw [hκT]; linarith)
    (by dsimp [ρ]; linarith) hf hg (hClass (hK.s_pos.le.trans hsm) F hf.2.1 M' hFS')
    (hClass hs₂ G hg.2.1 N' hGS')
    hFc hGc hFS' hGS' hpos (locallyIntegrable_gaussianInitial_of_sliceBounds hm₀ hρ₀ hF₀)

/-- Two weak solutions in the Gaussian order-`2s` class coincide when the
first solution is nonnegative. This is the order-`2s` comparison in Theorem 4.1. -/
theorem Etilde.eq_of_nonnegative_order_two {K : CollisionKernel 3} {s γ T : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ) (hβ : γ + 2 * s < 2)
    (hT : 0 < T) {F₀ : Phase → ℝ} {F G : ℝ → Phase → ℝ} (h₀ : Etilde0 0 F₀)
    (hf : IsWeakSolutionF K T F₀ F) (hg : IsWeakSolutionF K T F₀ G)
    (hF : Etilde T (2 * s) F) (hG : Etilde T (2 * s) G)
    (hpos : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod (volume : Measure Phase), 0 ≤ F p.1 p.2) :
    ∀ t ∈ Icc 0 T, F t =ᵐ[volume] G t :=
  Etilde.eq_of_nonnegative_of_background_order hK hγ hβ (by linarith [hK.s_pos])
    (by linarith [(max_lt_iff.mp hγ).2]) hT h₀ hf hg hF hG hpos

/-- The nonnegative comparison in Proposition 4.10 on the slab where its
Gaussian is positive. The weak solutions agree as spacetime equivalence classes. -/
theorem ae_eq_of_polynomial_nonnegative {K : CollisionKernel 3} {s γ T ρ κ m w M N A : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ) (hβ : γ + 2 * s < 2)
    (hsm : s ≤ m) (hm : -(3 / 2 : ℝ) < γ + m)
    (hT : 0 < T) (hκ : 0 ≤ κ) (hρT : 0 < ρ - κ * T) (hw : 0 ≤ w)
    {g₀ : Phase → ℝ} {F G : ℝ → Phase → ℝ}
    (hf : IsWeakGaussianSolution K T ρ κ g₀ F) (hg : IsWeakGaussianSolution K T ρ κ g₀ G)
    (h₀ : ∀ᵐ x : V, WeightedVelocitySobolevBound 0 w (fun v => g₀ (x, v)) A)
    (hF : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      WeightedVelocitySobolevBound m w (fun v => F t (x, v)) M)
    (hG : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      WeightedVelocitySobolevBound (2 * s) w (fun v => G t (x, v)) N)
    (hpos : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod (volume : Measure Phase), 0 ≤ F p.1 p.2) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), F t =ᵐ[volume] G t := by
  let σ := (ρ - κ * T) / 2
  let r := σ / 2
  let k := r / (2 * T)
  have hσ : 0 < σ := half_pos hρT
  have hσT : σ < ρ - κ * T := by dsimp [σ]; linarith
  have hr : 0 < r := half_pos hσ
  have hk : 0 < k := div_pos hr (by positivity)
  have hkT : k * T = r / 2 := by dsimp [k]; field_simp
  have hrT : 0 < r - k * T := by rw [hkT]; linarith
  let g₀' (z : Phase) := muKappa ρ κ 0 z.2 * g₀ z
  let F' (t : ℝ) (z : Phase) := muKappa ρ κ t z.2 * F t z
  let G' (t : ℝ) (z : Phase) := muKappa ρ κ t z.2 * G t z
  have hf' := hf.isWeakSolutionF
  have hg' := hg.isWeakSolutionF
  obtain ⟨C₀, _, hLift₀⟩ := exists_gaussianBound_of_polynomialSlice le_rfl hw hκ hσT
  obtain ⟨C₁, _, hLift₁⟩ := exists_gaussianBound_of_polynomialSlice
    (hK.s_pos.le.trans hsm) hw hκ hσT
  obtain ⟨C₂, _, hLift₂⟩ := exists_gaussianBound_of_polynomialSlice
    (show 0 ≤ 2 * s by linarith [hK.s_pos]) hw hκ hσT
  have hrσ : r < σ := by dsimp [r]; linarith
  have hInit := locallyIntegrable_gaussianInitial_of_sliceBounds (ρ := r) (κ := k) hf'.1 hrσ.le
    (h₀.mono fun _ hx => hLift₀ 0 ⟨le_rfl, hT.le⟩ hx)
  have hF' : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      VelocitySobolevBound m (gaussianWeightedSlice σ (F' t) x) (C₁ * M) := by
    filter_upwards [hF, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    exact ht.mono fun _ hx => hLift₁ t (Ioo_subset_Icc_self ht') hx
  have hG' : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      VelocitySobolevBound (2 * s) (gaussianWeightedSlice σ (G' t) x) (C₂ * N) := by
    filter_upwards [hG, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    exact ht.mono fun _ hx => hLift₂ t (Ioo_subset_Icc_self ht') hx
  haveI : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioo]⟩
  have hClass {a : ℝ} (ha : 0 ≤ a) (P : ℝ → Phase → ℝ)
      (hP : Measurable (fun y : ℝ × Phase => P y.1 y.2)) (B : ℝ)
      (hPS : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
        VelocitySobolevBound a (gaussianWeightedSlice σ (P t) x) B) :
      HasGaussianVelocitySlices T a σ P :=
    ⟨hP, B, fun _ => B, memLp_const _, hPS.mono fun _ ht => ht.mono fun _ hx =>
      ⟨hx.mono_order ha, hx⟩⟩
  have hPos' : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod (volume : Measure Phase), 0 ≤ F' p.1 p.2 :=
    hpos.mono fun p hp => mul_nonneg (muKappa_pos ρ κ p.1 p.2.2).le hp
  have he := ae_eq_of_gaussian_nonnegative_of_background_order hK hγ hβ hsm hm hT hk hrT hrσ
    hf' hg' (hClass (hK.s_pos.le.trans hsm) F' hf'.2.1 _ hF')
    (hClass (by linarith [hK.s_pos]) G' hg'.2.1 _ hG') hF' hG' hPos' hInit
  exact he.mono fun t ht => ht.mono fun z hz =>
    mul_left_cancel₀ (muKappa_pos ρ κ t z.2).ne' hz

end KineticTheory.Boltzmann.AMUXY.ARMA
