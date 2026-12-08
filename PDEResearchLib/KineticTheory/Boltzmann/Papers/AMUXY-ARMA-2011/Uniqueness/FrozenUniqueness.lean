import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.CoerciveClasses
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.FrozenParticleDiagonal
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.SpatialEnergyWeight

/-! # Uniqueness at the frozen Maxwellian gauge for hard potentials -/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ContDiff ENNReal RealInnerProductSpace SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff WeakSolutions

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "H" => PhaseL2 3 3
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "qM" => stdMaxwellianPowerRealSchwartz 3 (1 / 2) (by norm_num)

set_option maxHeartbeats 1600000 in
/-- The perturbative comparison for γ+2s≥2 in the fixed Gaussian gauge.
The spatial weight commutes with the collision form. -/
theorem exists_ae_eq_frozen_perturbative {K : CollisionKernel 3} {s γ T w₀ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ) (hβ : 2 ≤ γ + 2 * s)
    (hT : 0 < T) (hw₀ : 3 / 2 + (γ + 2 * s) < w₀) :
    ∃ ε > 0, ∀ {g₀ : Phase → ℝ} {F G : ℝ → Phase → ℝ},
      IsWeakGaussianSolution K T (1 / 4) 0 g₀ F →
      IsWeakGaussianSolution K T (1 / 4) 0 g₀ G →
      (∃ N : ℝ, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
        WeightedVelocitySobolevBound s w₀ (fun v => F t (x, v)) N ∧
          WeightedVelocitySobolevBound s w₀ (fun v => G t (x, v)) N) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
        eLpNorm (fun v => F t (x, v) - (frozenMaxwellianScale • qM) v) 2
          (volume : Measure V) ≤ ENNReal.ofReal ε) →
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), F t =ᵐ[volume] G t := by
  let ν := volume.restrict (Ioo 0 T)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioo]⟩
  let r : ℝ := 1 / 4
  let α : ℝ := 7 / 4
  let weight := spatialEnergyWeight α
  have hweight := contDiff_spatialEnergyWeight α
  let β := γ + 2 * s
  have hγ₀ : 0 ≤ γ := by linarith [hK.s_lt_one]
  let w := β - γ / 2
  let z := γ / 2 - 0
  have hw : 0 ≤ w := by dsimp [w, β]; linarith [hK.s_pos]
  have hw' : w ≤ w₀ := by dsimp [w, β]; linarith
  have hα : 3 / 2 < α := by norm_num [α]
  have hαw : α + 1 ≤ w₀ := by dsimp [α]; linarith
  have hr : 0 < r - 0 * T := by norm_num [r]
  obtain ⟨ε, C, hε, hC, hDiag⟩ := exists_frozenPerturbativeDiagonal_le (w := w) (z := z)
    hK hγ hT.le
  refine ⟨ε, hε, ?_⟩
  intro g₀ F G hf hg hBounds hSmall
  obtain ⟨N, hN⟩ := hBounds
  let D := F - G
  have hClass (f : ℝ → Phase → ℝ) (hm : Measurable (fun y : ℝ × Phase => f y.1 y.2))
      (h : ∀ᵐ t ∂ν, ∀ᵐ x : V, WeightedVelocitySobolevBound s w₀ (fun v => f t (x, v)) N) :
      HasPolynomialVelocitySlices T s w₀ f :=
    ⟨hm, ‖velocitySobolevInclusion hK.s_pos.le le_rfl‖ * N, fun _ => N, memLp_const _,
      h.mono fun _ ht => ht.mono fun _ hx => ⟨hx.mono hK.s_pos.le le_rfl, hx⟩⟩
  have hF := hClass F hf.2.1 (hN.mono fun _ ht => ht.mono fun _ hx => hx.1)
  have hG := hClass G hg.2.1 (hN.mono fun _ ht => ht.mono fun _ hx => hx.2)
  have hD := hF.sub hG
  obtain ⟨u, hu, hU⟩ := hD.exists_memLp_spatialEnergyGraph hK hα (by linarith [hK.s_pos])
    (by linarith)
  obtain ⟨A, hA, J, hJ, hRep⟩ := exists_spatialEnergyGraphTest hK α
  let R (x : V) := bracket x ^ (-α) • J
  have hR (x : V) (d : VelocityDissipationSpace K) : ‖R x d‖ ≤ A * bracket x ^ (-α) * ‖d‖ := by
    dsimp only [R, LinearMap.smul_apply]
    rw [norm_smul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
    exact (mul_le_mul_of_nonneg_left (hJ d) (bracket_rpow_nonneg _ _)).trans_eq (by ring)
  have hFam := exists_measurable_modifiedWeakCollision_extension (ℓ := -z)
    hK hγ le_rfl hT.le hr (le_rfl : (0 : ℝ) ≤ 0) hK.s_pos.le
  dsimp only at hFam
  have hwEq : -z + max (γ + 2 * s) 0 = w := by
    dsimp only [z, w, β]
    rw [max_eq_left (by linarith)]
    ring
  rw [add_zero s, sub_zero s, hwEq, neg_neg] at hFam
  obtain ⟨B, hB, Γ, hΓ, hΓS, hΓm⟩ := hFam
  let time := projIcc 0 T hT.le
  have htime : Measurable (fun p : ℝ × V => time p.1) :=
    continuous_projIcc.measurable.comp measurable_fst
  obtain ⟨Q₁, u₁, X, hQ₁, hQe₁, hRe₁, hTest₁⟩ := exists_polynomialModifiedCollisionSource
    (ℓ := 0) hK hγ hT le_rfl hr hα hw hB hA hweight R hR hRep Γ hΓ hΓS (hΓm htime)
    (hF.mono le_rfl hw') (hD.mono le_rfl hw')
  obtain ⟨Q₂, uΔ, Y, hQ₂, hQe₂, hRe₂, hTest₂⟩ := exists_polynomialModifiedCollisionSource
    (ℓ := 0) hK hγ hT le_rfl hr hα hw hB hA hweight R hR hRep Γ hΓ hΓS (hΓm htime)
    (hD.mono le_rfl hw') (hG.mono le_rfl hw')
  obtain ⟨MF, _, _, hFS⟩ := hF.2
  obtain ⟨MG, _, _, hGS⟩ := hG.2
  have hLF := hFS.mono fun _ ht => ht.mono fun _ hx => hx.1.eLpNorm_le le_rfl (hw.trans hw')
  have hLG := hGS.mono fun _ ht => ht.mono fun _ hx => hx.1.eLpNorm_le le_rfl (hw.trans hw')
  have hLocF := locallyIntegrable_of_ae_velocityL2_bound hf.2.1 ENNReal.ofReal_ne_top hLF
  have hLocG := locallyIntegrable_of_ae_velocityL2_bound hg.2.1 ENNReal.ofReal_ne_top hLG
  have hLoc₀ : LocallyIntegrable g₀ volume := by
    have he (z : Phase) :
        gaussianGauge (1 / 4) 0 (0, z) * (muKappa (1 / 4) 0 0 z.2 * g₀ z) = g₀ z := by
      rw [← mul_assoc, mul_comm (gaussianGauge _ _ _) (muKappa _ _ _ _),
        muKappa_mul_gaussianGauge, one_mul]
    simpa only [he] using hf.isWeakSolutionF.locallyIntegrable_gaussianInitial hT (1 / 4) 0
  have hSlices := (Measure.ae_prod_iff_ae_ae
    (measurableSet_le (measurable_slice_eLpNorm hf.2.1) measurable_const)).2 hLF |>.and
    ((Measure.ae_prod_iff_ae_ae
      (measurableSet_le (measurable_slice_eLpNorm hg.2.1) measurable_const)).2 hLG)
  have hEq := hasPhaseWeakEquation_weighted_gaussian_sub hK le_rfl hr
    (hf.hasPhaseWeakEquation_of_locallyIntegrable hLocF)
    (hg.hasPhaseWeakEquation_of_locallyIntegrable hLocG) hLoc₀ hLoc₀ hLocF hLocG
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hSlices weight hweight
  obtain ⟨MD, _, _, hDS⟩ := hD.2
  let M₁ := ‖velocitySobolevInclusion (a := 0) le_rfl hαw‖ * MD
  have hV := memLp_spatialEnergyWeight_polynomial (p := 1) hα hD.1
    (memLp_const (μ := ν) M₁) (hDS.mono fun _ ht => ht.mono fun _ hx => hx.1.mono le_rfl hαw)
  let τ (y : ℝ × Phase) := transportWeight weight y.2 * D y.1 y.2
  let Ct := 3 * ‖α‖
  obtain ⟨p, hp, hpRep, hτ⟩ := exists_spatialEnergyTransportField hD.1 hV
  let j : H →L[ℝ] StrongDual ℝ (PlainCollisionGraph K) := (plainCollisionTriple hK).j
  let Q : ℝ → StrongDual ℝ (PlainCollisionGraph K) := Q₁ + Q₂
  let P : ℝ → StrongDual ℝ (PlainCollisionGraph K) := Q + j ∘ p
  have hQ : MemLp Q 2 ν := memLp_source_add hQ₁ hQ₂
  have hpj : MemLp (j ∘ p) 2 ν := j.comp_memLp' hp
  have hP : MemLp P 2 ν := memLp_source_add hQ hpj
  have hInit : ((0 : H) : Phase → ℝ) =ᵐ[volume] (fun z => weight z * (g₀ - g₀) z) := by
    exact (Lp.coeFn_zero ℝ 2 (volume : Measure Phase)).trans
      (ae_of_all _ fun z => by simp only [Pi.zero_apply, Pi.sub_apply, sub_self, mul_zero])
  have hEnergy := ae_energy_eq_of_graph_source (u := u) (F := P) (u₀ := (0 : H))
    hK hT hEq hInit hu hP hU (fun φ η hη hηc hEnd => by
      let f := hK.smoothGraphLinear 0 0 0 φ
      have hη₂ : MemLp η 2 ν := (hη.continuous.memLp_of_hasCompactSupport hηc).restrict _
      have hI₁ := integrable_graphSource_mul hQ₁ f hη₂
      have hI₂ := integrable_graphSource_mul hQ₂ f hη₂
      have hI₃ := integrable_graphSource_mul (j.comp_memLp' hp) f hη₂
      simp only [zero_mul, mul_zero, integral_zero, sub_zero]
      let ψ := weightPhaseTest (separatedPhaseTest φ η hη hηc hEnd) weight hweight
      change compactModifiedCollision K r 0 (fun y => F y.1 y.2) (fun y => D y.1 y.2) ψ +
        compactModifiedCollision K r 0 (fun y => D y.1 y.2) (fun y => G y.1 y.2) ψ +
        (∫ t in Ioo 0 T, ∫ z, D t z * (transportWeight weight z *
          (separatedPhaseTest φ η hη hηc hEnd).toFun (t, z))) = _
      rw [show ψ = weightPhaseTest (separatedPhaseTest φ η hη hηc hEnd) weight hweight from rfl,
        hTest₁ φ η hη hηc hEnd, hTest₂ φ η hη hηc hEnd]
      rw [show (fun t => ∫ z, D t z * (transportWeight weight z *
          (separatedPhaseTest φ η hη hηc hEnd).toFun (t, z))) =
          (fun t => ∫ z, τ (t, z) * (separatedPhaseTest φ η hη hηc hEnd).toFun (t, z)) from
        funext fun t => integral_congr_ae (ae_of_all _ fun z => by dsimp only [τ]; ring),
        integral_separated_eq_graphSource hK hpRep φ hη hηc hEnd]
      change _ = ∫ t in Ioo 0 T, (Q₁ t f + Q₂ t f + j (p t) f) * η t
      simp only [add_mul]
      exact ((integral_add (hI₁.add hI₂) hI₃).trans
        (congrArg (fun k => k + ∫ t, j (p t) f * η t ∂ν) (integral_add hI₁ hI₂))).symm)
  have hWork : Integrable (fun t => P t (u t)) ν :=
    (hP.norm.integrable_mul hu.norm).mono'
    (ContinuousLinearMap.aestronglyMeasurable_comp₂
      (ContinuousLinearMap.id ℝ (StrongDual ℝ (PlainCollisionGraph K))) hP.1 hu.1)
    (ae_of_all _ fun t => (P t).le_opNorm (u t))
  obtain ⟨L, hL, hMoment⟩ := hK.exists_weightedVelocityEnergy_le
  let θ := 1 / (80 * (L.toReal + 1))
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  obtain ⟨C₀, hC₀, hDamp⟩ := exists_velocityEnergy_toReal_le_damping
    (p := 1) one_lt_two hθ (show 0 ≤ Ct by positivity)
  let C₂ := (1 / 80 : ℝ) + (A * B * (‖velocitySobolevInclusion (a := s) le_rfl hw'‖ * ‖N‖)) ^ 2 /
    (4 * (1 / 80))
  have hEf : ∀ᵐ t ∂ν, ‖plainFieldL2 K (u t)‖ ^ 2 = 2 * ∫ a in 0..t, P a (u a) := by
    simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] using hEnergy
  have hZero := ae_eq_zero_of_ae_energy_eq (k := fun _ => 2 * (C + C₂ + C₀)) hT
    hEf (integrable_const _) hWork (ae_of_all _ fun _ => by dsimp [C₂]; positivity)
  have hBound : ∀ᵐ t ∂ν, 2 * P t (u t) ≤ 2 * (C + C₂ + C₀) * ‖plainFieldL2 K (u t)‖ ^ 2 := by
    filter_upwards [hU, hpRep, hQe₁, hQe₂, hRe₁, hRe₂, hN, hSmall,
      ae_memLp_prodMk_left (by norm_num) hV, ae_restrict_mem measurableSet_Ioo] with
      t ht hpt hQ₁t hQ₂t hRe₁t hRe₂t hNt hst hVt hti
    let f := plainFieldL2 K (u t)
    let d (x : V) := (plainGraphSections K (u t)) x
    let b₁ (x : V) := Γ (time t) (u₁ (t, x)) (X (t, x)) (R x (d x))
    let b₂ (x : V) := Γ (time t) (uΔ (t, x)) (Y (t, x)) (R x (d x))
    let E (p : ℝ) (x : V) := (weightedVelocityEnergy p (fun v => f (x, v))).toReal
    have hfm : Measurable (f : Phase → ℝ) := (Lp.stronglyMeasurable f).measurable
    have hI₀ : Integrable (fun z : Phase => bracket z.2 ^ (0 : ℝ) * f z ^ 2) volume := by
      simpa only [Real.rpow_zero, one_mul] using (Lp.memLp f).integrable_sq
    have hV' : MemLp (fun z : Phase => bracket z.2 * f z) 2 volume := hVt.ae_eq
      (ht.symm.mono fun z hz => by
        have he : weight z * D t z = f z := hz
        change weight z * bracket z.2 ^ (1 : ℝ) * D t z = bracket z.2 * f z
        rw [Real.rpow_one, mul_comm (weight z), mul_assoc, he])
    have hI₁ : Integrable (fun z : Phase => bracket z.2 ^ (1 : ℝ) * f z ^ 2) volume := by
      refine (hV'.integrable_mul (Lp.memLp f)).congr (ae_of_all _ fun z => ?_)
      simp only [Pi.mul_apply, Real.rpow_one, pow_two, mul_assoc]
    obtain ⟨hE₀, he₀⟩ := integrable_spatial_velocityEnergy 0 hfm hI₀
    obtain ⟨hE₁, he₁⟩ := integrable_spatial_velocityEnergy 1 hfm hI₁
    have hNorm : (∫ x, E 0 x) = ‖f‖ ^ 2 := by
      rw [he₀, ← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [Real.rpow_zero, one_mul, pow_two, Real.inner_apply]
    have hTr : ⟪p t, f⟫ ≤ Ct * ∫ x, E 1 x := by
      rw [he₁, L2.inner_def, ← integral_const_mul]
      rw [show (fun z : Phase => ⟪p t z, f z⟫) = (p t : Phase → ℝ) * (f : Phase → ℝ) from
        funext fun z => by simp [mul_comm]]
      apply integral_mono_ae ((Lp.memLp (p t)).integrable_mul (Lp.memLp f)) (hI₁.const_mul Ct)
      filter_upwards [hpt, ht] with z hpz hz
      have he : weight z * D t z = f z := hz.symm
      have he' : weight z * bracket z.2 ^ (1 : ℝ) * D t z = bracket z.2 * f z := by
        rw [Real.rpow_one, mul_comm (weight z), mul_assoc, he]
      have h := hτ t z
      change ‖τ (t, z)‖ ≤ Ct * ‖weight z * bracket z.2 ^ (1 : ℝ) * D t z‖ at h
      change p t z = τ (t, z) at hpz
      rw [← hpz, he', norm_mul, Real.norm_of_nonneg (bracket_pos _).le] at h
      change p t z * f z ≤ Ct * (bracket z.2 ^ (1 : ℝ) * f z ^ 2)
      calc
        _ ≤ ‖p t z * f z‖ := le_abs_self _
        _ = ‖p t z‖ * ‖f z‖ := norm_mul _ _
        _ ≤ (Ct * (bracket z.2 * ‖f z‖)) * ‖f z‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
        _ = _ := by
          have hsq : ‖f z‖ * ‖f z‖ = f z ^ 2 := by rw [← pow_two, Real.norm_eq_abs, sq_abs]
          rw [Real.rpow_one, ← hsq]
          ring
    have hPoint : ∀ᵐ x : V, b₁ x + b₂ x + Ct * E 1 x ≤ (C + C₂ + C₀) * E 0 x := by
      filter_upwards [ae_plainGraphSections_toL2 (u t), ae_sections_of_ae_phase (u t) ht,
        hRe₁t, hRe₂t, hNt, hst] with x hx hv hx₁ hx₂ hxN hxSmall
      let v := (d x).toL2
      let a := bracket x ^ (-α)
      obtain ⟨g, hg, hX⟩ := hx₁.2
      obtain ⟨g₂, hg₂, hY⟩ := hx₂.2
      have hv' : v = a • g := Lp.ext (hv.trans ((Lp.coeFn_smul a g).trans
        (hg.const_smul a)).symm)
      have hv'' : v = a • uΔ (t, x) := by rw [hv', Lp.ext (hg.trans hx₂.1.symm)]
      let U := a • X (t, x)
      have hU' : U.1.toDistribution =
          ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) : TemperedDistribution V ℂ) := by
        rw [hv']
        change ((a : ℂ) • (X (t, x)).1).toDistribution = _
        simp only [WeightedBesselPotentialSpace.toDistribution_smul, hX,
          ← Lp.toTemperedDistributionCLM_apply, map_smul, ContinuousLinearMap.map_smul_of_tower]
        exact algebraMap_smul ℂ a _
      have hZ' : (J (d x)).1.toDistribution = U.1.toDistribution := by
        have hwz : z ≤ w := by dsimp [z, w, β]; linarith [hK.s_pos]
        let Z := velocitySobolevInclusion (a := s) le_rfl hwz U
        have hZd := (toDistribution_velocitySobolevInclusion (a := s) le_rfl hwz U).trans hU'
        have hZ := weightedRepresentation_of_distribution hK.s_pos.le EventuallyEq.rfl hZd
        have hJ' := hRep 0 (d x)
        simp only [bracket_zero, Real.one_rpow, one_smul, spatialEnergyWeight, one_mul] at hJ'
        have he : J (d x) = Z := weightedSobolevToL2_real_injective hK.s_pos.le
          (Lp.ext (hJ'.trans hZ.symm))
        rw [he, toDistribution_velocitySobolevInclusion]
      have hSmall' : ‖u₁ (t, x) - (frozenMaxwellianScale • qM).toLp 2 volume‖ ≤ ε := by
        rw [← ENNReal.ofReal_le_ofReal_iff hε.le, ofReal_norm, Lp.enorm_def]
        refine (eLpNorm_congr_ae ?_).le.trans hxSmall
        exact (Lp.coeFn_sub _ _).trans
          (hx₁.1.sub ((frozenMaxwellianScale • qM).coeFn_toLp 2 volume))
      have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self hti
      have he : (time t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem hT.le htI)
      have hΓt (a b c : S) := hΓS (time t) a b c
      simp only [he] at hΓt
      have hB₁ := modifiedDiagonal_le_of_compact_family hK (r := w)
        le_rfl (by dsimp [z, w, β]; linarith [hK.s_pos])
        (by dsimp [w, β]; linarith [hK.s_pos]) (p := 0) (by simpa only [zero_div] using hw)
        (fun f : S => f) (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ s w)
        (Γ (time t) (u₁ (t, x))) (hDiag t htI _ hΓt _ hSmall')
        (d x).measurable_toL2 EventuallyEq.rfl U U (J (d x)) hU' rfl hZ'
      have hB₁' : b₁ x = Γ (time t) (u₁ (t, x)) U (J (d x)) := by
        simp only [b₁, R, a, U, LinearMap.smul_apply, map_smul, smul_apply]
      rw [← hB₁'] at hB₁
      have hY' := norm_le_of_same_repr (Y (t, x)) hg₂ hY (hxN.2.mono le_rfl hw')
      have hY'' := hY'.trans (mul_le_mul_of_nonneg_left (le_abs_self N)
        (norm_nonneg (velocitySobolevInclusion (a := s) le_rfl hw')))
      have hB₂ := phaseCross_le_graphEnergy (ε := 1 / 80) (by norm_num) (d x)
        (A := A * B * (‖velocitySobolevInclusion (a := s) le_rfl hw'‖ * ‖N‖))
        (q := b₂ x) (by
          have h := hΓ (time t) (uΔ (t, x)) (Y (t, x)) (R x (d x))
          refine (le_abs_self _).trans (h.trans ?_)
          rw [show (d x).toL2 = a • uΔ (t, x) from hv'', norm_smul,
            Real.norm_of_nonneg (show 0 ≤ a from bracket_rpow_nonneg _ _)]
          calc
            _ ≤ B * ‖uΔ (t, x)‖ * (‖velocitySobolevInclusion (a := s) le_rfl hw'‖ * ‖N‖) *
                (A * bracket x ^ (-α) * ‖d x‖) := by
              gcongr <;> first | exact hR x (d x) | exact hY''
            _ = _ := by dsimp only [a]; ring)
      have hV' := hMoment (d x).measurable_toL2
      have hFin : weightedVelocityEnergy β v ≠ ⊤ :=
        ne_top_of_le_ne_top (by have := (d x).finite_dissipation; finiteness) hV'
      have hFin₂ := ne_top_of_le_ne_top hFin (velocityEnergy_mono hβ v)
      have hTV := hDamp (d x).measurable_toL2 hFin₂
      have hVreal :
          (weightedVelocityEnergy 2 v).toReal ≤ L.toReal * (nonIsotropicEnergy K v).toReal :=
        (ENNReal.toReal_mono hFin (velocityEnergy_mono hβ v)).trans
          ((ENNReal.toReal_mono (by have := (d x).finite_dissipation; finiteness) hV').trans_eq
            ENNReal.toReal_mul)
      have hθL : θ * L.toReal ≤ 1 / 80 := by
        dsimp only [θ]
        rw [one_div, inv_mul_eq_div]
        exact (div_le_iff₀ (by positivity)).mpr (by ring_nf; linarith)
      have hAbs : θ * (weightedVelocityEnergy 2 v).toReal ≤
          (1 / 80 : ℝ) * (nonIsotropicEnergy K v).toReal :=
        (mul_le_mul_of_nonneg_left hVreal hθ.le).trans (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hθL ENNReal.toReal_nonneg)
      dsimp only [E, C₂]
      change b₁ x + b₂ x + Ct * (weightedVelocityEnergy 1 (fun v => f (x, v))).toReal ≤ _
      rw [← velocityEnergy_congr hx 1, ← velocityEnergy_congr hx 0]
      dsimp only [v] at hAbs
      linarith only [hB₁, hB₂, hTV, hAbs]
    have hInt₁ : Integrable b₁ volume := (hQ₁t (u t)).1
    have hInt₂ : Integrable b₂ volume := (hQ₂t (u t)).1
    have hPhase := integral_mono_ae ((hInt₁.add hInt₂).add (hE₁.const_mul Ct))
      (hE₀.const_mul (C + C₂ + C₀)) hPoint
    change (∫ x, b₁ x + b₂ x + Ct * E 1 x) ≤ ∫ x, (C + C₂ + C₀) * E 0 x at hPhase
    have hQeq₁ : Q₁ t (u t) = ∫ x, b₁ x := (hQ₁t (u t)).2
    have hQeq₂ : Q₂ t (u t) = ∫ x, b₂ x := (hQ₂t (u t)).2
    have hSum : (∫ x, b₁ x + b₂ x + Ct * E 1 x) =
        ((∫ x, b₁ x) + ∫ x, b₂ x) + Ct * ∫ x, E 1 x := by
      exact (integral_add (hInt₁.add hInt₂) (hE₁.const_mul Ct)).trans
        (congrArg₂ (· + ·) (integral_add hInt₁ hInt₂) (integral_const_mul _ _))
    rw [hSum, integral_const_mul, hNorm, ← hQeq₁, ← hQeq₂] at hPhase
    have hP' : P t (u t) = (Q₁ t (u t) + Q₂ t (u t)) + ⟪p t, f⟫ := rfl
    rw [hP']
    nlinarith only [hPhase, hTr]
  filter_upwards [hU, hZero hBound] with t ht hzt
  rw [hzt] at ht
  filter_upwards [ht, Lp.coeFn_zero ℝ 2 (volume : Measure Phase)] with y hy hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hy.symm.trans hz)).resolve_left
    (bracket_rpow_pos y.1 _).ne')

/-- The hard part of Theorem 4.3 in physical variables. -/
theorem exists_eq_of_hard_perturbative {K : CollisionKernel 3} {s γ T w : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ) (hβ : 2 ≤ γ + 2 * s)
    (hT : 0 < T) (hw : 3 / 2 + (γ + 2 * s) < w) :
    ∃ ε > 0, ∀ {F₀ : Phase → ℝ} {F G f g : ℝ → Phase → ℝ},
      IsWeakSolutionF K T F₀ F → IsWeakSolutionF K T F₀ G →
      DistributionContinuous T F → DistributionContinuous T G →
      (∀ t z, F t z = stdMaxwellian 3 z.2 + Real.sqrt (stdMaxwellian 3 z.2) * f t z) →
      (∀ t z, G t z = stdMaxwellian 3 z.2 + Real.sqrt (stdMaxwellian 3 z.2) * g t z) →
      (∃ N : ℝ, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
        WeightedVelocitySobolevBound s w (fun v => f t (x, v)) N ∧
          WeightedVelocitySobolevBound s w (fun v => g t (x, v)) N) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
        eLpNorm (fun v => f t (x, v)) 2 volume ≤ ENNReal.ofReal ε) →
      ∀ t ∈ Icc 0 T, F t =ᵐ[volume] G t := by
  obtain ⟨ε, hε, hCompare⟩ := exists_ae_eq_frozen_perturbative hK hγ hβ hT hw
  let c := frozenMaxwellianScale
  have hc := frozenMaxwellianScale_pos
  refine ⟨ε / c, div_pos hε hc, ?_⟩
  intro F₀ F G f g hf hg hFc hGc hF hG hN hS
  have hGauge {P p : ℝ → Phase → ℝ}
      (h : ∀ t z, P t z = stdMaxwellian 3 z.2 + Real.sqrt (stdMaxwellian 3 z.2) * p t z)
      (t : ℝ) (z : Phase) : gaussianProfile (1 / 4) 0 P t z = c * (qM z.2 + p t z) := by
    have he : qM z.2 = Real.sqrt (stdMaxwellian 3 z.2) := by
      rw [stdMaxwellianPowerRealSchwartz_apply, Real.sqrt_eq_rpow]
    have hq' : gaussianGauge (1 / 4) 0 (t, z) * qM z.2 = c := by
      rw [he, sqrt_maxwellian_eq_scaled_frozenGauge t z.2, ← mul_assoc, mul_comm
        (gaussianGauge _ _ _) c, mul_assoc, mul_comm (gaussianGauge _ _ _) (muKappa _ _ _ _),
        muKappa_mul_gaussianGauge, mul_one]
    rw [gaussianProfile, h, ← he, ← Real.sq_sqrt (stdMaxwellian_pos z.2).le, ← he]
    rw [pow_two, ← mul_add, ← mul_assoc, hq']
  let U := WeightedBesselPotentialSpace.ofRealSchwartzₗ s w qM
  have hq : WeightedVelocitySobolevBound s w (qM : V → ℝ) ‖U‖ :=
    ⟨(qM).toLp 2 volume, U, (qM).coeFn_toLp 2 volume, toDistribution_realSchwartz qM, le_rfl⟩
  obtain ⟨N, hN⟩ := hN
  have hS' : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      eLpNorm (fun v => gaussianProfile (1 / 4) 0 F t (x, v) - (c • qM) v)
        2 volume ≤ ENNReal.ofReal ε := by
    filter_upwards [hS] with t ht
    refine ht.mono fun x hx => ?_
    have hh : (fun v => gaussianProfile (1 / 4) 0 F t (x, v) - (c • qM) v) =
        c • (fun v => f t (x, v)) := by
      funext v
      simp only [hGauge hF, smul_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hh, eLpNorm_const_smul, Real.enorm_of_nonneg hc.le]
    exact (mul_le_mul_right hx _).trans_eq (by
      rw [← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ _ hc.ne'])
  have hB : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      WeightedVelocitySobolevBound s w (fun v => gaussianProfile (1 / 4) 0 F t (x, v))
        (‖c‖ * (‖U‖ + N)) ∧
      WeightedVelocitySobolevBound s w (fun v => gaussianProfile (1 / 4) 0 G t (x, v))
        (‖c‖ * (‖U‖ + N)) :=
    hN.mono fun t ht => ht.mono fun x hx => by
      constructor
      · rw [show (fun v => gaussianProfile (1 / 4) 0 F t (x, v)) =
          c • ((qM : V → ℝ) + fun v => f t (x, v)) from funext fun v => hGauge hF t (x, v)]
        exact (hq.add hx.1).smul c
      · rw [show (fun v => gaussianProfile (1 / 4) 0 G t (x, v)) =
          c • ((qM : V → ℝ) + fun v => g t (x, v)) from funext fun v => hGauge hG t (x, v)]
        exact (hq.add hx.2).smul c
  have he := hCompare (hf.isWeakGaussianSolution (1 / 4) 0)
    (hg.isWeakGaussianSolution (1 / 4) 0) ⟨_, hB⟩ hS'
  exact hFc.ae_eq_at_each_time hT hGc (he.mono fun t ht => ht.mono fun z hz =>
    mul_left_cancel₀ (Real.exp_pos _).ne' hz)

end KineticTheory.Boltzmann.AMUXY.ARMA
