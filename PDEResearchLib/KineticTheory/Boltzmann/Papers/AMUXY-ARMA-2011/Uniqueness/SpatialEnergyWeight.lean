import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.PolynomialGraphField
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.UniquenessWeights

/-! # Purely spatial localization of polynomial solution slices -/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3

def spatialEnergyWeight (α : ℝ) (z : Phase) : ℝ := bracket z.1 ^ (-α)

theorem contDiff_spatialEnergyWeight (α : ℝ) : ContDiff ℝ ∞ (spatialEnergyWeight α) :=
  (contDiff_bracket_rpow (-α)).comp contDiff_fst

theorem norm_transportWeight_spatialEnergyWeight_le (α : ℝ) (z : Phase) :
    ‖transportWeight (spatialEnergyWeight α) z‖ ≤
      3 * ‖α‖ * (bracket z.2 * spatialEnergyWeight α z) := by
  have hF := ((hasFDerivAt_bracket_rpow (-α) z.1).comp z
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z))).fderiv
  have hR : ‖z.1‖ / bracket z.1 ^ 2 ≤ 1 := by
    apply (div_le_iff₀ (sq_pos_of_pos (bracket_pos _))).2
    rw [one_mul, bracket_sq]
    nlinarith [sq_nonneg (‖z.1‖ - 1 / 2)]
  have hw : 0 ≤ spatialEnergyWeight α z := bracket_rpow_nonneg _ _
  have hD (j : Fin 3) :
      ‖fderiv ℝ (spatialEnergyWeight α) z (phaseDirection (.inl j))‖ ≤
        ‖α‖ * spatialEnergyWeight α z := by
    rw [show fderiv ℝ (spatialEnergyWeight α) z = _ from hF]
    change ‖(-α * spatialEnergyWeight α z / bracket z.1 ^ 2) *
      ⟪z.1, EuclideanSpace.single j 1⟫‖ ≤ _
    rw [norm_mul, norm_div, norm_mul, norm_neg, Real.norm_of_nonneg hw,
      Real.norm_of_nonneg (sq_nonneg (bracket z.1))]
    have he := norm_inner_le_norm (𝕜 := ℝ) z.1 (EuclideanSpace.single j (1 : ℝ))
    simp only [PiLp.norm_single, norm_one, mul_one] at he
    calc
      _ ≤ ‖α‖ * spatialEnergyWeight α z / bracket z.1 ^ 2 * ‖z.1‖ := by gcongr
      _ = (‖α‖ * spatialEnergyWeight α z) * (‖z.1‖ / bracket z.1 ^ 2) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hR
  unfold transportWeight
  calc
    _ ≤ ∑ j : Fin 3, ‖z.2 j * fderiv ℝ (spatialEnergyWeight α) z (phaseDirection (.inl j))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin 3, bracket z.2 * (‖α‖ * spatialEnergyWeight α z) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul ((PiLp.norm_apply_le z.2 j).trans (norm_le_bracket _)) (hD j)
        (norm_nonneg _) (bracket_pos _).le
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

theorem memLp_spatialEnergyWeight_polynomial {T α p : ℝ} (hα : 3 / 2 < α)
    {F : ℝ → Phase → ℝ} (hm : Measurable (fun y : ℝ × Phase => F y.1 y.2))
    {b : ℝ → ℝ} (hb : MemLp b 2 (volume.restrict (Ioo 0 T)))
    (hS : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      WeightedVelocitySobolevBound 0 (α + p) (fun v => F t (x, v)) (b t)) :
    MemLp (fun y : ℝ × Phase => spatialEnergyWeight α y.2 * bracket y.2.2 ^ p * F y.1 y.2) 2
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  have hW := (contDiff_spatialEnergyWeight α).continuous.measurable.comp
    (measurable_snd : Measurable (Prod.snd : ℝ × Phase → Phase))
  have hw : Measurable (fun y : ℝ × Phase => bracket y.2.2 ^ p) :=
    (continuous_bracket_rpow p).measurable.comp (measurable_snd.comp measurable_snd)
  refine (memLp_phaseWeighted_of_polynomialSlices hα hm hb hS).of_le
    ((hW.mul hw).mul hm).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  obtain ⟨t, x, v⟩ := y
  have hh := mul_le_mul_of_nonneg_left
    (spatialDecay_mul_norm_le_weightedDifference α (α + p) (by linarith) x v (F t (x, v)))
    (bracket_rpow_nonneg v p)
  rw [← mul_assoc (bracket v ^ p) (bracket v ^ (α - (α + p))), ← Real.rpow_add (bracket_pos v),
    show p + (α - (α + p)) = 0 by ring, Real.rpow_zero, one_mul] at hh
  simpa only [spatialEnergyWeight, norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _),
    mul_left_comm _ (bracket x ^ (-α)), mul_assoc] using hh

/-- The derivative of the spatial weight defines a square-integrable transport source. -/
theorem exists_spatialEnergyTransportField {T α : ℝ} {F : ℝ → Phase → ℝ}
    (hm : Measurable (fun y : ℝ × Phase => F y.1 y.2))
    (hV : MemLp (fun y : ℝ × Phase =>
      spatialEnergyWeight α y.2 * bracket y.2.2 ^ (1 : ℝ) * F y.1 y.2) 2
      ((volume.restrict (Ioo 0 T)).prod volume)) :
    ∃ p : ℝ → PhaseL2 3 3, MemLp p 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), (p t : Phase → ℝ) =ᵐ[volume]
        fun z => transportWeight (spatialEnergyWeight α) z * F t z) ∧
      ∀ t z, ‖transportWeight (spatialEnergyWeight α) z * F t z‖ ≤
        (3 * ‖α‖) * ‖spatialEnergyWeight α z * bracket z.2 ^ (1 : ℝ) * F t z‖ := by
  let weight := spatialEnergyWeight α
  let τ (y : ℝ × Phase) := transportWeight weight y.2 * F y.1 y.2
  have hτ (t : ℝ) (z : Phase) :
      ‖τ (t, z)‖ ≤ (3 * ‖α‖) * ‖weight z * bracket z.2 ^ (1 : ℝ) * F t z‖ := by
    rw [show τ (t, z) = _ by rfl, norm_mul, Real.rpow_one, norm_mul, norm_mul,
      Real.norm_of_nonneg (bracket_pos _).le,
      Real.norm_of_nonneg (show 0 ≤ weight z from bracket_rpow_nonneg _ _)]
    exact (mul_le_mul_of_nonneg_right (norm_transportWeight_spatialEnergyWeight_le α z)
      (norm_nonneg _)).trans_eq (by ring)
  have hτm : Measurable τ := by
    have h : Continuous (transportWeight weight) := by
      unfold transportWeight
      exact continuous_finsetSum _ fun j _ => (by fun_prop : Continuous fun z : Phase => z.2 j).mul
        (((contDiff_spatialEnergyWeight α).continuous_fderiv (by simp)).clm_apply continuous_const)
    exact (h.measurable.comp measurable_snd).mul hm
  have hτ₂ := hV.of_le_mul hτm.aestronglyMeasurable (ae_of_all _ fun y => hτ y.1 y.2)
  letI : MeasurableSpace.CountablyGenerated Phase := by
    change MeasurableSpace.CountablyGenerated (V × V)
    infer_instance
  letI : SFinite (volume : Measure Phase) := by
    change SFinite ((volume : Measure V).prod volume)
    infer_instance
  exact ⟨sectionLp 2 (volume : Measure Phase) τ, memLp_sectionLp (by norm_num) hτ₂,
    sectionLp_ae_eq (by norm_num) hτ₂, hτ⟩

theorem exists_spatialEnergyGraphTest {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (α : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ J : VelocityDissipationSpace K →ₗ[ℝ]
        WeightedBesselPotentialSpace.realSubmodule V s (γ / 2 - 0),
      (∀ d, ‖J d‖ ≤ C * ‖d‖) ∧ ∀ x d,
      (weightedSobolevToL2 hK.s_pos.le ((bracket x ^ (-α)) • J d).1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ (γ / 2 - 0) *
          (spatialEnergyWeight α (x, v) * d.toL2 v) : ℝ) : ℂ)) := by
  obtain ⟨C, hC, R, hR, hRep⟩ := exists_weightedVelocityGraphTest hK 0 0 le_rfl
  refine ⟨C, hC, R 0, fun d => by simpa only [neg_zero, Real.rpow_zero, mul_one] using hR 0 d, ?_⟩
  intro x d
  have h := hRep 0 d
  simp only [phaseVelocityWeight, spatialVelocityWeight, spatialWeight, neg_zero,
    Real.rpow_zero, one_mul] at h
  change (weightedSobolevToL2 hK.s_pos.le
    (((bracket x ^ (-α) : ℝ) : ℂ) • (R 0 d).1) : V → ℂ) =ᵐ[volume] _
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul ((bracket x ^ (-α) : ℝ) : ℂ)
    (weightedSobolevToL2 hK.s_pos.le (R 0 d).1), h] with v hv hv'
  rw [hv, Pi.smul_apply, hv', smul_eq_mul, ← Complex.ofReal_mul]
  congr 1
  unfold spatialEnergyWeight
  ring

theorem nonIsotropicEnergy_const_mul {K : CollisionKernel 3} {f : V → ℝ} (hf : Measurable f)
    (a : ℝ) :
    nonIsotropicEnergy K (fun v => a * f v) = ‖a‖ₑ ^ 2 * nonIsotropicEnergy K f := by
  have hm : Measurable (fun v => a * f v) := measurable_const.mul hf
  rw [nonIsotropicEnergy_eq_eLpNorm_velocityCollisionVector_sq K hm,
    nonIsotropicEnergy_eq_eLpNorm_velocityCollisionVector_sq K hf]
  have he : velocityCollisionVector (fun v => a * f v) = a • velocityCollisionVector f := by
    funext z
    apply WithLp.ofLp_injective
    apply Prod.ext <;> simp [velocityCollisionVector, phaseCollisionVector, smul_eq_mul] <;> ring
  rw [he, eLpNorm_const_smul, mul_pow]

/-- The graph norm of the spatially localized field is controlled by the
velocity Sobolev norm at weight s+γ/2 and the phase L² norm. -/
theorem HasPolynomialVelocitySlices.exists_memLp_spatialEnergyGraph
    {K : CollisionKernel 3} {s γ T α w : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {F : ℝ → Phase → ℝ} (hF : HasPolynomialVelocitySlices T s w F)
    (hα : 3 / 2 < α) (hw : s + γ / 2 ≤ w) (hαw : α ≤ w) :
    ∃ u : ℝ → PlainCollisionGraph K, MemLp u 2 (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), (plainFieldL2 K (u t) : Phase → ℝ) =ᵐ[volume]
        fun z => spatialEnergyWeight α z * F t z := by
  let ν := volume.restrict (Ioo 0 T)
  let f (t : ℝ) (z : Phase) := spatialEnergyWeight α z * F t z
  obtain ⟨hm, M, b, hb, hS⟩ := hF
  have hf : Measurable (fun y : ℝ × Phase => f y.1 y.2) :=
    ((contDiff_spatialEnergyWeight α).continuous.measurable.comp measurable_snd).mul hm
  have hft (t : ℝ) : Measurable (f t) := by
    simpa only [Function.comp_def] using hf.comp
      (show Measurable (fun z : Phase => (t, z)) by fun_prop)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioo]⟩
  have hmass := (memLp_phaseWeighted_of_polynomialSlices hα hm
    (memLp_const (μ := ν) _) (hS.mono fun _ ht => ht.mono fun _ hx => hx.1.mono le_rfl hαw)).of_le
      hf.aestronglyMeasurable (ae_of_all _ fun y => by
        obtain ⟨t, x, v⟩ := y
        simpa only [f, spatialEnergyWeight, sub_self, Real.rpow_zero, one_mul, norm_mul,
          Real.norm_of_nonneg (bracket_rpow_nonneg x _),
          Real.norm_of_nonneg (phaseVelocityWeight_pos α α (x, v)).le] using
          spatialDecay_mul_norm_le_weightedDifference α α (by linarith) x v (F t (x, v)))
  obtain ⟨A, hA, hE⟩ := hK.exists_nonIsotropicEnergy_le_weightedSobolev
  have hs := hK.s_pos.le
  let B := ‖velocitySobolevInclusion (a := s) le_rfl hw‖
  let c := A * ‖B‖ₑ ^ 2
  let C (y : ℝ × PhaseCollision) := phaseCollisionVector (f y.1) y.2
  have hC : Measurable C := by
    unfold C phaseCollisionVector
    simp only [stdMaxwellian_def]
    fun_prop
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    infer_instance
  letI : SigmaFinite (phaseCollisionMeasure K) := by unfold phaseCollisionMeasure; infer_instance
  have hCol : MemLp C 2 (ν.prod (phaseCollisionMeasure K)) := by
    refine memLp_two_of_spatialDecay hb hC.aestronglyMeasurable
      (C := c * (∫⁻ x : V, ENNReal.ofReal (bracket x ^ (-α)) ^ 2))
      (by have := spatialDecay_sq_ne_top hα; dsimp [c]; finiteness) ?_
    filter_upwards [hS] with t ht
    change (∫⁻ y, ‖phaseCollisionVector (f t) y‖ₑ ^ 2 ∂phaseCollisionMeasure K) ≤ _
    rw [← eLpNorm_two_sq, ← sliceDissipation_eq_eLpNorm_sq K (hft t)]
    calc
      _ ≤ ∫⁻ x : V, ENNReal.ofReal (bracket x ^ (-α)) ^ 2 * (c * ‖b t‖ₑ ^ 2) := by
        apply lintegral_mono_ae
        filter_upwards [ht] with x hx
        obtain ⟨v, U, hv, hU, hN⟩ := hx.2.mono le_rfl hw
        have hm' : Measurable (fun v : V => F t (x, v)) :=
          hm.comp (show Measurable (fun v : V => (t, x, v)) by fun_prop)
        have hN' : ‖U‖ₑ ≤ ‖B‖ₑ * ‖b t‖ₑ := by
          have hB : 0 ≤ B := norm_nonneg (velocitySobolevInclusion le_rfl hw)
          rw [Real.enorm_of_nonneg hB, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hB]
          exact ENNReal.ofReal_le_ofReal (hN.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hB))
        rw [show (fun v => f t (x, v)) = (fun v => bracket x ^ (-α) * F t (x, v)) from rfl,
          nonIsotropicEnergy_const_mul hm', Real.enorm_of_nonneg (bracket_rpow_nonneg x _)]
        refine mul_le_mul_right
          ((hE hm' U (weightedRepresentation_of_distribution hs hv hU)).trans ?_) _
        calc
          _ ≤ A * (‖B‖ₑ * ‖b t‖ₑ) ^ 2 := mul_le_mul_right (pow_le_pow_left' hN' 2) _
          _ = _ := by rw [mul_pow]; dsimp only [c]; ac_rfl
      _ = _ := by rw [lintegral_mul_const' _ _ (by dsimp [c]; finiteness)]; ac_rfl
  exact ARMA.exists_memLp_plainCollisionGraph K hf hmass hCol

end KineticTheory.Boltzmann.AMUXY.ARMA
