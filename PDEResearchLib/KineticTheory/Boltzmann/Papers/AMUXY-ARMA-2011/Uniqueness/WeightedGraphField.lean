import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GraphField
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.VelocityWeightMultiplier
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GaussianSliceUniform
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.SobolevUpper

/-! # The weighted Gaussian field lies in the phase collision graph -/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ContDiff ENNReal

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3

private theorem lintegral_spatial_decay_lt_top {α : ℝ} (hα : 3 / 2 < α) :
    (∫⁻ x : V, ENNReal.ofReal (bracket x ^ (-α)) ^ 2) < ⊤ := by
  have hi := integrable_rpow_neg_one_add_norm_sq (E := V)
    (μ := (volume : Measure V)) (r := 2 * α) (by
    have hd : Module.finrank ℝ V = 3 := by simp [Vel]
    rw [hd]
    norm_num
    linarith)
  refine hi.lintegral_lt_top.trans_le' (lintegral_mono fun x => ?_)
  rw [← ENNReal.ofReal_pow (bracket_rpow_nonneg _ _), ← Real.rpow_two,
    ← Real.rpow_mul (bracket_pos x).le, bracket_rpow_eq,
    show -α * 2 / 2 = -(2 * α) / 2 by ring]

/-- The spatial weight alone is square integrable for `α > 3 / 2`. -/
theorem memLp_spatialDecay {α : ℝ} (hα : 3 / 2 < α) :
    MemLp (fun x : V => bracket x ^ (-α)) 2 volume := by
  refine ⟨(continuous_bracket_rpow _).aestronglyMeasurable, ?_⟩
  have h := lintegral_spatial_decay_lt_top hα
  simp_rw [← Real.enorm_of_nonneg (bracket_rpow_nonneg _ _), ← eLpNorm_two_sq] at h
  exact (lt_top_iff_ne_top.mpr fun ht => by simp [ht] at h)

/-- A square-integrable time majorant of the integrated spatial norm gives spacetime L². -/
theorem memLp_two_of_spatialDecay
    {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {b : X → ℝ} (hb : MemLp b 2 μ)
    {F : X × Y → E} (hF : AEStronglyMeasurable F (μ.prod ν)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ᵐ t ∂μ, (∫⁻ y, ‖F (t, y)‖ₑ ^ 2 ∂ν) ≤ C * ‖b t‖ₑ ^ 2) :
    MemLp F 2 (μ.prod ν) := by
  apply (memLp_prod_iff_lintegral_lintegral (by norm_num) (by norm_num) hF).2
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  refine (lintegral_mono_ae h).trans_lt ?_
  rw [lintegral_const_mul'' _ (hb.1.enorm.pow_const 2), ← eLpNorm_two_sq]
  exact ENNReal.mul_lt_top hC.lt_top (ENNReal.pow_lt_top hb.2)

private theorem measurable_phase_slice {A : ℝ × Phase → ℝ} (hA : Measurable A) (t : ℝ) :
    Measurable (fun z : Phase => A (t, z)) := by
  let j (z : Phase) : ℝ × Phase := (t, z)
  have hj : Measurable j := measurable_const.prodMk measurable_id
  exact hA.comp hj

/-- The time-dependent weighted solution has finite spacetime collision energy,
also for the square-integrable velocity bounds used by Proposition 4.11. -/
theorem HasGaussianVelocitySlices.exists_memLp_plainCollisionGraph
    {K : CollisionKernel 3} {s γ a ρ₀ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {F : ℝ → Phase → ℝ} (hF : HasGaussianVelocitySlices T a ρ₀ F)
    (hs : s ≤ a) (hκ : 0 ≤ κ) (hρ : ρ < ρ₀) (α ℓ : ℝ) (hα : 3 / 2 < α) :
    let ν := volume.restrict (Ioo 0 T)
    let f (t : ℝ) (z : Phase) := phaseVelocityWeight α ℓ z * gaussianProfile ρ κ F t z
    ∃ u : ℝ → PlainCollisionGraph K, MemLp u 2 ν ∧
      ∀ᵐ t ∂ν, (plainFieldL2 K (u t) : Phase → ℝ) =ᵐ[volume] f t := by
  intro ν f
  obtain ⟨hFm, M, b, hb, hS⟩ := hF
  let G (t : ℝ) (z : Phase) := gaussianProfile ρ κ F t z
  have hG : Measurable (fun p : ℝ × Phase => G p.1 p.2) :=
    (contDiff_gaussianGauge ρ κ).continuous.measurable.mul hFm
  have hf : Measurable (fun p : ℝ × Phase => f p.1 p.2) :=
    ((contDiff_phaseVelocityWeight α ℓ).continuous.measurable.comp measurable_snd).mul hG
  have hft (t : ℝ) : Measurable (f t) :=
    measurable_phase_slice (A := fun p => f p.1 p.2) hf t
  have hdec := lintegral_spatial_decay_lt_top hα
  obtain ⟨A, hA, hA'⟩ := exists_weightedVelocitySobolev_of_gaussianSlice_uniform
    (ρ₁ := ρ - κ * T) (m := 0) le_rfl hρ ℓ
  obtain ⟨B, hB, hB'⟩ := exists_weightedVelocitySobolev_of_gaussianSlice_uniform
    (ρ₁ := ρ - κ * T) hs hρ ((s + γ / 2) + ℓ)
  obtain ⟨D, hD, hD'⟩ := exists_weightedSobolev_mul_phaseVelocityWeight hK.s_pos hK.s_lt_one
    α (by linarith)
  obtain ⟨E, hE, hE'⟩ := hK.exists_nonIsotropicEnergy_le_weightedSobolev
  let c := ∫⁻ x : V, ENNReal.ofReal (bracket x ^ (-α)) ^ 2
  have hc : c ≠ ⊤ := hdec.ne
  have ht (t : ℝ) (ht : t ∈ Ioo 0 T) : ρ - κ * t ∈ Icc (ρ - κ * T) ρ :=
    ⟨by gcongr; exact ht.2.le, sub_le_self _ (mul_nonneg hκ ht.1.le)⟩
  have hg (t : ℝ) (x v : V) : G t (x, v) =
      gaussianWeightedSlice (ρ - κ * t) (F t) x v := by
    simp [G, gaussianProfile, gaussianGauge, gaussianWeightedSlice, bracket_sq]
  have hmass : MemLp (fun p : ℝ × Phase => f p.1 p.2) 2 (ν.prod volume) := by
    letI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioo]⟩
    refine memLp_two_of_spatialDecay (memLp_const (μ := ν) M) hf.aestronglyMeasurable
      (C := ‖A‖ₑ ^ 2 * c) (by finiteness) ?_
    filter_upwards [hS, ae_restrict_mem measurableSet_Ioo] with t hst hti
    change (∫⁻ z, ‖f t z‖ₑ ^ 2 ∂(volume : Measure V).prod volume) ≤ _
    let a (z : V × V) := ‖f t z‖ₑ ^ 2
    have hInt : (∫⁻ z, a z ∂(volume : Measure V).prod volume) =
        ∫⁻ x : V, ∫⁻ v : V, a (x, v) := lintegral_prod a ((hft t).enorm.pow_const 2).aemeasurable
    rw [show (∫⁻ z, ‖f t z‖ₑ ^ 2 ∂(volume : Measure V).prod volume) = _ from hInt]
    calc
      _ ≤ ∫⁻ x : V, ENNReal.ofReal (bracket x ^ (-α)) ^ 2 * (‖A‖ₑ * ‖M‖ₑ) ^ 2 := by
        apply lintegral_mono_ae
        filter_upwards [hst] with x hx
        obtain ⟨u, U, hu, hU, hn⟩ := hA' (ρ - κ * t) (ht t hti) hx.1
        let L := weightedSobolevToL2 (ℓ := ℓ) (s := 0) le_rfl
        have hL : (L U.1 : V → ℂ) =ᵐ[volume]
            fun v => ((bracket v ^ ℓ * G t (x, v) : ℝ) : ℂ) :=
          (weightedSobolevToL2_ae_of_real_repr le_rfl hU).trans
            (hu.mono fun v hv => by simp only [hv, hg])
        have hnorm : ‖L U.1‖ ≤ ‖U‖ := BesselPotentialSpace.norm_toL2_le _ _
        have hN : ‖L U.1‖ₑ ≤ ‖A‖ₑ * ‖M‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg hA,
            ← ENNReal.ofReal_mul hA]
          exact ENNReal.ofReal_le_ofReal (hnorm.trans (hn.trans
            (mul_le_mul_of_nonneg_left (le_abs_self M) hA)))
        have hpt : eLpNorm (fun v => f t (x, v)) 2 volume ≤
            ‖bracket x ^ (-α)‖ₑ * ‖L U.1‖ₑ := by
          have hpt' : ∀ᵐ v ∂volume, ‖f t (x, v)‖ ≤ bracket x ^ (-α) * ‖L U.1 v‖ := by
            filter_upwards [hL] with v hv
            rw [hv, Complex.norm_real]
            change ‖phaseVelocityWeight α ℓ (x, v) * G t (x, v)‖ ≤ _
            rw [norm_mul, Real.norm_of_nonneg (phaseVelocityWeight_pos α ℓ _).le,
              norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (phaseVelocityWeight_le α ℓ (by linarith) _)
              (norm_nonneg _)
          have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hpt' 2
          change eLpNorm (fun v => f t (x, v)) 2 volume ≤
            ENNReal.ofReal (bracket x ^ (-α)) * eLpNorm (L U.1 : V → ℂ) 2 volume at h
          rw [← Lp.enorm_def] at h
          rwa [Real.enorm_of_nonneg (bracket_rpow_nonneg x _)]
        rw [← eLpNorm_two_sq, ← Real.enorm_of_nonneg (bracket_rpow_nonneg x _), ← mul_pow]
        exact pow_le_pow_left' (hpt.trans (mul_le_mul_right hN _)) 2
      _ = _ := by rw [lintegral_mul_const' _ _ (by finiteness), mul_pow]; ac_rfl
  let C (y : ℝ × PhaseCollision) := phaseCollisionVector (f y.1) y.2
  have hCm : Measurable C := by
    unfold C phaseCollisionVector
    simp only [stdMaxwellian_def]
    fun_prop
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    infer_instance
  letI : SigmaFinite (phaseCollisionMeasure K) := by unfold phaseCollisionMeasure; infer_instance
  have hCol : MemLp C 2 (ν.prod (phaseCollisionMeasure K)) := by
    refine memLp_two_of_spatialDecay hb hCm.aestronglyMeasurable
      (C := E * D * ENNReal.ofReal B ^ 2 * c) (by finiteness) ?_
    filter_upwards [hS, ae_restrict_mem measurableSet_Ioo] with t hst hti
    change (∫⁻ y, ‖phaseCollisionVector (f t) y‖ₑ ^ 2 ∂phaseCollisionMeasure K) ≤ _
    rw [← eLpNorm_two_sq, ← sliceDissipation_eq_eLpNorm_sq K (hft t)]
    calc
      _ ≤ ∫⁻ x : V, ENNReal.ofReal (bracket x ^ (-α)) ^ 2 *
          (E * D * ENNReal.ofReal B ^ 2 * ‖b t‖ₑ ^ 2) := by
        apply lintegral_mono_ae
        filter_upwards [hst] with x hx
        obtain ⟨u, U, hu, hU, hn⟩ := hB' (ρ - κ * t) (ht t hti) hx.2
        have hrep : (weightedSobolevToL2 hK.s_pos.le U.1 : V → ℂ) =ᵐ[volume]
            fun v => ((bracket v ^ (s + γ / 2 + ℓ) * G t (x, v) : ℝ) : ℂ) :=
          (weightedSobolevToL2_ae_of_real_repr hK.s_pos.le hU).trans
            (hu.mono fun v hv => by simp only [hv, ← hg])
        obtain ⟨Z, hZ, hnZ⟩ := hD' (s + γ / 2) ℓ x U hrep
        have hmeas : Measurable (fun v => f t (x, v)) :=
          (hft t).comp (measurable_const.prodMk measurable_id)
        refine (hE' hmeas Z hZ).trans ?_
        have hn' : ‖U‖ₑ ≤ ENNReal.ofReal B * ‖b t‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hB]
          exact ENNReal.ofReal_le_ofReal (hn.trans
            (mul_le_mul_of_nonneg_left (le_abs_self (b t)) hB))
        refine (mul_le_mul_right (hnZ.trans (mul_le_mul_right (pow_le_pow_left' hn' 2) _)) E)
          |>.trans_eq ?_
        rw [mul_pow]
        simp only [mul_assoc, mul_comm, mul_left_comm]
      _ = _ := by rw [lintegral_mul_const' _ _ (by finiteness)]; ac_rfl
  exact ARMA.exists_memLp_plainCollisionGraph K hf hmass hCol

end KineticTheory.Boltzmann.AMUXY.ARMA
