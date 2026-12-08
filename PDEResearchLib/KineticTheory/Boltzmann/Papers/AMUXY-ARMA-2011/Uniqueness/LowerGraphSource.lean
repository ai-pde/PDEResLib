import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.WeightedEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.WeightedGraphField

/-! # The transport correction and damping as phase L² sources -/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "H" => PhaseL2 3 3
local notation "W" => PlainCollisionGraph

/-- A measurable phase source dominated by an L² phase field gives a Bochner L² curve. -/
private theorem exists_memLp_phaseSource_of_bound {μ : Measure ℝ} [SFinite μ]
    {S : ℝ × Phase → ℝ} (hS : Measurable S) {u : ℝ → H} (hu : MemLp u 2 μ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ᵐ t ∂μ, ∀ᵐ z : Phase, ‖S (t, z)‖ ≤ C * ‖u t z‖) :
    ∃ p : ℝ → H, MemLp p 2 μ ∧ ∀ᵐ t ∂μ, (p t : Phase → ℝ) =ᵐ[volume]
      fun z => S (t, z) := by
  letI : MeasurableSpace.CountablyGenerated Phase := by
    change MeasurableSpace.CountablyGenerated (Vel 3 × Vel 3)
    infer_instance
  let p := sectionLp 2 (volume : Measure Phase) S
  have hm := aestronglyMeasurable_sectionLp (p := 2) (μ := μ)
    (ν := (volume : Measure Phase)) (by norm_num) hS.aestronglyMeasurable
  have hp : ∀ᵐ t ∂μ, (p t : Phase → ℝ) =ᵐ[volume] (fun z => S (t, z)) ∧
      ‖p t‖ ≤ C * ‖u t‖ := by
    filter_upwards [h] with t ht
    have hmt : AEStronglyMeasurable (fun z : Phase => S (t, z)) volume :=
      (hS.comp measurable_prodMk_left).aestronglyMeasurable
    have ht₂ : MemLp (fun z => S (t, z)) 2 volume := (Lp.memLp (u t)).of_le_mul hmt ht
    rw [show p t = ht₂.toLp _ from sectionLp_of_memLp ht₂]
    refine ⟨ht₂.coeFn_toLp, Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
    filter_upwards [ht, ht₂.coeFn_toLp] with z hz he
    exact he ▸ hz
  refine ⟨p, (hu.norm.const_mul C).of_le hm ?_, hp.mono fun _ ht => ht.1⟩
  filter_upwards [hp] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))]
  exact ht.2

/-- Under the strict Gaussian margin the lower-order terms can be paired using phase L². -/
theorem exists_weightedGaussian_lowerFields {K : CollisionKernel 3}
    {s γ a ρ₀ ρ κ T α ℓ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {F : ℝ → Phase → ℝ} (hF : HasGaussianVelocitySlices T a ρ₀ F)
    (hs : s ≤ a) (hκ : 0 ≤ κ) (hρ : ρ < ρ₀) (hα : 3 / 2 < α)
    {u : ℝ → W K} (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hU : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (plainFieldL2 K (u t) : Phase → ℝ) =ᵐ[volume]
        fun z => phaseVelocityWeight α ℓ z * gaussianProfile ρ κ F t z) :
    let ν := volume.restrict (Ioo 0 T)
    ∃ p q : ℝ → H, MemLp p 2 ν ∧ MemLp q 2 ν ∧
      ∀ᵐ t ∂ν, (p t : Phase → ℝ) =ᵐ[volume]
        (fun z => transportWeight (phaseVelocityWeight α ℓ) z * gaussianProfile ρ κ F t z) ∧
      (q t : Phase → ℝ) =ᵐ[volume] (fun z =>
        κ * (1 + ‖z.2‖ ^ 2) * (phaseVelocityWeight α ℓ z * gaussianProfile ρ κ F t z)) := by
  intro ν
  let w := phaseVelocityWeight α ℓ
  let G (y : ℝ × Phase) := gaussianProfile ρ κ F y.1 y.2
  let S (y : ℝ × Phase) := transportWeight w y.2 * G y
  have hS : Measurable S := by
    have hW : Continuous (transportWeight w) := by
      unfold transportWeight
      exact continuous_finsetSum _ fun j _ =>
        (by fun_prop : Continuous fun z : Phase => z.2 j).mul
          (((contDiff_phaseVelocityWeight α ℓ).continuous_fderiv (by simp)).clm_apply
            continuous_const)
    exact (hW.measurable.comp measurable_snd).mul
      ((contDiff_gaussianGauge ρ κ).continuous.measurable.mul hF.1)
  obtain ⟨C, hC, hW⟩ := exists_norm_transportWeight_phaseVelocityWeight_le α ℓ
  have he : ∀ᵐ t ∂ν, ∀ᵐ z : Phase, ‖S (t, z)‖ ≤ C * ‖plainFieldL2 K (u t) z‖ := by
    filter_upwards [hU] with t ht
    filter_upwards [ht] with z hz
    rw [hz]
    change ‖transportWeight w z * G (t, z)‖ ≤ C * ‖w z * G (t, z)‖
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (phaseVelocityWeight_pos α ℓ z).le]
    exact (mul_le_mul_of_nonneg_right (hW z) (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
  obtain ⟨p, hp, hpr⟩ := exists_memLp_phaseSource_of_bound hS
    ((plainFieldL2 K).comp_memLp' hu) hC he
  obtain ⟨v, hv, hvr⟩ := hF.exists_memLp_plainCollisionGraph hK hs hκ hρ α (ℓ + 2) hα
  refine ⟨p, fun t => κ • plainFieldL2 K (v t), hp,
    ((plainFieldL2 K).comp_memLp' hv).const_smul κ, ?_⟩
  filter_upwards [hpr, hvr] with t ht htv
  refine ⟨ht, (Lp.coeFn_smul κ _).trans (htv.mono fun z hz => ?_)⟩
  rw [Pi.smul_apply, hz]
  change κ * ((bracket z.2 ^ (ℓ + 2) *
    spatialWeight (-α) (WithLp.toLp 2 z)) * G (t, z)) = _
  rw [Real.rpow_add (bracket_pos _), Real.rpow_two, bracket_sq]
  change _ = κ * (1 + ‖z.2‖ ^ 2) *
    ((bracket z.2 ^ ℓ * spatialWeight (-α) (WithLp.toLp 2 z)) * G (t, z))
  ring

/-- The transport derivative of the weight contributes at most a fixed constant
times the phase energy. -/
theorem exists_inner_weightedTransport_le (α ℓ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u p : H) {g : Phase → ℝ},
      (u : Phase → ℝ) =ᵐ[volume] (fun z => phaseVelocityWeight α ℓ z * g z) →
      (p : Phase → ℝ) =ᵐ[volume] (fun z => transportWeight (phaseVelocityWeight α ℓ) z * g z) →
      ⟪p, u⟫ ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_norm_transportWeight_phaseVelocityWeight_le α ℓ
  refine ⟨C, hC, fun u p g hu hp => ?_⟩
  have he : (∫ z, (u z) ^ 2) = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Real.inner_apply, pow_two]
  rw [L2.inner_def, ← he, ← integral_const_mul]
  apply integral_mono_ae
  · simpa only [Real.inner_apply, Pi.mul_def] using (Lp.memLp p).integrable_mul (Lp.memLp u)
  · exact (Lp.memLp u).integrable_sq.const_mul _
  · filter_upwards [hu, hp] with z hz hz'
    have hb : ‖p z‖ ≤ C * ‖u z‖ := by
      rw [hz, hz', norm_mul, norm_mul,
        Real.norm_of_nonneg (phaseVelocityWeight_pos α ℓ z).le]
      exact (mul_le_mul_of_nonneg_right (h z) (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
    rw [Real.inner_apply]
    calc
      _ ≤ ‖u z‖ * ‖p z‖ := by
        rw [← norm_mul, Real.norm_eq_abs]
        simpa only [mul_comm] using (le_abs_self (p z * u z))
      _ ≤ ‖u z‖ * (C * ‖u z‖) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = C * (u z) ^ 2 := by rw [← mul_left_comm, ← pow_two, Real.norm_eq_abs, sq_abs]

/-- The phase L² damping source contributes the positive quadratic damping form. -/
theorem inner_weightedDamping_eq {κ : ℝ} (u q : H)
    (hq : (q : Phase → ℝ) =ᵐ[volume] fun z => κ * (1 + ‖z.2‖ ^ 2) * u z) :
    ⟪q, u⟫ = ∫ z : Phase, κ * (1 + ‖z.2‖ ^ 2) * (u z) ^ 2 := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hq] with z hz
  simp only [Real.inner_apply, hz]
  ring

end KineticTheory.Boltzmann.AMUXY.ARMA
