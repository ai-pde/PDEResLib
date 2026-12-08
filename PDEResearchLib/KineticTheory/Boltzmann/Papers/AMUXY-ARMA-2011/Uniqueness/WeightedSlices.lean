import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.ClassSlices
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.WeakEquation

/-! # The weighted velocity slices give a global phase-space energy -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal ContDiff

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA

local notation "V" => Vel 3
local notation "Phase" => PhaseSpace 3 3

/-- The multiplier on the phase product used by the weak formulation. -/
def phaseVelocityWeight (α ℓ : ℝ) (z : Phase) : ℝ :=
  spatialVelocityWeight α ℓ (WithLp.toLp 2 z)

theorem contDiff_phaseVelocityWeight (α ℓ : ℝ) :
    ContDiff ℝ ∞ (phaseVelocityWeight α ℓ) := by
  exact (contDiff_bracket_rpow ℓ |>.comp contDiff_snd).mul
    ((contDiff_bracket_rpow (-α)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.contDiff)

theorem phaseVelocityWeight_le (α ℓ : ℝ) (hα : 0 ≤ α) (z : Phase) :
    phaseVelocityWeight α ℓ z ≤ bracket z.1 ^ (-α) * bracket z.2 ^ ℓ := by
  have h : bracket z.1 ≤ bracket (WithLp.toLp 2 z) := by
    unfold bracket
    gcongr
    exact WithLp.norm_fst_le V (WithLp.toLp 2 z)
  unfold phaseVelocityWeight spatialVelocityWeight spatialWeight
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (bracket_pos _) h
    (neg_nonpos.mpr hα)) (bracket_rpow_nonneg _ _)

theorem phaseVelocityWeight_pos (α ℓ : ℝ) (z : Phase) : 0 < phaseVelocityWeight α ℓ z :=
  mul_pos (bracket_rpow_pos _ _) (bracket_rpow_pos _ _)

/-- Spatial decay converts a uniform weighted velocity bound into a phase-space L² bound. -/
theorem memLp_mul_phaseVelocityWeight {α ℓ : ℝ} (hα : 3 / 2 < α)
    {f : Phase → ℝ} (hf : Measurable f) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hL : ∀ᵐ x : V, eLpNorm (fun v => bracket v ^ ℓ * f (x, v)) 2 volume ≤ M) :
    MemLp (fun z => phaseVelocityWeight α ℓ z * f z) 2 volume := by
  let F (z : Phase) := phaseVelocityWeight α ℓ z * f z
  have hm : Measurable F := (contDiff_phaseVelocityWeight α ℓ).continuous.measurable.mul hf
  have hK : Integrable (fun x : V => (bracket x ^ (-α)) ^ 2) := by
    have hi := integrable_rpow_neg_one_add_norm_sq (E := V)
      (μ := (volume : Measure V)) (r := 2 * α) (by
      have hd : Module.finrank ℝ V = 3 := by simp [Vel]
      rw [hd]
      norm_num
      linarith)
    refine hi.congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← Real.rpow_two (bracket x ^ (-α)), ← Real.rpow_mul (bracket_pos x).le,
      bracket_rpow_eq, show -α * 2 / 2 = -(2 * α) / 2 by ring]
  have hi : (∫⁻ z, ‖F z‖ₑ ^ 2) < ⊤ := by
    change (∫⁻ z, ‖F z‖ₑ ^ 2 ∂(volume : Measure V).prod volume) < ⊤
    rw [lintegral_prod _ (hm.enorm.pow_const 2).aemeasurable]
    refine (lintegral_mono_ae (g := fun x => ENNReal.ofReal ((bracket x ^ (-α)) ^ 2) * M ^ 2)
      ?_).trans_lt ?_
    · filter_upwards [hL] with x hx
      have hdom : eLpNorm (fun v => F (x, v)) 2 volume ≤ ‖bracket x ^ (-α)‖ₑ * M := by
        refine (eLpNorm_mono (g := fun v => bracket x ^ (-α) * (bracket v ^ ℓ * f (x, v)))
          (fun v => ?_)).trans ?_
        · dsimp only [F]
          rw [norm_mul, Real.norm_of_nonneg (phaseVelocityWeight_pos α ℓ (x, v)).le,
            ← mul_assoc, norm_mul, Real.norm_of_nonneg (mul_nonneg
              (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _))]
          exact mul_le_mul_of_nonneg_right (phaseVelocityWeight_le α ℓ (by linarith) (x, v))
            (norm_nonneg _)
        · rw [show (fun v => bracket x ^ (-α) * (bracket v ^ ℓ * f (x, v))) =
              bracket x ^ (-α) • (fun v => bracket v ^ ℓ * f (x, v)) from rfl, eLpNorm_const_smul]
          exact mul_le_mul_right hx _
      have hn : 0 ≤ bracket x ^ (-α) := bracket_rpow_nonneg _ _
      rw [← eLpNorm_two_sq, ENNReal.ofReal_pow hn, ← Real.enorm_of_nonneg hn, ← mul_pow]
      exact pow_le_pow_left' hdom 2
    · rw [lintegral_mul_const' _ _ (by finiteness : M ^ 2 ≠ ⊤)]
      exact ENNReal.mul_lt_top hK.lintegral_lt_top (by finiteness)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hfin : eLpNorm F 2 volume ^ 2 < ⊤ := by rwa [eLpNorm_two_sq]
  exact (ENNReal.pow_lt_top_iff.mp hfin).resolve_right (by decide)

/-- A strict Gaussian margin supplies any polynomial weight for the phase L² energy. -/
theorem HasGaussianVelocitySlices.ae_memLp_weighted_gaussianProfile
    {T a ρ ρ₀ κ : ℝ} {F : ℝ → Phase → ℝ}
    (hF : HasGaussianVelocitySlices T a ρ₀ F) (hκ : 0 ≤ κ) (hr : ρ < ρ₀)
    (α ℓ : ℝ) (hα : 3 / 2 < α) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp
      (fun z => phaseVelocityWeight α ℓ z * gaussianProfile ρ κ F t z) 2 volume := by
  obtain ⟨hMeas, M, b, _, hBound⟩ := hF
  filter_upwards [hBound, ae_restrict_mem measurableSet_Ioo] with t ht htI
  have hft : Measurable (F t) := hMeas.comp (measurable_const.prodMk measurable_id)
  have hgt : Measurable (gaussianProfile ρ κ F t) :=
    ((contDiff_gaussianGauge ρ κ).continuous.measurable.comp
      (measurable_const.prodMk measurable_id)).mul hft
  have hr' : ρ - κ * t < ρ₀ := (sub_le_self _ (mul_nonneg hκ htI.1.le)).trans_lt hr
  obtain ⟨C, hC, hlift⟩ := exists_weightedVelocitySobolev_of_gaussianSlice
    (ρ := ρ - κ * t) (b := 0) le_rfl hr' ℓ
  apply memLp_mul_phaseVelocityWeight hα hgt (M := ENNReal.ofReal (C * M))
    ENNReal.ofReal_ne_top
  filter_upwards [ht] with x hx
  obtain ⟨u, U, hu, hU, hN⟩ := hlift hx.1
  let L := JFA.weightedSobolevToL2 (ℓ := ℓ) le_rfl
  have hrep : (L U.1 : V → ℂ) =ᵐ[volume]
      fun v => ((bracket v ^ ℓ * gaussianWeightedSlice (ρ - κ * t) (F t) x v : ℝ) : ℂ) :=
    (weightedSobolevToL2_ae_of_real_repr le_rfl hU).trans
      (hu.mono fun v hv => by simp only [hv])
  have he : eLpNorm (fun v => bracket v ^ ℓ * gaussianProfile ρ κ F t (x, v)) 2 volume =
      ‖L U.1‖ₑ := by
    rw [Lp.enorm_def]
    exact eLpNorm_congr_norm_ae (hrep.symm.mono fun v hv => by
      rw [← hv, Complex.norm_real]
      simp only [gaussianProfile, gaussianGauge, gaussianWeightedSlice, bracket_sq])
  have hn : ‖L U.1‖ ≤ ‖U‖ := by
    unfold L JFA.weightedSobolevToL2
    rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    apply BesselPotentialSpace.norm_toL2_le
  rw [he, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hn.trans hN)

end KineticTheory.Boltzmann.AMUXY.ARMA
