import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.ClassOperations
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.VelocityWeightMultiplier

/-! # Gaussian velocity slices after the phase multiplier -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA

local notation "V" => Vel 3

/-- After decreasing the Gaussian exponent, the phase weight sends the difference into
the same slice class. This permits the commutator estimate to test the weighted difference. -/
theorem HasGaussianVelocitySlices.mul_phaseVelocityWeight
    {T s ρ₀ ρ α ℓ : ℝ} {F : ℝ → Phase → ℝ}
    (hF : HasGaussianVelocitySlices T s ρ₀ F) (hs : 0 < s) (hs₁ : s < 1)
    (hρ : ρ < ρ₀) (hα : 0 ≤ α) :
    HasGaussianVelocitySlices T s ρ (fun t z => phaseVelocityWeight α ℓ z * F t z) := by
  obtain ⟨hm, M, b, hb, hS⟩ := hF
  obtain ⟨C, hC, h₀⟩ := exists_weightedVelocitySobolev_of_gaussianSlice
    (ρ := ρ) (b := 0) le_rfl hρ ℓ
  obtain ⟨D, hD, h₁⟩ := exists_weightedVelocitySobolev_of_gaussianSlice
    (ρ := ρ) (b := s) le_rfl hρ ℓ
  obtain ⟨A, hA, hmul⟩ := exists_weightedSobolev_mul_phaseVelocityWeight hs hs₁ α hα
  let w := phaseVelocityWeight α ℓ
  let c := √A.toReal * D
  have hc : 0 ≤ c := mul_nonneg (Real.sqrt_nonneg _) hD
  refine ⟨((contDiff_phaseVelocityWeight α ℓ).continuous.measurable.comp measurable_snd).mul hm,
    C * M, fun t => c * ‖b t‖, hb.norm.const_mul c, ?_⟩
  filter_upwards [hS] with t ht
  filter_upwards [ht] with x hx
  let g := gaussianWeightedSlice ρ (F t) x
  let gW (v : V) := w (x, v) * g v
  have he : gaussianWeightedSlice ρ (fun z => w z * F t z) x = gW := by
    ext v
    simp [gaussianWeightedSlice, g, gW]
    ring
  rw [he]
  have hr : bracket x ^ (-α) ≤ 1 := by
    simpa only [Real.rpow_zero] using (bracket_rpow_mono (ξ := x) (show -α ≤ 0 by linarith))
  constructor
  · obtain ⟨u, U, hu, hU, hN⟩ := h₀ hx.1
    let L := weightedSobolevToL2 (ℓ := ℓ) le_rfl
    have hrep : (L U.1 : V → ℂ) =ᵐ[volume] (fun v => ((bracket v ^ ℓ * g v : ℝ) : ℂ)) :=
      (weightedSobolevToL2_ae_of_real_repr le_rfl hU).trans (hu.mono fun v hv => by simp [g, hv])
    have hpt : ∀ᵐ v ∂volume, ‖gW v‖ ≤ ‖L U.1 v‖ := by
      filter_upwards [hrep] with v hv
      change L U.1 v = _ at hv
      change ‖w (x, v) * g v‖ ≤ _
      rw [hv, Complex.norm_real, norm_mul, norm_mul,
        Real.norm_of_nonneg (phaseVelocityWeight_pos α ℓ _).le,
        Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
      refine mul_le_mul_of_nonneg_right ((phaseVelocityWeight_le α ℓ hα _).trans ?_)
        (norm_nonneg _)
      exact mul_le_of_le_one_left (bracket_rpow_nonneg _ _) hr
    have hgW : Measurable gW := by
      have hG : Measurable (F t) := hm.comp measurable_prodMk_left
      have hExp : Measurable (fun v : V => Real.exp (ρ * bracket v ^ 2)) := by
        simp_rw [bracket_sq]
        fun_prop
      unfold gW w g gaussianWeightedSlice
      exact (((contDiff_phaseVelocityWeight α ℓ).continuous.measurable.comp
        measurable_prodMk_left).mul (hExp.mul (hG.comp measurable_prodMk_left)))
    have h₂ := (Lp.memLp (L U.1)).of_le hgW.aestronglyMeasurable hpt
    obtain ⟨v, hv, hV, hVn⟩ := velocitySobolevBound_zero_of_memLp h₂
    refine ⟨v, hv, hV, hVn.trans ?_⟩
    have hLp := eLpNorm_mono_ae (p := 2) hpt
    rw [← Lp.enorm_def] at hLp
    exact (ENNReal.toReal_mono (by finiteness) hLp).trans
      ((BesselPotentialSpace.norm_toL2_le _ _).trans hN)
  · obtain ⟨u, U, hu, hU, hN⟩ := h₁ hx.2
    have hrep : (weightedSobolevToL2 hs.le U.1 : V → ℂ) =ᵐ[volume]
        (fun v => ((bracket v ^ ℓ * g v : ℝ) : ℂ)) :=
      (weightedSobolevToL2_ae_of_real_repr hs.le hU).trans (hu.mono fun v hv => by simp [g, hv])
    have hY : ∃ Y : WeightedBesselPotentialSpace.realSubmodule V s (0 + ℓ),
        (weightedSobolevToL2 hs.le Y.1 : V → ℂ) =ᵐ[volume]
          (fun v => ((bracket v ^ (0 + ℓ) * g v : ℝ) : ℂ)) ∧ ‖Y‖ₑ = ‖U‖ₑ := by
      rw [show (0 : ℝ) + ℓ = ℓ from zero_add _]
      exact ⟨U, hrep, rfl⟩
    obtain ⟨Y, hYu, hYn⟩ := hY
    obtain ⟨Z, hZ, hNZ⟩ := hmul 0 ℓ x Y hYu
    rw [hYn] at hNZ
    have hZR : (weightedSobolevToL2 hs.le Z.1 : V → ℂ) =ᵐ[volume] (fun v => (gW v : ℂ)) := by
      simpa only [Real.rpow_zero, one_mul] using hZ
    refine velocitySobolevBound_of_toL2_zero hs.le Z hZR ?_
    have hn := ENNReal.toReal_mono (by finiteness) hNZ
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_enorm,
      ENNReal.toReal_ofReal (bracket_rpow_nonneg _ _)] at hn
    have hn' : ‖Z‖ ≤ √A.toReal * bracket x ^ (-α) * ‖U‖ := by
      apply le_of_sq_le_sq _ (mul_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (bracket_rpow_nonneg _ _)) (norm_nonneg _))
      rwa [mul_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    calc
      _ ≤ √A.toReal * ‖U‖ :=
        hn'.trans (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (Real.sqrt_nonneg _) hr) (norm_nonneg _))
      _ ≤ c * ‖b t‖ := by
        dsimp only [c]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hN.trans
          (mul_le_mul_of_nonneg_left (le_abs_self _) hD)) (Real.sqrt_nonneg _)

end KineticTheory.Boltzmann.AMUXY.ARMA
