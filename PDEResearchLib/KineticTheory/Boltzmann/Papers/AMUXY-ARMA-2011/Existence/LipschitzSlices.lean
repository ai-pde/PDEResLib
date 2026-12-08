import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».FunctionClasses
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Embeddings.Basic
import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.FourierIteratedDerivBound

/-! # Bounded Lipschitz velocity representatives at order three -/

open Filter MeasureTheory PDEResLib FourierTransform
open scoped ENNReal NNReal SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA

local notation "V" => Vel 3

/-- Three velocity derivatives give a bounded Lipschitz representative, with both
constants controlled by the velocity Sobolev norm. -/
theorem exists_lipschitz_of_velocitySobolevBound :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ ∀ {f : V → ℝ} {M : ℝ},
      VelocitySobolevBound 3 f M → ∃ g : V → ℝ, g =ᵐ[volume] f ∧
        (∀ v, ‖g v‖ ≤ B * M) ∧ LipschitzWith (L * M).toNNReal g := by
  let B := (sobolevEmbeddingConst V 3).toReal
  let H := (sobolevEmbeddingConst V 2).toReal
  refine ⟨B, 2 * Real.pi * H, ENNReal.toReal_nonneg, by dsimp only [H]; positivity, ?_⟩
  intro f M hf
  obtain ⟨u, hu, hS, hM⟩ := hf
  have hM₀ := (norm_nonneg _).trans hM
  let U := BesselPotentialSpace.ofMemSobolev hS
  let G := BesselPotentialSpace.fourierRep U
  let F : V → ℂ := 𝓕⁻ (G : V → ℂ)
  let g (v : V) := (F v).re
  have hd : U.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) :=
    BesselPotentialSpace.toDistribution_ofMemSobolev _
  have hdim (k : ℕ) (hk : k ≤ 1) : (Module.finrank ℝ V : ℝ) < 2 * (3 - k) := by
    have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast hk
    simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat]
    linarith
  have hU : (LpComplexification.ofRealLp u : V → ℂ) =ᵐ[volume] F :=
    BesselPotentialSpace.ae_eq_fourierInv_fourierRep
      (by simpa only [Nat.cast_zero, sub_zero] using hdim 0 (by decide)) U hd
  have hg : g =ᵐ[volume] f := by
    filter_upwards [hU, LpComplexification.coeFn_ofRealLp u, hu] with v hv hc hr
    change (F v).re = f v
    rw [← hv, hc, Complex.ofReal_re, hr]
  have hL1 : ∀ k : ℕ, k ≤ 1 → Integrable (fun v => ‖v‖ ^ k * ‖G v‖) :=
    fun k hk => BesselPotentialSpace.integrable_pow_mul_fourierRep U (hdim k hk)
  have hmom : (∫ v, ‖v‖ * ‖G v‖) ≤ H * ‖U‖ := by
    have hm : AEStronglyMeasurable (fun v => ‖v‖ * ‖G v‖) volume := by
      simpa only [pow_one] using (hL1 1 le_rfl).aestronglyMeasurable
    have hb := lintegral_pow_mul_enorm_le 3 1
      (BesselPotentialSpace.aestronglyMeasurable_fourierRep U)
    simp only [pow_one, Nat.cast_one, show (1 : ℝ) - 3 = -2 by norm_num] at hb
    rw [← BesselPotentialSpace.enorm_sq_eq_lintegral U, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, show (↑(2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hb
    change (∫⁻ v, ‖v‖ₑ * ‖G v‖ₑ) ≤ sobolevEmbeddingConst V 2 * ‖U‖ₑ at hb
    have hC : sobolevEmbeddingConst V 2 ≠ ⊤ := (sobolevEmbeddingConst_lt_top
      (by simpa only [Nat.cast_one, show (3 : ℝ) - 1 = 2 by norm_num] using
        hdim 1 le_rfl)).ne
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hC enorm_ne_top) hb
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hm]
    simp_rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    exact hh.trans_eq (by rw [ENNReal.toReal_mul, toReal_enorm])
  refine ⟨g, hg, fun v => (Complex.abs_re_le_norm (F v)).trans ?_, ?_⟩
  · exact (BesselPotentialSpace.norm_fourierInv_fourierRep_le
      (by simpa only [Nat.cast_zero, sub_zero] using hdim 0 (by decide)) U v).trans
      (mul_le_mul_of_nonneg_left hM ENNReal.toReal_nonneg)
  · have hF : ContDiff ℝ 1 F := BesselPotentialSpace.contDiff_fourierInv U (hdim 1 le_rfl)
    have hLip : LipschitzWith (2 * Real.pi * H * M).toNNReal F := by
      apply lipschitzWith_of_nnnorm_fderiv_le (hF.differentiable (by simp))
      intro v
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity)]
      have hB := FourierIteratedDerivBound.norm_iteratedFDeriv_fourierInv_le
        (BesselPotentialSpace.aestronglyMeasurable_fourierRep U) hL1 v
      simp only [norm_iteratedFDeriv_one, pow_one] at hB
      refine hB.trans ?_
      rw [mul_assoc (2 * Real.pi) H M]
      exact mul_le_mul_of_nonneg_left (hmom.trans (mul_le_mul_of_nonneg_left hM
        ENNReal.toReal_nonneg)) (show 0 ≤ 2 * Real.pi by positivity)
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    rw [dist_eq_norm, show g v - g w = (F v - F w).re from (Complex.sub_re _ _).symm]
    exact (Complex.abs_re_le_norm _).trans (by rw [← dist_eq_norm]; exact hLip.dist_le_mul v w)

end KineticTheory.Boltzmann.AMUXY.ARMA
