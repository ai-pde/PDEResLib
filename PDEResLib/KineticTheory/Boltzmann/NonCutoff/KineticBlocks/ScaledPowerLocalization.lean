import PDEResLib.KineticTheory.Boltzmann.NonCutoff.KineticBlocks.LocalizedPowers
import PDEResLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundConvolutionBridge

/-!
# Fourier localization of a radial power

The convolution commutator identity and the localized Fourier (L^2)
bound are used with the scaled kernel estimates of Proposition 2.2(ii).
-/

open MeasureTheory Metric Set
open scoped Convolution ENNReal FourierTransform SchwartzMap

noncomputable section

namespace PDEResLib

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The (L²) bound for a localized symbol follows from Plancherel and scaling. -/
theorem eLpNorm_fourierInv_dilate_mul_le
    (m : 𝓢(V, ℂ)) {N : ℝ} (hN : 0 < N) {F : V → ℂ} (hF : Measurable F)
    {A : ℝ} (hA : 0 ≤ A) (hbound : ∀ ξ, m (N⁻¹ • ξ) ≠ 0 → ‖F ξ‖ ≤ A) :
    eLpNorm (𝓕⁻ (fun ξ => m (N⁻¹ • ξ) * F ξ)) 2 volume ≤
      ENNReal.ofReal (A * N ^ ((Module.finrank ℝ V : ℝ) / 2)) * eLpNorm m 2 volume := by
  let g (ξ : V) := m (N⁻¹ • ξ) * F ξ
  let k := YoungConvolution.dilate N⁻¹ (fun ξ => ‖m ξ‖)
  have hk : ∀ ξ, 0 ≤ k ξ := fun ξ => norm_nonneg _
  have hpt (ξ : V) : ‖g ξ‖ ≤ A * k ξ := by
    by_cases hz : m (N⁻¹ • ξ) = 0
    · simp [g, hz, mul_nonneg hA (hk ξ)]
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hbound ξ hz) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hki : Integrable k := m.integrable.norm.comp_smul (inv_ne_zero hN.ne')
  have hgi : Integrable g := by
    have hm : Measurable g :=
      (m.continuous.measurable.comp (measurable_const_smul _)).mul hF
    exact (hki.const_mul A).mono' hm.aestronglyMeasurable (ae_of_all _ hpt)
  rw [ConvolutionL2.eLpNorm_fourierInv_eq_of_integrable hgi]
  calc
    _ ≤ eLpNorm (A • k) 2 volume := by
      refine eLpNorm_mono hgi.aestronglyMeasurable ?_
      intro ξ
      simpa only [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg hA (hk ξ))]
        using hpt ξ
    _ = _ := by
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hA, YoungConvolution.eLpNorm_dilate volume
        (inv_pos.mpr hN) m.continuous.norm.aestronglyMeasurable]
      rw [eLpNorm_norm _ m.continuous.aestronglyMeasurable, inv_pow, inv_inv]
      have hscale : ENNReal.ofReal (N ^ Module.finrank ℝ V) ^ (1 / (2 : ℝ≥0∞)).toReal =
          ENNReal.ofReal (N ^ ((Module.finrank ℝ V : ℝ) / 2)) := by
        have hhalf : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
        rw [hhalf, ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hN.le _)
          (by norm_num : 0 ≤ (1 / 2 : ℝ))]
        congr 1
        rw [← Real.rpow_natCast N, ← Real.rpow_mul hN.le]
        congr 1
        ring
      rw [hscale, ← mul_assoc, ← ENNReal.ofReal_mul hA]

/-- Multiplication by a radial power commuted past a scaled Fourier multiplier,
written as a convolution with the power difference. -/
theorem fourierInv_dilate_mul_fourier_norm_rpow_sub_eq_integral [Nontrivial V]
    (m : 𝓢(V, ℂ)) {N : ℝ} (hN : 0 < N) (φ : V → ℂ) (γ p : ℝ)
    (hγ : Integrable (fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * φ v))
    (hγp : Integrable (fun v => ((‖v‖ ^ (γ + p) : ℝ) : ℂ) * φ v)) (v : V) :
    let Φ := fun (q : ℝ) (y : V) => ((‖y‖ ^ q : ℝ) : ℂ) * φ y
    let W : ℝ → V → ℂ := fun q => 𝓕⁻ (fun ξ => m (N⁻¹ • ξ) * 𝓕 (Φ q) ξ)
    let K := FourierSchwartz.scaledKernel m hN
    W γ v * ((‖v‖ ^ p : ℝ) : ℂ) - W (γ + p) v =
      ∫ y, K (v - y) * Φ γ y * ((‖v‖ ^ p - ‖y‖ ^ p : ℝ) : ℂ) := by
  let Φ (q : ℝ) (y : V) := ((‖y‖ ^ q : ℝ) : ℂ) * φ y
  let K := FourierSchwartz.scaledKernel m hN
  let T : 𝓢(V, ℂ) := 𝓕 K
  have hT (ξ : V) : T ξ = m (N⁻¹ • ξ) := FourierSchwartz.fourier_scaledKernel m hN ξ
  have hK : (𝓕⁻ T : 𝓢(V, ℂ)) = K := FourierTransform.fourierInv_fourier_eq _
  have hpow : (fun y => K (v - y) * Φ γ y * ((‖y‖ ^ p : ℝ) : ℂ)) =ᵐ[volume]
      (fun y => K (v - y) * Φ (γ + p) y) := by
    filter_upwards [Measure.ae_ne volume (0 : V)] with y hy
    dsimp only [Φ]
    rw [Real.rpow_add (norm_pos_iff.mpr hy), Complex.ofReal_mul]
    ring
  have hint (q : ℝ) (hq : Integrable (Φ q)) : Integrable (fun y => K (v - y) * Φ q y) :=
    CZKernel.integrable_conv_integrand K.continuous.aestronglyMeasurable
      (SchwartzMap.norm_le_seminorm ℝ K) hq v
  dsimp only
  simp_rw [← hT]
  rw [← CZKernel.conv_fourierInv_eq T.integrable hγ, ← CZKernel.conv_fourierInv_eq T.integrable hγp]
  simp only [← SchwartzMap.fourierInv_coe, hK, ConvolutionL2.conv]
  rw [← integral_congr_ae hpow]
  exact integral_mul_norm_rpow_sub_integral_eq K (Φ γ) v p
    (hint γ hγ) ((hint (γ + p) hγp).congr hpow.symm)

end PDEResLib
