import PDEResLib.Toolkit.MeasureTheory.Lp.NormCongr
import PDEResLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundConvolutionBridge
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.AnnularCutoff.AnnularCutoffMultiplier

/-!
# `L²` bound for a bounded *measurable* Fourier multiplier on Schwartz functions

Let `m : V → ℝ` be measurable with `|m| ≤ C` (no smoothness: the typical case is a symbol
homogeneous of degree `0`, such as `ξᵢξⱼ/|ξ|²` or the Riesz symbols `ξᵢ/|ξ|`, which is not smooth
at the origin and therefore not of temperate growth), and let `F ∈ 𝓢(V, ℂ)`. Then
`m · 𝓕F ∈ L¹ ∩ L²` and Plancherel gives

  `‖𝓕⁻(m · 𝓕F)‖_{L²} ≤ C ‖F‖_{L²}`   (`BoundedMultiplierL2.eLpNorm_fourierInv_mul_fourier_le`),

together with the real-part version `‖Re 𝓕⁻(m · 𝓕F)‖_{L²} ≤ C ‖F‖_{L²}`
(`eLpNorm_re_fourierInv_mul_fourier_le`) used for real-valued singular integrals, and the
transfer `‖(f : ℂ)‖_{L²} = ‖f‖_{L²}` for real `f` (`eLpNorm_ofReal_comp`).

Ingredients: Plancherel for the inverse transform of an integrable function
(`CZKernel.lintegral_enorm_fourierInv_sq`) and Plancherel for Schwartz functions
(`FourierMultiplierL2ND.eLpNorm_fourier_coe_two_eq`). This complements
`FourierMultiplierL2ND.eLpNorm_fourierInv_mul_fourier_le`, which needs a symbol of temperate growth.
-/

open MeasureTheory
open scoped FourierTransform ENNReal SchwartzMap

namespace BoundedMultiplierL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `m · 𝓕F` is integrable for bounded measurable `m` and Schwartz `F`. -/
theorem integrable_mul_fourier {m : V → ℝ} (hm : Measurable m) {C : ℝ} (hb : ∀ w, |m w| ≤ C)
    (F : 𝓢(V, ℂ)) : Integrable (fun w ↦ ((m w : ℝ) : ℂ) * 𝓕 (F : V → ℂ) w) := by
  have hFi : Integrable (𝓕 (F : V → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 F : 𝓢(V, ℂ)).integrable
  refine hFi.bdd_mul (c := C) (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hb w

/-- `‖𝓕⁻G‖_{L²} = ‖G‖_{L²}` for integrable `G` (Plancherel in `eLpNorm` form). -/
theorem eLpNorm_fourierInv_two_eq {G : V → ℂ} (hG : Integrable G) :
    eLpNorm (𝓕⁻ G) 2 volume = eLpNorm G 2 volume := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by norm_num)
      (FourierL2.continuous_fourierInv_of_integrable hG).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by norm_num) hG.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [CZKernel.lintegral_enorm_fourierInv_sq hG]

/-- **`L²` bound for a bounded measurable multiplier**: `‖𝓕⁻(m · 𝓕F)‖₂ ≤ C ‖F‖₂`. -/
theorem eLpNorm_fourierInv_mul_fourier_le {m : V → ℝ} (hm : Measurable m) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ w, |m w| ≤ C) (F : 𝓢(V, ℂ)) :
    eLpNorm (𝓕⁻ (fun w ↦ ((m w : ℝ) : ℂ) * 𝓕 (F : V → ℂ) w)) 2 volume ≤
      ENNReal.ofReal C * eLpNorm (F : V → ℂ) 2 volume := by
  rw [eLpNorm_fourierInv_two_eq (integrable_mul_fourier hm hb F),
    ← FourierMultiplierL2ND.eLpNorm_fourier_coe_two_eq F]
  have hmono : eLpNorm (fun w ↦ ((m w : ℝ) : ℂ) * 𝓕 (F : V → ℂ) w) 2 volume ≤
      eLpNorm (fun w ↦ (C : ℂ) • 𝓕 (F : V → ℂ) w) 2 volume := by
    refine eLpNorm_mono (integrable_mul_fourier hm hb F).aestronglyMeasurable fun w ↦ ?_
    rw [norm_mul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hb w) (norm_nonneg _)
  refine hmono.trans (le_of_eq ?_)
  have h := eLpNorm_const_smul (C : ℂ) (𝓕 (F : V → ℂ)) 2 (volume : Measure V)
  rw [show (fun w ↦ (C : ℂ) • 𝓕 (F : V → ℂ) w) = (C : ℂ) • 𝓕 (F : V → ℂ) from rfl, h,
    ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]

/-- The real-part version: `‖Re 𝓕⁻(m · 𝓕F)‖₂ ≤ C ‖F‖₂`. -/
theorem eLpNorm_re_fourierInv_mul_fourier_le {m : V → ℝ} (hm : Measurable m) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ w, |m w| ≤ C) (F : 𝓢(V, ℂ)) :
    eLpNorm (fun x ↦ (𝓕⁻ (fun w ↦ ((m w : ℝ) : ℂ) * 𝓕 (F : V → ℂ) w) x).re) 2 volume ≤
      ENNReal.ofReal C * eLpNorm (F : V → ℂ) 2 volume := by
  refine (eLpNorm_mono (Complex.continuous_re.comp_aestronglyMeasurable
    (FourierL2.continuous_fourierInv_of_integrable
      (integrable_mul_fourier hm hb F)).aestronglyMeasurable) fun x ↦ ?_).trans
    (eLpNorm_fourierInv_mul_fourier_le hm hC hb F)
  rw [Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

/-- `‖(f : ℂ)‖_{L^p} = ‖f‖_{L^p}` for a real-valued `f`. -/
theorem eLpNorm_ofReal_comp (f : V → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ ((f x : ℝ) : ℂ)) p volume = eLpNorm f p volume :=
  PDEResLib.eLpNorm_congr_norm_ae_of_iff
    Complex.isometry_ofReal.isEmbedding.aestronglyMeasurable_comp_iff
    (Filter.Eventually.of_forall fun x ↦ by simp)

end BoundedMultiplierL2
