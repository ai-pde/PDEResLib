import PDEResLib.Toolkit.FunctionalInequalities.Elementary
import PDEResLib.Toolkit.Calculus.Series.DyadicGeometricSums
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.FourierDecayTopOrder
import PDEResLib.Toolkit.HarmonicAnalysis.Schwartz.FourierTransformSchwartz
import PDEResLib.Toolkit.HarmonicAnalysis.Schwartz.ScaledSchwartzKernel
import PDEResLib.Toolkit.MeasureTheory.Convolution.YoungInequality
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Localized powers `‖v‖^γ φ(v/r)`: Fourier scaling, integrability, convolution bounds

For a cutoff `φ` and a real exponent `γ` on a finite-dimensional real inner product space `E`
(`n = dim E`):

* `fourier_norm_rpow_mul_rescaled`: the scaling identity
  `𝓕[‖v‖^γ φ(v/r)](ξ) = r^{γ+n} 𝓕[‖v‖^γ φ](rξ)`, for any cutoff and any real `γ`;
* `pow_mul_norm_fourier_norm_rpow_mul_rescaled_le`: top-order Fourier decay of the rescaled power
  for a smooth compactly supported cutoff vanishing near `0`;
* `integrable_norm_rpow_mul_of_support_subset_ball`: integrability for a bounded cutoff supported
  in a ball, `γ > −n`;
* `lintegral_ball_enorm_norm_rpow_mul_le`, `lintegral_annulus_enorm_norm_rpow_mul_sq_le`: the `L¹`
  mass on a ball and the squared `L²` mass on an annulus (logarithmic at `2γ + n = 0`);
* `eLpNorm_convolution_indicator_ball_norm_rpow_mul_le`,
  `eLpNorm_convolution_indicator_annulus_norm_rpow_mul_le`: Young's inequality for convolution with
  the near (ball) and far (annulus) parts;
* `integral_mul_norm_rpow_sub_integral_eq`, `enorm_integral_mul_norm_rpow_sub_le`: the commutator
  of a convolution with multiplication by `‖v‖^p` as one integral, and its majorant from the
  power-difference bounds of `FunctionalInequalities/Elementary` (the second term only for `p > 1`).

These are the analytic inputs of L.-B. He, *Sharp bounds for Boltzmann and Landau collision
operators* (Ann. Sci. ÉNS 2018), (2.5) and Proposition 2.2, with `r = 2^k`.
-/

open MeasureTheory Metric Set Module
open scoped Convolution ENNReal FourierTransform SchwartzMap Topology

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **He (2.5).** Scaling a cutoff in a radial power contributes the
factor `r ^ (γ + finrank ℝ E)`, from homogeneity of the power and the volume change.
This is an identity of Fourier integrals for any cutoff and real exponent. -/
theorem fourier_norm_rpow_mul_rescaled (γ : ℝ) (φ : E → ℂ)
    {r : ℝ} (hr : 0 < r) (ξ : E) :
    𝓕 (fun v : E => (‖v‖ ^ γ : ℝ) * φ (r⁻¹ • v)) ξ =
      ((r ^ (γ + finrank ℝ E) : ℝ) : ℂ) *
        𝓕 (fun v : E => (‖v‖ ^ γ : ℝ) * φ v) (r • ξ) := by
  let profile : E → ℂ := fun v => (‖v‖ ^ γ : ℝ) * φ v
  have hscale : (fun v : E => (‖v‖ ^ γ : ℝ) * φ (r⁻¹ • v)) =
      fun v => ((r ^ γ : ℝ) : ℂ) • profile (r⁻¹ • v) := by
    funext v
    have h : ‖v‖ ^ γ = r ^ γ * ‖r⁻¹ • v‖ ^ γ := by
      have hn : ‖v‖ = r * ‖r⁻¹ • v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← mul_assoc,
          mul_inv_cancel₀ hr.ne', one_mul]
      conv_lhs => rw [hn]
      exact Real.mul_rpow hr.le (norm_nonneg _)
    simp only [profile, h, Complex.ofReal_mul, smul_eq_mul, mul_assoc]
  rw [hscale, FourierSchwartz.fourier_const_smul_apply,
    FourierSchwartz.fourier_comp_smul_apply profile (inv_ne_zero hr.ne'), inv_pow, inv_inv]
  have hpow : r ^ (γ + finrank ℝ E : ℝ) = r ^ γ * r ^ finrank ℝ E := by
    rw [Real.rpow_add hr, Real.rpow_natCast]
  rw [abs_of_nonneg (pow_nonneg hr.le _), hpow,
    Complex.ofReal_mul, Complex.real_smul, smul_eq_mul, ← mul_assoc]
  simp only [inv_inv, profile]

/-- Evaluating the filtered rescaled power at a rescaled position transfers
the inverse scale to the multiplier. The remaining amplitude is `r ^ γ`. -/
theorem fourierInv_mul_fourier_norm_rpow_mul_rescaled (γ : ℝ) (φ m : E → ℂ)
    {r : ℝ} (hr : 0 < r) (v : E) :
    𝓕⁻ (fun ξ : E => m ξ * 𝓕 (fun y => ((‖y‖ ^ γ : ℝ) : ℂ) * φ (r⁻¹ • y)) ξ) (r • v) =
      ((r ^ γ : ℝ) : ℂ) *
        𝓕⁻ (fun ξ : E => m (r⁻¹ • ξ) * 𝓕 (fun y => ((‖y‖ ^ γ : ℝ) : ℂ) * φ y) ξ) v := by
  let g : E → ℂ := fun ξ => m (r⁻¹ • ξ) * 𝓕 (fun y => ((‖y‖ ^ γ : ℝ) : ℂ) * φ y) ξ
  have he : (fun ξ : E => m ξ *
      𝓕 (fun y => ((‖y‖ ^ γ : ℝ) : ℂ) * φ (r⁻¹ • y)) ξ) =
        fun ξ => ((r ^ (γ + finrank ℝ E) : ℝ) : ℂ) • g (r • ξ) := by
    funext ξ
    rw [fourier_norm_rpow_mul_rescaled γ φ hr]
    simp only [g, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, smul_eq_mul]
    ring
  rw [he, Real.fourierInv_eq_fourier_neg, FourierSchwartz.fourier_const_smul_apply,
    ← Real.fourierInv_eq_fourier_neg, FourierSchwartz.fourierInv_comp_smul_apply g hr.ne',
    smul_smul, inv_mul_cancel₀ hr.ne', one_smul, abs_of_nonneg (by positivity),
    Complex.real_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, Real.rpow_add hr,
    Real.rpow_natCast, mul_inv_cancel_right₀ (pow_ne_zero _ hr.ne')]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A cutoff vanishing near zero removes the singularity of a radial power. -/
theorem contDiff_norm_rpow_mul_of_eventuallyEq_zero {N : ℕ} {γ : ℝ}
    {φ : E → ℂ} (hφ : ContDiff ℝ N φ) (hzero : φ =ᶠ[𝓝 0] fun _ => 0) :
    ContDiff ℝ N (fun v : E => ((‖v‖ ^ γ : ℝ) : ℂ) * φ v) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  rcases eq_or_ne v 0 with rfl | hv
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hzero] with v h
    simp [h]
  · have hpower : ContDiffAt ℝ N (fun u : E => ‖u‖ ^ γ) v :=
      (contDiffAt_norm ℝ hv).rpow_const_of_ne (norm_ne_zero_iff.mpr hv)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp v hpower).mul hφ.contDiffAt

/-- The high-block Fourier bound for a smooth annular cutoff. Compact support
guarantees integrability of the derivatives of the unit-scale profile. -/
theorem pow_mul_norm_fourier_norm_rpow_mul_rescaled_le {N : ℕ} {γ r : ℝ}
    (hr : 0 < r) (φ : E → ℂ)
    (hφ : ContDiff ℝ N φ) (hcomp : HasCompactSupport φ)
    (hzero : φ =ᶠ[𝓝 0] fun _ => 0) (ξ : E) :
    (2 * Real.pi) ^ N * (r * ‖ξ‖) ^ N *
      ‖𝓕 (fun v : E => (‖v‖ ^ γ : ℝ) * φ (r⁻¹ • v)) ξ‖ ≤
    r ^ (γ + finrank ℝ E) * ∫ v, ‖iteratedFDeriv ℝ N
      (fun u : E => (‖u‖ ^ γ : ℝ) * φ u) v‖ := by
  have hprofile := contDiff_norm_rpow_mul_of_eventuallyEq_zero (γ := γ) hφ hzero
  have hsupp : HasCompactSupport (fun v : E => (‖v‖ ^ γ : ℝ) * φ v) :=
    hcomp.mul_left (f := fun v : E => ((‖v‖ ^ γ : ℝ) : ℂ))
  have hint (n : ℕ) (hn : n ≤ N) :
      Integrable (iteratedFDeriv ℝ n (fun v : E => (‖v‖ ^ γ : ℝ) * φ v)) := by
    have hcont := hprofile.continuous_iteratedFDeriv (m := n) (by exact_mod_cast hn)
    exact hcont.integrable_of_hasCompactSupport (hsupp.iteratedFDeriv n)
  have h := FourierDecayTopOrder.pow_mul_norm_fourier_le hprofile hint (r • ξ)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr] at h
  rw [fourier_norm_rpow_mul_rescaled γ φ hr, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hr.le _)]
  simpa only [mul_left_comm, mul_comm, mul_assoc] using
    mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hr.le (γ + finrank ℝ E))

/-- A bounded low-block cutoff gives an integrable power in the
full locally integrable range `γ > -d`. No smoothness is needed for this step. -/
theorem integrable_norm_rpow_mul_of_support_subset_ball [Nontrivial E]
    {γ R M : ℝ} (hγ : -(finrank ℝ E : ℝ) < γ) {φ : E → ℂ} (hφ : Measurable φ)
    (hM : ∀ v, ‖φ v‖ ≤ M) (hR : Function.support φ ⊆ ball 0 R) :
    Integrable (fun v : E => (‖v‖ ^ γ : ℝ) * φ v) := by
  have hpow : IntegrableOn (fun v : E => ‖v‖ ^ γ) (ball 0 R) := by
    refine ⟨(measurable_norm.pow_const _).aestronglyMeasurable, ?_⟩
    have hfin := lintegral_ball_norm_rpow_lt_top
      (volume : Measure (E)) (R := R)
      hγ
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : E))] with v hv
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← ofReal_norm v, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hv)]
  refine ((integrable_indicator_iff measurableSet_ball).mpr (hpow.const_mul M)).mono'
    (((measurable_norm.pow_const γ).complex_ofReal.mul hφ).aestronglyMeasurable) ?_
  filter_upwards with v
  by_cases hv : v ∈ ball (0 : E) R
  · rw [indicator_of_mem hv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM v) (Real.rpow_nonneg (norm_nonneg _) _)
  · have hz : φ v = 0 := Function.notMem_support.mp (fun h => hv (hR h))
    simp [indicator_of_notMem hv, hz]

/-- The near part of a bounded localized power has the ball-mass bound
used in the low-block commutator estimate of He, Proposition 2.2(ii). -/
theorem lintegral_ball_enorm_norm_rpow_mul_le [Nontrivial E]
    {γ r M : ℝ} (hγ : -(finrank ℝ E : ℝ) < γ) (hr : 0 < r)
    {φ : E → ℂ} (hM : ∀ v, ‖φ v‖ ≤ M) :
    ∫⁻ v in ball (0 : E) r, ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖ₑ ≤
      ENNReal.ofReal M * (ENNReal.ofReal (finrank ℝ E * r ^ (finrank ℝ E + γ) / (finrank ℝ E + γ)) *
        volume (ball (0 : E) 1)) := by
  calc
    _ ≤ ∫⁻ v in ball (0 : E) r, ENNReal.ofReal M * ‖v‖ₑ ^ γ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : E))] with v hv
      rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ENNReal.ofReal_mul
          (Real.rpow_nonneg (norm_nonneg _) _), ← ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hv),
        ofReal_norm, mul_comm]
      gcongr
      exact hM v
    _ = _ := by
      rw [lintegral_const_mul _ ((by fun_prop : Measurable fun v : E => ‖v‖ₑ ^ γ)),
        lintegral_ball_norm_rpow volume
          hγ hr]

/-- The squared L² mass of a bounded localized power on an annulus.
The critical case in He, Proposition 2.2(ii), is `γ * 2 + d = 0`. -/
theorem lintegral_annulus_enorm_norm_rpow_mul_sq_le [Nontrivial E]
    {γ a R M : ℝ} (ha : 0 < a) (haR : a ≤ R) {φ : E → ℂ} (hM : ∀ v, ‖φ v‖ ≤ M) :
    ∫⁻ v in norm ⁻¹' Ioc a R, ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal M ^ (2 : ℝ) *
        (finrank ℝ E * volume (ball (0 : E) 1) *
          ENNReal.ofReal (if finrank ℝ E + γ * 2 = 0 then Real.log (R / a)
            else (R ^ (finrank ℝ E + γ * 2) - a ^ (finrank ℝ E + γ * 2)) /
              (finrank ℝ E + γ * 2))) := by
  have hpow (v : E) (hv : 0 < ‖v‖) :
      ‖((‖v‖ ^ γ : ℝ) : ℂ)‖ₑ ^ (2 : ℝ) = ‖v‖ₑ ^ (γ * 2) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hv.le _), ← ENNReal.ofReal_rpow_of_pos hv,
      ofReal_norm, ← ENNReal.rpow_mul]
  calc
    _ ≤ ∫⁻ v : E in norm ⁻¹' Ioc a R, ENNReal.ofReal M ^ (2 : ℝ) * ‖v‖ₑ ^ (γ * 2) := by
      refine lintegral_mono_ae (ae_restrict_of_forall_mem
        (measurable_norm measurableSet_Ioc) fun v hv => ?_)
      rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hpow v (ha.trans hv.1), mul_comm]
      gcongr
      simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hM v)
    _ = _ := by
      rw [lintegral_const_mul _ ((by fun_prop : Measurable fun v : E => ‖v‖ₑ ^ (γ * 2))),
        lintegral_annulus_norm_rpow volume ha haR]

/-- Young's inequality for the near term of He, Proposition 2.2(ii).
The kernel `k` absorbs the window and the corresponding power of the displacement. -/
theorem eLpNorm_convolution_indicator_ball_norm_rpow_mul_le [Nontrivial E]
    {γ r M : ℝ} (hγ : -(finrank ℝ E : ℝ) < γ) (hr : 0 < r)
    {k : E → ℝ} (hk : AEStronglyMeasurable k volume)
    {φ : E → ℂ} (hφ : Measurable φ) (hM : ∀ v, ‖φ v‖ ≤ M) :
    eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (ball (0 : E) r).indicator (fun v => ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖)) 2 volume ≤
        eLpNorm k 2 volume * (ENNReal.ofReal M *
          (ENNReal.ofReal (finrank ℝ E * r ^ (finrank ℝ E + γ) / (finrank ℝ E + γ)) *
            volume (ball (0 : E) 1))) := by
  let f := (ball (0 : E) r).indicator (fun v => ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖)
  have hf : Measurable f :=
    (((measurable_norm.pow_const γ).complex_ofReal.mul hφ).norm).indicator measurableSet_ball
  have hYoung := YoungConvolution.eLpNorm_convolution_le volume hk hf.aestronglyMeasurable
    (p := 1) (r := 2) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at hYoung
  refine hYoung.trans ?_
  gcongr
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  simp only [f, enorm_indicator_eq_indicator_enorm, enorm_norm,
    lintegral_indicator measurableSet_ball]
  exact lintegral_ball_enorm_norm_rpow_mul_le hγ hr hM

/-- The bounded-kernel estimate for the radial mass on a ball. -/
theorem eLpNorm_convolution_indicator_ball_norm_rpow_mul_le_top [Nontrivial E]
    {γ r M : ℝ} (hγ : -(finrank ℝ E : ℝ) < γ) (hr : 0 < r) {k : E → ℝ}
    (hk : AEStronglyMeasurable k volume) {φ : E → ℂ} (hφ : Measurable φ) (hM : ∀ v, ‖φ v‖ ≤ M) :
    eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (ball (0 : E) r).indicator (fun v => ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖)) ∞ volume ≤
        eLpNorm k ∞ volume * (ENNReal.ofReal M *
          (ENNReal.ofReal (finrank ℝ E * r ^ (finrank ℝ E + γ) / (finrank ℝ E + γ)) *
            volume (ball (0 : E) 1))) := by
  let f := (ball (0 : E) r).indicator (fun v => ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖)
  have hf : Measurable f :=
    (((measurable_norm.pow_const γ).complex_ofReal.mul hφ).norm).indicator measurableSet_ball
  refine (YoungConvolution.eLpNorm_convolution_le_top_left volume hk hf.aestronglyMeasurable).trans ?_
  gcongr
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  simp only [f, enorm_indicator_eq_indicator_enorm, enorm_norm,
    lintegral_indicator measurableSet_ball]
  exact lintegral_ball_enorm_norm_rpow_mul_le hγ hr hM

/-- Young's inequality for the far term of He, Proposition 2.2(ii),
with the power and logarithmic cases expressed by the same annulus formula. -/
theorem eLpNorm_convolution_indicator_annulus_norm_rpow_mul_le [Nontrivial E]
    {γ a R M : ℝ} (ha : 0 < a) (haR : a ≤ R)
    {k : E → ℝ} (hk : AEStronglyMeasurable k volume)
    {φ : E → ℂ} (hφ : Measurable φ) (hM : ∀ v, ‖φ v‖ ≤ M) :
    eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (norm ⁻¹' Ioc a R).indicator (fun v => ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖)) 2 volume ≤
        eLpNorm k 1 volume * ((ENNReal.ofReal M ^ (2 : ℝ) *
          (finrank ℝ E * volume (ball (0 : E) 1) *
            ENNReal.ofReal (if finrank ℝ E + γ * 2 = 0 then Real.log (R / a)
              else (R ^ (finrank ℝ E + γ * 2) - a ^ (finrank ℝ E + γ * 2)) /
                (finrank ℝ E + γ * 2)))) ^ (1 / 2 : ℝ)) := by
  let s : Set E := norm ⁻¹' Ioc a R
  let f := s.indicator (fun v => ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖)
  have hs : MeasurableSet s := measurable_norm measurableSet_Ioc
  have hf : Measurable f :=
    (((measurable_norm.pow_const γ).complex_ofReal.mul hφ).norm).indicator hs
  have hYoung := YoungConvolution.eLpNorm_convolution_le volume hk hf.aestronglyMeasurable
    (p := 2) (r := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at hYoung
  refine hYoung.trans ?_
  gcongr
  have hm : AEStronglyMeasurable (fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * φ v) (volume.restrict s) :=
    ((measurable_norm.pow_const γ).complex_ofReal.mul hφ).aestronglyMeasurable
  rw [show f = s.indicator (fun v => ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖) from rfl,
    eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet, eLpNorm_norm _ hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
  simp only [ENNReal.toReal_ofNat]
  exact ENNReal.rpow_le_rpow (lintegral_annulus_enorm_norm_rpow_mul_sq_le ha haR hM) (by norm_num)

/-- The localized power commutator written under a single integral.
The two integrability conditions for a bounded window kernel and a bounded
low-block cutoff follow from local integrability of the corresponding powers. -/
theorem integral_mul_norm_rpow_sub_integral_eq
    (κ Φ : E → ℂ) (v : E) (p : ℝ)
    (h₁ : Integrable (fun y => κ (v - y) * Φ y))
    (h₂ : Integrable (fun y => κ (v - y) * Φ y * ((‖y‖ ^ p : ℝ) : ℂ))) :
    (∫ y, κ (v - y) * Φ y) * ((‖v‖ ^ p : ℝ) : ℂ) -
      (∫ y, κ (v - y) * Φ y * ((‖y‖ ^ p : ℝ) : ℂ)) =
    ∫ y, κ (v - y) * Φ y * ((‖v‖ ^ p - ‖y‖ ^ p : ℝ) : ℂ) := by
  rw [← integral_mul_const, ← integral_sub (h₁.mul_const _) h₂]
  congr with y
  rw [Complex.ofReal_sub, mul_sub]

/-- The convolution majorant for the low-block commutator in He, Proposition 2.2.
Here `κ` is the frequency-window convolution kernel and `Φ` is the low
block. The exponent `p` is He’s `2ϖ`. -/
theorem enorm_integral_mul_norm_rpow_sub_le [Nontrivial E]
    (κ Φ : E → ℂ) (v : E) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    ‖∫ y, κ (v - y) * Φ y * ((‖v‖ ^ p - ‖y‖ ^ p : ℝ) : ℂ)‖ₑ ≤
      ∫⁻ y, ENNReal.ofReal (‖κ (v - y)‖ * ‖Φ y‖ *
        if p ≤ 1 then ‖v - y‖ * ‖y‖ ^ (p - 1)
        else p * (‖v - y‖ * ‖y‖ ^ (p - 1) + ‖v - y‖ ^ p)) := by
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [Measure.ae_ne volume (0 : E)] with y hy
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [← ofReal_norm, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  split_ifs with h
  · exact abs_norm_rpow_sub_norm_rpow_le_mul_of_le_one hy' hp h
  · exact abs_norm_rpow_sub_norm_rpow_le_mul_add_of_one_le hy' (lt_of_not_ge h).le hp2

/-- Decompose the majorant for the localized power commutator into ball and annulus
terms. The second displacement power occurs only for `p > 1`. -/
theorem enorm_integral_localizedPower_sub_le_ball_add_annulus [Nontrivial E]
    {κ φ : E → ℂ} (hκ : Measurable κ) (hφ : Measurable φ) {r R : ℝ}
    (hR : Function.support φ ⊆ closedBall 0 R) (v : E) (γ : ℝ)
    {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    let F := fun a q (y : E) =>
      ENNReal.ofReal (‖κ (v - y)‖ * ‖v - y‖ ^ a * (‖y‖ ^ q * ‖φ y‖))
    let B := fun a q =>
      (∫⁻ y in ball 0 r, F a q y ∂volume) + ∫⁻ y in norm ⁻¹' Ioc r R, F a q y ∂volume
    ‖∫ y, κ (v - y) * (((‖y‖ ^ γ : ℝ) : ℂ) * φ y) *
      ((‖v‖ ^ p - ‖y‖ ^ p : ℝ) : ℂ)‖ₑ ≤
        if p ≤ 1 then B 1 (γ + p - 1)
        else ENNReal.ofReal p * (B 1 (γ + p - 1) + B p γ) := by
  let F := fun (a q : ℝ) (y : E) =>
    ENNReal.ofReal (‖κ (v - y)‖ * ‖v - y‖ ^ a * (‖y‖ ^ q * ‖φ y‖))
  have hF (a q : ℝ) : Measurable (F a q) := by
    exact ENNReal.measurable_ofReal.comp (((hκ.comp (measurable_const.sub measurable_id)).norm.mul
      ((measurable_const.sub measurable_id).norm.pow_const a)).mul
        ((measurable_norm.pow_const q).mul hφ.norm))
  have hsplit (a q : ℝ) : ∫⁻ y, F a q y =
      (∫⁻ y in ball 0 r, F a q y ∂volume) + ∫⁻ y in norm ⁻¹' Ioc r R, F a q y ∂volume := by
    refine lintegral_eq_ball_add_annulus_of_support_subset_closedBall volume (hF a q) ?_
    intro y hy
    apply hR
    contrapose! hy
    simp [F, Function.notMem_support.mp hy]
  refine (enorm_integral_mul_norm_rpow_sub_le κ
    (fun y => ((‖y‖ ^ γ : ℝ) : ℂ) * φ y) v hp hp2).trans ?_
  dsimp only [F] at hsplit ⊢
  split_ifs with h
  · rw [← hsplit 1 (γ + p - 1)]
    apply le_of_eq
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : E)] with y hy
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _), Real.rpow_one]
    rw [show γ + p - 1 = γ + (p - 1) by ring,
      Real.rpow_add (norm_pos_iff.mpr hy)]
    congr 1
    ring
  · rw [← hsplit 1 (γ + p - 1), ← hsplit p γ, ← lintegral_add_left (hF 1 _)]
    rw [← lintegral_const_mul _ (show Measurable (fun y => F 1 (γ + p - 1) y + F p γ y)
      from (hF 1 _).add (hF p γ))]
    apply le_of_eq
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : E)] with y hy
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _), F]
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤
        ‖κ (v - y)‖ * ‖v - y‖ ^ (1 : ℝ) * (‖y‖ ^ (γ + p - 1) * ‖φ y‖))
        (by positivity : 0 ≤ ‖κ (v - y)‖ * ‖v - y‖ ^ p * (‖y‖ ^ γ * ‖φ y‖))]
    rw [← ENNReal.ofReal_mul hp.le, Real.rpow_one,
      show γ + p - 1 = γ + (p - 1) by ring, Real.rpow_add (norm_pos_iff.mpr hy)]
    congr 1
    ring

/-- The ball and annulus terms for a polynomially weighted Schwartz kernel
agree almost everywhere with the corresponding positive convolutions. -/
theorem ae_ball_add_annulus_power_eq_convolution [Nontrivial E]
    (κ : 𝓢(E, ℂ)) {a γ r R M : ℝ} (ha : 0 ≤ a) (hγ : -(finrank ℝ E : ℝ) < γ)
    (hr : 0 < r) (hrR : r ≤ R) {φ : E → ℂ} (hφ : Measurable φ)
    (hM : ∀ v, ‖φ v‖ ≤ M) :
    let k := fun x : E => ‖x‖ ^ a * ‖κ x‖
    let f := fun x : E => ‖((‖x‖ ^ γ : ℝ) : ℂ) * φ x‖
    let A := norm ⁻¹' Ioc r R
    ∀ᵐ x ∂volume,
      ((∫⁻ y in ball 0 r, ENNReal.ofReal (k (x - y) * f y) ∂volume) +
        ∫⁻ y in A, ENNReal.ofReal (k (x - y) * f y) ∂volume) =
      ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (ball 0 r).indicator f) x‖ₑ +
        ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] A.indicator f) x‖ₑ := by
  let k := fun x : E => ‖x‖ ^ a * ‖κ x‖
  let f := fun x : E => ‖((‖x‖ ^ γ : ℝ) : ℂ) * φ x‖
  let A : Set E := norm ⁻¹' Ioc r R
  have hs : MeasurableSet A := measurable_norm measurableSet_Ioc
  have hf : Measurable f := ((measurable_norm.pow_const γ).complex_ofReal.mul hφ).norm
  have hkn (x : E) : 0 ≤ k x := by dsimp [k]; positivity
  have hfn (s : Set E) (x : E) : 0 ≤ s.indicator f x := by
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      exact norm_nonneg _
    · simp [hx]
  have hb₁ : MemLp ((ball (0 : E) r).indicator f) 1 volume := by
    refine (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 ?_
    rw [eLpNorm_one_eq_lintegral_eNorm (hf.indicator measurableSet_ball).aestronglyMeasurable]
    simp only [ enorm_indicator_eq_indicator_enorm,
      lintegral_indicator measurableSet_ball]
    simp only [f, enorm_norm]
    exact (lintegral_ball_enorm_norm_rpow_mul_le hγ hr hM).trans_lt (by
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top))
  have hb₂ : MemLp (A.indicator f) 2 volume := by
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    have hm : AEStronglyMeasurable (fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * φ v) (volume.restrict A) :=
      ((measurable_norm.pow_const γ).complex_ofReal.mul hφ).aestronglyMeasurable
    rw [show A.indicator f = A.indicator (fun v => ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖) from rfl,
      eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet, eLpNorm_norm _ hm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
    simp only [ENNReal.toReal_ofNat]
    apply ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    refine ((lintegral_annulus_enorm_norm_rpow_mul_sq_le hr hrR hM).trans_lt ?_).ne
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top)
        ENNReal.ofReal_lt_top)
  have hnear := YoungConvolution.ae_enorm_convolution_eq_lintegral_of_nonneg volume
    (p := 1) (r := 2) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using FourierSchwartz.memLp_norm_rpow_mul_norm_schwartz κ two_ne_zero ha)
    (by simpa using hb₁) hkn (hfn _)
  have hfar := YoungConvolution.ae_enorm_convolution_eq_lintegral_of_nonneg volume
    (p := 2) (r := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using FourierSchwartz.memLp_norm_rpow_mul_norm_schwartz κ one_ne_zero ha)
    (by simpa using hb₂) hkn (hfn _)
  filter_upwards [hnear, hfar] with x hx₁ hx₂
  change (∫⁻ y in ball 0 r, ENNReal.ofReal (k (x - y) * f y) ∂volume) +
      (∫⁻ y in A, ENNReal.ofReal (k (x - y) * f y) ∂volume) = _
  rw [hx₁, hx₂, ← lintegral_indicator measurableSet_ball, ← lintegral_indicator hs]
  congr 1 <;> apply lintegral_congr <;> intro y
  · by_cases hy : y ∈ ball (0 : E) r <;> simp [hy]
  · by_cases hy : y ∈ A <;> simp [hy]

/-- The (L^2) norm of the power commutator is controlled by the sum of the
near and far convolution norms for each displacement moment. -/
theorem eLpNorm_integral_localizedPower_sub_le [Nontrivial E]
    (κ : 𝓢(E, ℂ)) {γ r R M : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {φ : E → ℂ} (hφ : Measurable φ) (hM : ∀ v, ‖φ v‖ ≤ M)
    (hR : Function.support φ ⊆ closedBall 0 R)
    {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2)
    (hγ : -(finrank ℝ E : ℝ) < γ) (hγp : -(finrank ℝ E : ℝ) < γ + p - 1) :
    let k := fun a (x : E) => ‖x‖ ^ a * ‖κ x‖
    let f := fun q (x : E) => ‖((‖x‖ ^ q : ℝ) : ℂ) * φ x‖
    let C := fun a q =>
      eLpNorm (k a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (ball 0 r).indicator (f q))
        2 volume +
      eLpNorm (k a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (norm ⁻¹' Ioc r R).indicator (f q)) 2 volume
    eLpNorm (fun v => ∫ y, κ (v - y) * (((‖y‖ ^ γ : ℝ) : ℂ) * φ y) *
      ((‖v‖ ^ p - ‖y‖ ^ p : ℝ) : ℂ)) 2 volume ≤
        if p ≤ 1 then C 1 (γ + p - 1)
        else ENNReal.ofReal p * (C 1 (γ + p - 1) + C p γ) := by
  let k (a : ℝ) (x : E) := ‖x‖ ^ a * ‖κ x‖
  let f (q : ℝ) (x : E) := ‖((‖x‖ ^ q : ℝ) : ℂ) * φ x‖
  let A : Set E := norm ⁻¹' Ioc r R
  let G (s : Set E) (a q : ℝ) : E → ℝ :=
    k a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] s.indicator (f q)
  let U (a q : ℝ) : E → ℝ :=
    (fun v => ‖G (ball 0 r) a q v‖) + (fun v => ‖G A a q v‖)
  have hmeas (s : Set E) (hs : MeasurableSet s) (a q : ℝ) :
      AEStronglyMeasurable (G s a q) volume := by
    have hk : Measurable (k a) := (measurable_norm.pow_const a).mul κ.continuous.norm.measurable
    have hf : Measurable (s.indicator (f q)) :=
      (((measurable_norm.pow_const q).complex_ofReal.mul hφ).norm).indicator hs
    exact hk.aestronglyMeasurable.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf.aestronglyMeasurable
  have hu (a q : ℝ) : AEStronglyMeasurable (U a q) volume :=
    (hmeas _ measurableSet_ball _ _).norm.add (hmeas _ (measurable_norm measurableSet_Ioc) _ _).norm
  have hnorm (a q : ℝ) :
      eLpNorm (U a q) 2 volume ≤ eLpNorm (G (ball 0 r) a q) 2 volume +
        eLpNorm (G A a q) 2 volume := by
    simpa only [U, eLpNorm_norm _ (hmeas _ measurableSet_ball a q),
      eLpNorm_norm _ (hmeas A (measurable_norm measurableSet_Ioc) a q)] using
        (eLpNorm_add_le (μ := volume) (f := fun v => ‖G (ball 0 r) a q v‖)
          (g := fun v => ‖G A a q v‖) (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hform (a q : ℝ) (ha : 0 ≤ a) (hq : -(finrank ℝ E : ℝ) < q) :
      ∀ᵐ v ∂volume,
        ((∫⁻ y in ball 0 r, ENNReal.ofReal (k a (v - y) * f q y) ∂volume) +
          ∫⁻ y in A, ENNReal.ofReal (k a (v - y) * f q y) ∂volume) = ‖U a q v‖ₑ := by
    filter_upwards [ae_ball_add_annulus_power_eq_convolution κ ha hq hr hrR hφ hM] with v hv
    rw [hv]
    change ‖G (ball 0 r) a q v‖ₑ + ‖G A a q v‖ₑ =
      ‖‖G (ball 0 r) a q v‖ + ‖G A a q v‖‖ₑ
    rw [Real.enorm_eq_ofReal (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
  have hF (q : ℝ) (y : E) : f q y = ‖y‖ ^ q * ‖φ y‖ := by
    simp [f, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) q)]
  have hk (v y : E) (a : ℝ) : ‖κ (v - y)‖ * ‖v - y‖ ^ a = k a (v - y) := by
    exact mul_comm _ _
  let T (v : E) := ∫ y, κ (v - y) * (((‖y‖ ^ γ : ℝ) : ℂ) * φ y) *
    ((‖v‖ ^ p - ‖y‖ ^ p : ℝ) : ℂ)
  have hTm : AEStronglyMeasurable T volume := by
    have hm : Measurable (fun z : E × E => κ (z.1 - z.2) *
        (((‖z.2‖ ^ γ : ℝ) : ℂ) * φ z.2) * ((‖z.1‖ ^ p - ‖z.2‖ ^ p : ℝ) : ℂ)) :=
      ((κ.continuous.measurable.comp measurable_sub).mul
        ((((measurable_norm.pow_const γ).complex_ofReal).mul hφ).comp measurable_snd)).mul
        ((((measurable_norm.comp measurable_fst).pow_const p).sub
          ((measurable_norm.comp measurable_snd).pow_const p)).complex_ofReal)
    exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hmain (v : E) := enorm_integral_localizedPower_sub_le_ball_add_annulus
    κ.continuous.measurable hφ (r := r) hR v γ hp hp2
  dsimp only at hmain ⊢
  simp_rw [← hF, hk] at hmain
  split_ifs with hp₁
  · refine (eLpNorm_mono_enorm_ae (g := U 1 (γ + p - 1)) hTm ?_).trans (hnorm 1 _)
    filter_upwards [hform 1 (γ + p - 1) zero_le_one hγp] with v hv
    simpa only [T, A, if_pos hp₁, hv] using hmain v
  · have he : eLpNorm T 2 volume ≤
        eLpNorm (p • (U 1 (γ + p - 1) + U p γ)) 2 volume := by
      refine eLpNorm_mono_enorm_ae hTm ?_
      filter_upwards [hform 1 (γ + p - 1) zero_le_one hγp, hform p γ hp.le hγ] with v h₁ h₂
      have hn (a q : ℝ) : 0 ≤ U a q v := add_nonneg (norm_nonneg _) (norm_nonneg _)
      simpa only [T, A, if_neg hp₁, h₁, h₂, Pi.smul_apply, Pi.add_apply, enorm_smul,
        Real.enorm_eq_ofReal hp.le, Real.enorm_eq_ofReal (add_nonneg (hn _ _) (hn _ _)),
        ENNReal.ofReal_add (hn _ _) (hn _ _), Real.enorm_eq_ofReal (hn _ _)] using hmain v
    refine he.trans ?_
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hp.le]
    gcongr
    exact (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
      (add_le_add (hnorm _ _) (hnorm _ _))

/-- For a fixed Schwartz kernel the localized power commutator has finite
(L²) norm throughout the local integrability range of its two radial factors. -/
theorem eLpNorm_integral_localizedPower_sub_ne_top [Nontrivial E]
    (κ : 𝓢(E, ℂ)) {γ R M : ℝ} (hR : 1 ≤ R)
    {φ : E → ℂ} (hφ : Measurable φ) (hM : ∀ v, ‖φ v‖ ≤ M)
    (hs : Function.support φ ⊆ closedBall 0 R)
    {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2)
    (hγ : -(finrank ℝ E : ℝ) < γ) (hγp : -(finrank ℝ E : ℝ) < γ + p - 1) :
    eLpNorm (fun v => ∫ y, κ (v - y) * (((‖y‖ ^ γ : ℝ) : ℂ) * φ y) *
      ((‖v‖ ^ p - ‖y‖ ^ p : ℝ) : ℂ)) 2 volume ≠ ⊤ := by
  let k (a : ℝ) (x : E) := ‖x‖ ^ a * ‖κ x‖
  let f (q : ℝ) (x : E) := ‖((‖x‖ ^ q : ℝ) : ℂ) * φ x‖
  let C (a q : ℝ) :=
    eLpNorm (k a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (ball 0 1).indicator (f q)) 2 volume +
    eLpNorm (k a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (norm ⁻¹' Ioc 1 R).indicator (f q)) 2 volume
  have hC (a q : ℝ) (ha : 0 ≤ a) (hq : -(finrank ℝ E : ℝ) < q) : C a q ≠ ⊤ := by
    have hmeas : AEStronglyMeasurable (k a) volume :=
      ((measurable_norm.pow_const a).mul κ.continuous.norm.measurable).aestronglyMeasurable
    have h₂ := (FourierSchwartz.memLp_norm_rpow_mul_norm_schwartz κ two_ne_zero ha).eLpNorm_ne_top
    have h₁ := (FourierSchwartz.memLp_norm_rpow_mul_norm_schwartz κ one_ne_zero ha).eLpNorm_ne_top
    apply ENNReal.add_ne_top.mpr
    refine ⟨ne_top_of_le_ne_top ?_ (eLpNorm_convolution_indicator_ball_norm_rpow_mul_le
      hq zero_lt_one hmeas hφ hM),
        ne_top_of_le_ne_top ?_ (eLpNorm_convolution_indicator_annulus_norm_rpow_mul_le
          (γ := q) zero_lt_one hR hmeas hφ hM)⟩
    · exact ENNReal.mul_ne_top h₂ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne))
    · apply ENNReal.mul_ne_top h₁ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_)
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne)
          ENNReal.ofReal_ne_top)
  have h := eLpNorm_integral_localizedPower_sub_le κ zero_lt_one hR hφ hM hs hp hp2 hγ hγp
  refine ne_top_of_le_ne_top ?_ h
  dsimp only
  split_ifs
  · exact hC 1 (γ + p - 1) zero_le_one hγp
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
      ⟨hC 1 (γ + p - 1) zero_le_one hγp, hC p γ hp.le hγ⟩)

/-- The far convolution has an (L^infty) bound from the (L^1) window
moment and the larger of the two endpoint values of the radial power. -/
theorem eLpNorm_convolution_indicator_annulus_norm_rpow_mul_le_top
    {γ r R M : ℝ} (hr : 0 < r)
    {k : E → ℝ} (hk : AEStronglyMeasurable k volume)
    {φ : E → ℂ} (hφ : Measurable φ) (hM : ∀ v, ‖φ v‖ ≤ M) :
    eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (norm ⁻¹' Ioc r R).indicator (fun v => ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖)) ∞ volume ≤
        eLpNorm k 1 volume * ENNReal.ofReal (M * max (r ^ γ) (R ^ γ)) := by
  have hf : AEStronglyMeasurable
      ((norm ⁻¹' Ioc r R).indicator (fun v => ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖)) volume :=
    ((((measurable_norm.pow_const γ).complex_ofReal.mul hφ).norm).indicator
      (measurable_norm measurableSet_Ioc)).aestronglyMeasurable
  refine (YoungConvolution.eLpNorm_convolution_le_top_right volume hk hf).trans ?_
  gcongr
  rw [eLpNorm_exponent_top hf]
  refine eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ norm ⁻¹' Ioc r R
  · rw [indicator_of_mem hx, enorm_norm, ← ofReal_norm, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    apply ENNReal.ofReal_le_ofReal
    have hpow : ‖x‖ ^ γ ≤ max (r ^ γ) (R ^ γ) := by
      by_cases hγ : 0 ≤ γ
      · exact (Real.rpow_le_rpow (norm_nonneg _) hx.2 hγ).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hr hx.1.le (le_of_not_ge hγ)).trans (le_max_left _ _)
    rw [mul_comm M]
    exact mul_le_mul hpow (hM x) (norm_nonneg _) (Real.rpow_nonneg hr.le _ |>.trans
      (le_max_left _ _))
  · simp [indicator_of_notMem hx]

/-- The localized power commutator is dominated by separate near and far
majorants. Their respective norms can be taken in different spaces. -/
theorem exists_norm_integral_localizedPower_sub_le_near_add_far_of_one_le [Nontrivial E]
    (κ : 𝓢(E, ℂ)) {γ r R M : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {φ : E → ℂ} (hφ : Measurable φ) (hM : ∀ v, ‖φ v‖ ≤ M)
    (hR : Function.support φ ⊆ closedBall 0 R)
    {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2)
    (hγ : -(finrank ℝ E : ℝ) < γ) (hγp : -(finrank ℝ E : ℝ) < γ + p - 1)
    {t : ℝ≥0∞} (ht : 1 ≤ t) :
    let k := fun a (x : E) => ‖x‖ ^ a * ‖κ x‖
    let f := fun q (x : E) => ‖((‖x‖ ^ q : ℝ) : ℂ) * φ x‖
    let C := fun s a q => k a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] s.indicator (f q)
    let U := fun s t => if p ≤ 1 then eLpNorm (C s 1 (γ + p - 1)) t volume else
      ENNReal.ofReal p * (eLpNorm (C s 1 (γ + p - 1)) t volume + eLpNorm (C s p γ) t volume)
    ∃ B₁ B₂ : E → ℝ, eLpNorm B₁ t volume ≤ U (ball 0 r) t ∧
      eLpNorm B₂ ∞ volume ≤ U (norm ⁻¹' Ioc r R) ∞ ∧
      ∀ᵐ v ∂volume, ‖∫ y, κ (v - y) * (((‖y‖ ^ γ : ℝ) : ℂ) * φ y) *
        ((‖v‖ ^ p - ‖y‖ ^ p : ℝ) : ℂ)‖ ≤ ‖B₁ v‖ + ‖B₂ v‖ := by
  let k (a : ℝ) (x : E) := ‖x‖ ^ a * ‖κ x‖
  let f (q : ℝ) (x : E) := ‖((‖x‖ ^ q : ℝ) : ℂ) * φ x‖
  let A : Set E := norm ⁻¹' Ioc r R
  let C (s : Set E) (a q : ℝ) : E → ℝ :=
    k a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] s.indicator (f q)
  let B (s : Set E) : E → ℝ :=
    if p ≤ 1 then fun v => ‖C s 1 (γ + p - 1) v‖ else
      p • ((fun v => ‖C s 1 (γ + p - 1) v‖) + fun v => ‖C s p γ v‖)
  have hB (s : Set E) (hs : MeasurableSet s) {t : ℝ≥0∞} (ht : 1 ≤ t) :
      eLpNorm (B s) t volume ≤
        if p ≤ 1 then eLpNorm (C s 1 (γ + p - 1)) t volume else
          ENNReal.ofReal p *
            (eLpNorm (C s 1 (γ + p - 1)) t volume + eLpNorm (C s p γ) t volume) := by
    have hmeas (a q : ℝ) : AEStronglyMeasurable (C s a q) volume := by
      have hk : Measurable (k a) :=
        (measurable_norm.pow_const a).mul κ.continuous.norm.measurable
      have hf : Measurable (s.indicator (f q)) :=
        (((measurable_norm.pow_const q).complex_ofReal.mul hφ).norm).indicator hs
      exact hk.aestronglyMeasurable.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf.aestronglyMeasurable
    unfold B
    split_ifs with hp₁
    · exact (eLpNorm_norm _ (hmeas 1 (γ + p - 1))).le
    · rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hp.le]
      gcongr
      simpa only [eLpNorm_norm _ (hmeas 1 (γ + p - 1)), eLpNorm_norm _ (hmeas p γ)] using
        (eLpNorm_add_le (μ := volume) (f := fun v => ‖C s 1 (γ + p - 1) v‖)
          (g := fun v => ‖C s p γ v‖) ht)
  refine ⟨B (ball 0 r), B A, ?_, ?_, ?_⟩
  · exact hB _ measurableSet_ball ht
  · exact hB A (measurable_norm measurableSet_Ioc) le_top
  · have hconv (a q : ℝ) (ha : 0 ≤ a) (hq : -(finrank ℝ E : ℝ) < q) :
        ∀ᵐ v ∂volume,
          ((∫⁻ y in ball 0 r, ENNReal.ofReal (k a (v - y) * f q y) ∂volume) +
            ∫⁻ y in A, ENNReal.ofReal (k a (v - y) * f q y) ∂volume) =
            ‖C (ball 0 r) a q v‖ₑ + ‖C A a q v‖ₑ :=
      ae_ball_add_annulus_power_eq_convolution κ ha hq hr hrR hφ hM
    have hF (q : ℝ) (y : E) : f q y = ‖y‖ ^ q * ‖φ y‖ := by
      simp [f, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) q)]
    have hk (v y : E) (a : ℝ) : ‖κ (v - y)‖ * ‖v - y‖ ^ a = k a (v - y) :=
      mul_comm _ _
    filter_upwards [hconv 1 (γ + p - 1) zero_le_one hγp, hconv p γ hp.le hγ] with v h₁ h₂
    have h := enorm_integral_localizedPower_sub_le_ball_add_annulus
      κ.continuous.measurable hφ (r := r) hR v γ hp hp2
    dsimp only at h
    simp_rw [← hF, hk] at h
    have hn (s : Set E) (a q : ℝ) : 0 ≤ ‖C s a q v‖ := norm_nonneg _
    apply ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ‖B (ball 0 r) v‖ + ‖B A v‖) |>.1
    rw [ofReal_norm, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    split_ifs at h with hp₁
    · rw [h₁] at h
      simpa only [B, if_pos hp₁, Real.norm_of_nonneg (hn _ _ _), ofReal_norm] using h
    · rw [h₁, h₂] at h
      simp only [B, if_neg hp₁, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have hpos (s : Set E) : 0 ≤ p * (‖C s 1 (γ + p - 1) v‖ + ‖C s p γ v‖) :=
        mul_nonneg hp.le (add_nonneg (hn _ _ _) (hn _ _ _))
      rw [Real.norm_of_nonneg (hpos (ball 0 r)), Real.norm_of_nonneg (hpos A)]
      simp only [ENNReal.ofReal_mul hp.le, ENNReal.ofReal_add (hn _ _ _) (hn _ _ _), ofReal_norm]
      exact h.trans_eq (by simp only [mul_add]; ac_rfl)

/-- The split commutator estimate with an `L²` near term. -/
theorem exists_norm_integral_localizedPower_sub_le_near_add_far [Nontrivial E]
    (κ : 𝓢(E, ℂ)) {γ r R M : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {φ : E → ℂ} (hφ : Measurable φ) (hM : ∀ v, ‖φ v‖ ≤ M)
    (hR : Function.support φ ⊆ closedBall 0 R)
    {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2)
    (hγ : -(finrank ℝ E : ℝ) < γ) (hγp : -(finrank ℝ E : ℝ) < γ + p - 1) :
    let k := fun a (x : E) => ‖x‖ ^ a * ‖κ x‖
    let f := fun q (x : E) => ‖((‖x‖ ^ q : ℝ) : ℂ) * φ x‖
    let C := fun s a q => k a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] s.indicator (f q)
    let U := fun s t => if p ≤ 1 then eLpNorm (C s 1 (γ + p - 1)) t volume else
      ENNReal.ofReal p * (eLpNorm (C s 1 (γ + p - 1)) t volume + eLpNorm (C s p γ) t volume)
    ∃ B₁ B₂ : E → ℝ, eLpNorm B₁ 2 volume ≤ U (ball 0 r) 2 ∧
      eLpNorm B₂ ∞ volume ≤ U (norm ⁻¹' Ioc r R) ∞ ∧
      ∀ᵐ v ∂volume, ‖∫ y, κ (v - y) * (((‖y‖ ^ γ : ℝ) : ℂ) * φ y) *
        ((‖v‖ ^ p - ‖y‖ ^ p : ℝ) : ℂ)‖ ≤ ‖B₁ v‖ + ‖B₂ v‖ :=
  exists_norm_integral_localizedPower_sub_le_near_add_far_of_one_le
    κ hr hrR hφ hM hR hp hp2 hγ hγp (by norm_num)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The finite decomposition of a localized power into rescaled cutoff
differences and a smaller copy of the original cutoff. -/
theorem sum_range_norm_rpow_mul_cutoff_sub (φ : E → ℂ) (γ : ℝ) (n : ℕ) (x : E) :
    (∑ j ∈ Finset.range n, ((‖x‖ ^ γ : ℝ) : ℂ) *
      (φ ((2 : ℝ) ^ j • x) - φ ((2 : ℝ) • ((2 : ℝ) ^ j • x)))) =
        ((‖x‖ ^ γ : ℝ) : ℂ) * (φ x - φ ((2 : ℝ) ^ n • x)) := by
  rw [← Finset.mul_sum]
  simp_rw [smul_smul, mul_comm (2 : ℝ), ← pow_succ]
  rw [Finset.sum_range_sub']
  simp

/-- The Fourier transform of the small-ball remainder of the cutoff
decomposition is bounded by its radial mass, uniformly in frequency. -/
theorem enorm_fourier_norm_rpow_mul_le_of_support_subset_ball [Nontrivial E]
    {γ r M : ℝ} (hγ : -(finrank ℝ E : ℝ) < γ) (hr : 0 < r)
    {φ : E → ℂ} (hM : ∀ v, ‖φ v‖ ≤ M) (hs : Function.support φ ⊆ ball 0 r) (ξ : E) :
    ‖𝓕 (fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * φ v) ξ‖ₑ ≤
      ENNReal.ofReal M * (ENNReal.ofReal
        (finrank ℝ E * r ^ (finrank ℝ E + γ) / (finrank ℝ E + γ)) * volume (ball (0 : E) 1)) := by
  rw [Real.fourier_eq]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc
    _ = ∫⁻ v in ball 0 r, ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖ₑ ∂volume := by
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun v => ?_
      by_cases hv : v ∈ ball (0 : E) r
      · simp [indicator_of_mem hv, ← ofReal_norm]
      · have hz : φ v = 0 := Function.notMem_support.mp (fun h => hv (hs h))
        simp [indicator_of_notMem hv, hz]
    _ ≤ _ := lintegral_ball_enorm_norm_rpow_mul_le hγ hr hM

/-- Fourier decomposition of a localized power into finitely many annular
pieces and a small-ball remainder. -/
theorem fourier_norm_rpow_mul_eq_sum_annular_add [Nontrivial E]
    {γ R M : ℝ} (hγ : -(finrank ℝ E : ℝ) < γ)
    {φ : E → ℂ} (hφ : Measurable φ) (hM : ∀ v, ‖φ v‖ ≤ M)
    (hs : Function.support φ ⊆ ball 0 R) (n : ℕ) (ξ : E) :
    let f := fun j (v : E) => ((‖v‖ ^ γ : ℝ) : ℂ) * φ ((2 : ℝ) ^ j • v)
    𝓕 (f 0) ξ =
      (∑ j ∈ Finset.range n, 𝓕 (f j - f (j + 1)) ξ) + 𝓕 (f n) ξ := by
  let f := fun j (v : E) => ((‖v‖ ^ γ : ℝ) : ℂ) * φ ((2 : ℝ) ^ j • v)
  have hfi (j : ℕ) : Integrable (f j) := by
    let N := (2 : ℝ) ^ j
    have hN : 0 < N := pow_pos two_pos j
    apply integrable_norm_rpow_mul_of_support_subset_ball (R := R / N) hγ
      (hφ.comp (by fun_prop : Measurable (fun v : E => N • v))) (fun v => hM _)
    intro v hv
    have hm : N • v ∈ ball (0 : E) R := hs hv
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hN] at hm
    rw [mem_ball_zero_iff, lt_div_iff₀ hN]
    simpa only [mul_comm] using hm
  have hsub (j : ℕ) : 𝓕 (f j - f (j + 1)) ξ = 𝓕 (f j) ξ - 𝓕 (f (j + 1)) ξ := by
    simp only [Real.fourier_eq, Pi.sub_apply, smul_sub]
    rw [integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 (hfi j))
      ((Real.fourierIntegral_convergent_iff ξ).2 (hfi (j + 1)))]
  change 𝓕 (f 0) ξ = (∑ j ∈ Finset.range n, 𝓕 (f j - f (j + 1)) ξ) + 𝓕 (f n) ξ
  simp_rw [hsub]
  rw [Finset.sum_range_sub' (fun j => 𝓕 (f j) ξ)]
  abel

/-- Dyadic Fourier decay of a localized power, including derivatives.
The loss in the physical homogeneity is offset by the derivative order in
the frequency decay. -/
theorem norm_iteratedFDeriv_fourier_norm_rpow_mul_le_of_dyadic_le [Nontrivial E]
    {γ R M : ℝ} {k m : ℕ} (hγ : -(finrank ℝ E : ℝ) < γ)
    (hm : (finrank ℝ E : ℝ) + γ + k < m) (hR : 0 < R)
    {φ : E → ℂ} (hφ : ContDiff ℝ m φ) (hM : ∀ v, ‖φ v‖ ≤ M)
    (hs : Function.support φ ⊆ ball 0 R)
    {c : ℂ} (hflat : φ =ᶠ[𝓝 0] fun _ => c) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ ξ : E, ‖iteratedFDeriv ℝ k (𝓕 (fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * φ v)) ξ‖ ≤ C) ∧
      ∀ n : ℕ, ∀ ξ : E, (2 : ℝ) ^ n ≤ ‖ξ‖ →
        ‖iteratedFDeriv ℝ k (𝓕 (fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * φ v)) ξ‖ ≤
          C * ((2 : ℝ) ^ n) ^ (-((finrank ℝ E : ℝ) + γ + k)) := by
  let b : ℝ := (finrank ℝ E : ℝ) + γ + k
  let F : (E → ℂ) → E → ℂ := fun θ => 𝓕 (fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * θ v)
  let ψ : E → ℂ := fun v => φ v - φ ((2 : ℝ) • v)
  have hψ : ContDiff ℝ m ψ := hφ.sub (hφ.comp (contDiff_const.smul contDiff_id))
  have hψ₀ : ψ =ᶠ[𝓝 0] fun _ => 0 := by
    have hcont : Continuous (fun v : E => (2 : ℝ) • v) := by fun_prop
    have ht : Filter.Tendsto (fun v : E => (2 : ℝ) • v) (𝓝 0) (𝓝 0) := by
      simpa using hcont.continuousAt (x := (0 : E)).tendsto
    filter_upwards [hflat, hflat.comp_tendsto ht] with v h₁ h₂
    change φ ((2 : ℝ) • v) = c at h₂
    simp only [ψ, h₁, h₂, sub_self]
  have hψs : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) R) ?_
    intro v hv
    have hv' : R < ‖v‖ := by simpa [mem_closedBall_zero_iff] using hv
    have hvs : φ v = 0 := Function.notMem_support.mp
      (fun h => hv (ball_subset_closedBall (hs h)))
    have hsv : φ ((2 : ℝ) • v) = 0 := Function.notMem_support.mp (fun h => by
      have hh := hs h
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos] at hh
      nlinarith [norm_nonneg v])
    simp [ψ, hvs, hsv]
  let P : E → ℂ := fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * ψ v
  have hP : ContDiff ℝ m P := contDiff_norm_rpow_mul_of_eventuallyEq_zero hψ hψ₀
  have hPs : HasCompactSupport P := hψs.mul_left
  have hPi (i j : ℕ) (_hi : i ≤ (k : ℕ∞)) (hj : j ≤ (m : ℕ∞)) :
      Integrable (fun v => ‖v‖ ^ i * ‖iteratedFDeriv ℝ j P v‖) := by
    have hc := hP.continuous_iteratedFDeriv (m := j) (by exact_mod_cast hj)
    exact ((continuous_norm.pow i).mul hc.norm).integrable_of_hasCompactSupport
      ((hPs.iteratedFDeriv j).norm.mul_left)
  let A : ℝ := (2 * Real.pi) ^ k * (2 * k + 2) ^ m *
    ∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (m + 1),
      ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 P v‖
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => by positivity)
  have hmoment (i : ℕ) : Integrable (fun v => ‖v‖ ^ i *
      ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖) := by
    have hi : -(finrank ℝ E : ℝ) < γ + i := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have he : ∀ᵐ v : E ∂volume, v ≠ 0 := Measure.ae_ne volume 0
    refine (integrable_norm_rpow_mul_of_support_subset_ball hi hφ.continuous.measurable hM hs
      ).norm.congr ?_
    filter_upwards [he] with v hv
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg v) _),
      Real.rpow_add_natCast (norm_ne_zero_iff.mpr hv)]
    rw [abs_of_nonneg (pow_nonneg (norm_nonneg v) i)]
    ring
  have hFφ : ContDiff ℝ k (F φ) := Real.contDiff_fourier (N := (k : ℕ∞))
    (fun i _ => hmoment i)
  have hFψ : ContDiff ℝ k (F ψ) := by
    apply Real.contDiff_fourier (N := (k : ℕ∞))
    intro i hi
    simpa only [norm_iteratedFDeriv_zero] using hPi i 0 hi (by simp)
  let f (j : ℕ) : E → ℂ := fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * φ ((2 : ℝ) ^ j • v)
  have hfi (j : ℕ) : Integrable (f j) := by
    apply integrable_norm_rpow_mul_of_support_subset_ball (R := R / (2 : ℝ) ^ j) hγ
      (hφ.continuous.measurable.comp (by fun_prop)) (fun _ => hM _)
    intro v hv
    have hh := hs hv
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos two_pos j)] at hh
    rw [mem_ball_zero_iff, lt_div_iff₀ (pow_pos two_pos j)]
    simpa only [mul_comm] using hh
  have hscale (θ : E → ℂ) (r : ℝ) (hr : 0 < r) :
      𝓕 (fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * θ (r⁻¹ • v)) =
        fun ξ => r ^ (γ + finrank ℝ E) • F θ (r • ξ) := by
    funext ξ
    exact (fourier_norm_rpow_mul_rescaled γ θ hr ξ).trans (by simp [F, Complex.real_smul])
  have hDscale (θ : E → ℂ) (r : ℝ) (hr : 0 < r) (hθ : ContDiff ℝ k (F θ)) (ξ : E) :
      ‖iteratedFDeriv ℝ k (𝓕 (fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * θ (r⁻¹ • v))) ξ‖ =
        r ^ b * ‖iteratedFDeriv ℝ k (F θ) (r • ξ)‖ := by
    have hc : ContDiff ℝ k (fun z : E => F θ (r • z)) :=
      hθ.comp (contDiff_const.smul contDiff_id)
    rw [hscale θ r hr, iteratedFDeriv_const_smul_apply' hc.contDiffAt,
      iteratedFDeriv_comp_const_smul r hθ, smul_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), ← Real.rpow_natCast r k, ← Real.rpow_add hr]
    congr 2
    dsimp [b]
    ring
  have hfj (j : ℕ) : ContDiff ℝ k (𝓕 (f j)) := by
    have hr : 0 < ((2 : ℝ) ^ j)⁻¹ := by positivity
    unfold f
    rw [← inv_inv ((2 : ℝ) ^ j), hscale φ _ hr]
    exact (hFφ.comp (contDiff_const.smul contDiff_id)).const_smul _
  have hsub (j : ℕ) : 𝓕 (f j) - 𝓕 (f (j + 1)) =
      𝓕 (fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * ψ ((2 : ℝ) ^ j • v)) := by
    have hform : (fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * ψ ((2 : ℝ) ^ j • v)) =
        f j - f (j + 1) := by
      funext v
      simp only [ψ, f, Pi.sub_apply, mul_sub, smul_smul, pow_succ, mul_comm (2 : ℝ)]
    rw [hform]
    funext ξ
    simp only [Real.fourier_eq, Pi.sub_apply, smul_sub]
    rw [integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 (hfi j))
      ((Real.fourierIntegral_convergent_iff ξ).2 (hfi (j + 1)))]
  let D : ℝ := ∫ v, ‖VectorFourier.fourierPowSMulRight (innerSL ℝ)
    (fun u => ((‖u‖ ^ γ : ℝ) : ℂ) * φ u) v k‖
  have hD : 0 ≤ D := integral_nonneg fun _ => norm_nonneg _
  have hunif (ξ : E) : ‖iteratedFDeriv ℝ k (F φ) ξ‖ ≤ D := by
    unfold F
    rw [Real.iteratedFDeriv_fourier (N := (k : ℕ∞)) (fun i _ => hmoment i)
      (((Complex.continuous_ofReal.measurable.comp (measurable_norm.pow_const γ)).mul
        hφ.continuous.measurable).aestronglyMeasurable) (le_refl (k : ℕ∞))]
    exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have hC : 0 ≤ A / ((2 : ℝ) ^ ((m : ℝ) - b) - 1) :=
    div_nonneg hA (sub_nonneg.mpr
      (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (sub_pos.mpr hm)).le)
  refine ⟨_, add_nonneg hC hD, fun ξ => (hunif ξ).trans (le_add_of_nonneg_left hC), ?_⟩
  intro n ξ hξ
  let G (j : ℕ) := iteratedFDeriv ℝ k (𝓕 (f j)) ξ
  have hN : 0 < (2 : ℝ) ^ n := pow_pos two_pos _
  have hstep (j : ℕ) : ‖G j - G (j + 1)‖ ≤
      A * ((2 : ℝ) ^ n) ^ (-(m : ℝ)) * ((2 : ℝ) ^ j) ^ ((m : ℝ) - b) := by
    have hj : 0 < (2 : ℝ) ^ j := pow_pos two_pos _
    let r := ((2 : ℝ) ^ j)⁻¹
    have hr : 0 < r := inv_pos.mpr hj
    have hscale' : ‖G j - G (j + 1)‖ =
        r ^ b * ‖iteratedFDeriv ℝ k (F ψ) (r • ξ)‖ := by
      dsimp only [G]
      rw [← Pi.sub_apply, ← iteratedFDeriv_sub (hfj j) (hfj (j + 1)), hsub]
      simpa only [r, inv_inv] using hDscale ψ r hr hFψ ξ
    have hd := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := (k : ℕ∞)) (N := (m : ℕ∞))
      (by exact_mod_cast hP) hPi (le_refl (k : ℕ∞)) (le_refl (m : ℕ∞)) (r • ξ)
    change ‖r • ξ‖ ^ m * ‖iteratedFDeriv ℝ k (F ψ) (r • ξ)‖ ≤ A at hd
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow] at hd
    have hpos : 0 < r ^ m * ((2 : ℝ) ^ n) ^ m := by positivity
    have hd' := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN.le hξ m) (by positivity : 0 ≤ r ^ m))
      (norm_nonneg (iteratedFDeriv ℝ k (F ψ) (r • ξ)))).trans hd
    rw [mul_comm _ ‖iteratedFDeriv ℝ k (F ψ) (r • ξ)‖] at hd'
    rw [hscale']
    refine (mul_le_mul_of_nonneg_left ((le_div_iff₀ hpos).2 hd') (by positivity)).trans_eq ?_
    dsimp only [r]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ j)⁻¹ m, ← Real.rpow_natCast ((2 : ℝ) ^ n) m,
      Real.inv_rpow hj.le, Real.inv_rpow hj.le, ← Real.rpow_neg hj.le,
      div_eq_mul_inv, mul_inv, inv_inv, ← Real.rpow_neg hN.le]
    calc
      _ = A * ((2 : ℝ) ^ n) ^ (-(m : ℝ)) *
          (((2 : ℝ) ^ j) ^ (-b) * ((2 : ℝ) ^ j) ^ (m : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hj, neg_add_eq_sub]
  have hend : ‖G n‖ ≤ D * ((2 : ℝ) ^ n) ^ (-b) := by
    have hh := hDscale φ (((2 : ℝ) ^ n)⁻¹) (inv_pos.mpr hN) hFφ ξ
    rw [inv_inv, Real.inv_rpow hN.le, ← Real.rpow_neg hN.le] at hh
    dsimp only [G, f]
    rw [hh, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hunif _) (by positivity)
  simpa only [G, f, pow_zero, one_smul] using
    DyadicSums.norm_zero_le_dyadic_of_norm_sub_le G n hm hA (fun j _ => hstep j) hend

/-- Frequency decay of a compactly localized power, at a dyadic lower bound
for the frequency. The exponent is the radial power plus the dimension. -/
theorem norm_fourier_norm_rpow_mul_le_of_dyadic_le [Nontrivial E]
    {γ R M : ℝ} {m : ℕ} (hγ : -(finrank ℝ E : ℝ) < γ)
    (hm : (finrank ℝ E : ℝ) + γ < m) (hR : 0 < R)
    {φ : E → ℂ} (hφ : ContDiff ℝ m φ) (hM : ∀ v, ‖φ v‖ ≤ M)
    (hs : Function.support φ ⊆ ball 0 R)
    {c : ℂ} (hflat : φ =ᶠ[𝓝 0] fun _ => c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ ξ : E, (2 : ℝ) ^ n ≤ ‖ξ‖ →
      ‖𝓕 (fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * φ v) ξ‖ ≤
        C * ((2 : ℝ) ^ n) ^ (-((finrank ℝ E : ℝ) + γ)) := by
  obtain ⟨C, hC, _, h⟩ := norm_iteratedFDeriv_fourier_norm_rpow_mul_le_of_dyadic_le
    (k := 0) hγ (by simpa using hm) hR hφ hM hs hflat
  exact ⟨C, hC, by simpa only [Nat.cast_zero, add_zero, norm_iteratedFDeriv_zero] using h⟩

/-- Fourier decay for every derivative of a localized power above the
local integrability threshold. This is the dimension-general form of He (2.10).
Only a finite number of derivatives of the cutoff is needed for any fixed order. -/
theorem norm_iteratedFDeriv_fourier_norm_rpow_mul_le [Nontrivial E]
    {γ R M : ℝ} {k m : ℕ} (hγ : -(finrank ℝ E : ℝ) < γ)
    (hm : (finrank ℝ E : ℝ) + γ + k < m) (hR : 0 < R)
    {φ : E → ℂ} (hφ : ContDiff ℝ m φ) (hM : ∀ v, ‖φ v‖ ≤ M)
    (hs : Function.support φ ⊆ ball 0 R)
    {c : ℂ} (hflat : φ =ᶠ[𝓝 0] fun _ => c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : E,
      ‖iteratedFDeriv ℝ k (𝓕 (fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * φ v)) ξ‖ ≤
        C * (Real.sqrt (1 + ‖ξ‖ ^ 2)) ^ (-((finrank ℝ E : ℝ) + γ + k)) := by
  let b : ℝ := (finrank ℝ E : ℝ) + γ + k
  have hb : 0 ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨C, hC, huni, hdyadic⟩ :=
    norm_iteratedFDeriv_fourier_norm_rpow_mul_le_of_dyadic_le hγ hm hR hφ hM hs hflat
  refine ⟨(C + C) * (4 : ℝ) ^ b, by positivity, fun ξ => ?_⟩
  have h := DyadicSums.le_mul_one_add_rpow_of_le_dyadic (norm_nonneg ξ) hb hC hC
    (huni ξ) (fun n hn => hdyadic n ξ hn)
  refine h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ?_ ?_ ?_)
    (by positivity))
  · exact Real.sqrt_pos.2 (by positivity)
  · exact (Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith [norm_nonneg ξ]⟩
  · exact neg_nonpos.mpr hb

end PDEResLib
