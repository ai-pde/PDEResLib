import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.BlockFourier
import PDEResLib.Toolkit.MeasureTheory.Kernels.MixedKernelL2Bound
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.FourierL2Integrable

/-! # Window localization for the two-block pseudodifferential estimate -/

open MeasureTheory SchwartzMap FourierTransform Set Filter
open scoped Real RealInnerProductSpace ENNReal ComplexConjugate ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "P" => WithLp 2 (E × E)

/-- The projection of phase space to the position variable. -/
private abbrev fstL : P →L[ℝ] E := WithLp.fstL 2 ℝ E E

/-- The projection of phase space to the frequency variable. -/
private abbrev sndL : P →L[ℝ] E := WithLp.sndL 2 ℝ E E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A product of two compactly supported functions of `x` and of `ξ` has compact support in phase
space. -/
private theorem hasCompactSupport_separated_mul {f g : E → ℂ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (fun z : P ↦ f (fstL z) * g (sndL z)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  apply HasCompactSupport.of_support_subset_isCompact
    ((hf.prod hg).image e.symm.continuous)
  intro z hz
  have h := Function.mem_support.mp hz
  refine ⟨e z, ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩, e.symm_apply_apply z⟩
  · exact Function.mem_support.mpr fun hz ↦ h (by
      change f (fstL z) = 0 at hz
      rw [hz, zero_mul])
  · exact Function.mem_support.mpr fun hz ↦ h (by
      change g (sndL z) = 0 at hz
      rw [hz, mul_zero])

/-- The fixed two-variable cutoff with the bilinear Fourier phase. -/
def symbolWindow (w : 𝓢(E, ℂ)) (z : P) : ℂ :=
  conj (w (fstL z)) * conj (w (sndL z)) * (𝐞 (⟪fstL z, sndL z⟫) : ℂ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The phase-space window has compact support. -/
theorem hasCompactSupport_symbolWindow (w : 𝓢(E, ℂ))
    (hw : HasCompactSupport (w : E → ℂ)) : HasCompactSupport (symbolWindow w) := by
  have hc : HasCompactSupport (fun x ↦ conj (w x)) := hw.comp_left (by simp)
  exact (hasCompactSupport_separated_mul hc hc).mul_right

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The phase-space window is smooth. -/
theorem contDiff_symbolWindow (w : 𝓢(E, ℂ)) : ContDiff ℝ ∞ (symbolWindow w) := by
  unfold symbolWindow
  simp only [Real.fourierChar_apply]
  have hs : ContDiff ℝ ∞ (w : E → ℂ) := w.smooth _
  have h1 : ContDiff ℝ ∞ (fun z : P ↦ conj (w (fstL z))) :=
    (RCLike.conjCLE (K := ℂ)).contDiff.comp (hs.comp (fstL (E := E)).contDiff)
  have h2 : ContDiff ℝ ∞ (fun z : P ↦ conj (w (sndL z))) :=
    (RCLike.conjCLE (K := ℂ)).contDiff.comp (hs.comp (sndL (E := E)).contDiff)
  have hm : ContDiff ℝ ∞ (fun z : P ↦ ⟪fstL z, sndL z⟫) :=
    ContDiff.inner ℝ (fstL (E := E)).contDiff (sndL (E := E)).contDiff
  have hp : ContDiff ℝ ∞ (fun z : P ↦ (↑(2 * π * ⟪fstL z, sndL z⟫) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hm)
  exact (h1.mul h2).mul (by fun_prop)

/-- Windowed symbol at a position and frequency center. -/
def localizedSymbol (w : 𝓢(E, ℂ)) (hw : HasCompactSupport (w : E → ℂ))
    (a : P → ℂ) (ha : ContDiff ℝ ∞ a) (p : P) : 𝓢(P, ℂ) :=
  ((hasCompactSupport_symbolWindow w hw).mul_left (f := fun z ↦ a (p + z))).toSchwartzMap
    ((ha.comp (contDiff_const.add contDiff_id)).mul (contDiff_symbolWindow w))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The localized symbol is the translated symbol times the window. -/
@[simp]
theorem localizedSymbol_apply (w : 𝓢(E, ℂ)) (hw : HasCompactSupport (w : E → ℂ))
    (a : P → ℂ) (ha : ContDiff ℝ ∞ a) (p z : P) :
    localizedSymbol w hw a ha p z = a (p + z) * symbolWindow w z := rfl

/-- The inverse transform of a windowed input, treated as a function on phase space. -/
def inverseWindowTransform (w f : 𝓢(E, ℂ)) (z : E × E) : ℂ :=
  𝓕⁻ (windowMul w z.1 f) z.2

/-- The inverse window transform is the short-time Fourier transform with the frequency reflected.
-/
theorem inverseWindowTransform_eq (w f : 𝓢(E, ℂ)) (z : E × E) :
    inverseWindowTransform w f z = shortTimeFourier w f (z.1, -z.2) := by
  simp only [inverseWindowTransform, shortTimeFourier, SchwartzMap.fourierInv_coe,
    SchwartzMap.fourier_coe, Real.fourierInv_eq_fourier_neg]

/-- The inverse window transform is continuous. -/
theorem continuous_inverseWindowTransform (w f : 𝓢(E, ℂ)) :
    Continuous (inverseWindowTransform w f) := by
  rw [show inverseWindowTransform w f = fun z ↦ shortTimeFourier w f (z.1, -z.2)
    from funext (inverseWindowTransform_eq w f)]
  exact (continuous_shortTimeFourier w f).comp (continuous_fst.prodMk continuous_snd.neg)

/-- The inverse window transform preserves `L²` norms up to the norm of the window. -/
theorem lintegral_enorm_sq_inverseWindowTransform (w f : 𝓢(E, ℂ)) :
    (∫⁻ z : E × E, ‖inverseWindowTransform w f z‖ₑ ^ 2 ∂volume.prod volume) =
      (∫⁻ x, ‖w x‖ₑ ^ 2) * ∫⁻ y, ‖f y‖ₑ ^ 2 := by
  have hC := (continuous_inverseWindowTransform w f).eNorm.measurable.pow_const 2
  have hS := (continuous_shortTimeFourier w f).eNorm.measurable.pow_const 2
  rw [← lintegral_enorm_sq_shortTimeFourier_prod, lintegral_prod _ hC.aemeasurable,
    lintegral_prod _ hS.aemeasurable]
  apply lintegral_congr
  intro x
  simp_rw [inverseWindowTransform_eq]
  exact lintegral_neg_eq_self (μ := volume) (fun ξ ↦ ‖shortTimeFourier w f (x, ξ)‖ₑ ^ 2)

/-- The input function localized near the phase-space point `(p, q)`. -/
private def localizedInput (w f : 𝓢(E, ℂ)) (p q : E) : 𝓢(E, ℂ) :=
  FourierSchwartz.modulate q (FourierSchwartz.translate (-p) (windowMul w p f))

/-- Formula for the localized input. -/
private theorem localizedInput_apply (w f : 𝓢(E, ℂ)) (p q x : E) :
    localizedInput w f p q x = (𝐞 (⟪x, q⟫) : ℂ) * (w x * f (p + x)) := by
  rw [localizedInput, FourierSchwartz.modulate_apply, FourierSchwartz.translate_apply,
    windowMul_apply, Circle.smul_def, smul_eq_mul, smul_eq_mul, sub_neg_eq_add,
    add_sub_cancel_right, add_comm x p]

/-- Modulation becomes translation under the inverse Fourier transform. -/
private theorem fourierInv_modulate_apply (w : 𝓢(E, ℂ)) (q x : E) :
    𝓕⁻ (FourierSchwartz.modulate q w) x = 𝓕⁻ w (x + q) := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe]
  simp only [Real.fourierInv_eq]
  apply integral_congr_ae
  filter_upwards with v
  rw [FourierSchwartz.modulate_apply, inner_add_right, AddChar.map_add_eq_mul, mul_smul]

/-- The inverse Fourier transform of the localized input has the modulus of the inverse window
transform. -/
private theorem enorm_fourierInv_localizedInput (w f : 𝓢(E, ℂ)) (p q x : E) :
    ‖𝓕⁻ (localizedInput w f p q) x‖ₑ =
      ‖inverseWindowTransform w f (p, x + q)‖ₑ := by
  rw [localizedInput, fourierInv_modulate_apply, FourierSchwartz.fourierInv_translate_apply,
    Circle.smul_def, eNorm_smul, ← ofReal_norm (↑(𝐞 (⟪x + q, -p⟫)) : ℂ),
    Circle.norm_coe, ENNReal.ofReal_one, one_mul]
  rfl

/-- The reciprocal squared weight for a single block. -/
def inverseHelmholtzWeightSq (x : E) : ℝ≥0∞ :=
  (ENNReal.ofReal (helmholtzWeight x))⁻¹ ^ 2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The square of the inverse Helmholtz weight is measurable. -/
theorem measurable_inverseHelmholtzWeightSq : Measurable (inverseHelmholtzWeightSq (E := E)) := by
  unfold inverseHelmholtzWeightSq helmholtzWeight
  fun_prop

/-- The weighted Fourier transform of the localized symbol. The argument
of the transform is measured relative to the opposite centers. -/
def weightedSymbolKernel (w : 𝓢(E, ℂ)) (hw : HasCompactSupport (w : E → ℂ))
    (a : P → ℂ) (ha : ContDiff ℝ ∞ a) (z : (E × E) × (E × E)) : ℝ≥0∞ :=
  let u := z.2.1 - z.1.2
  let v := z.2.2 - z.1.1
  ENNReal.ofReal (helmholtzWeight u) * ENNReal.ofReal (helmholtzWeight v) *
    ‖𝓕 (localizedSymbol w hw a ha (WithLp.toLp 2 z.1)) (WithLp.toLp 2 (u, v))‖ₑ

/-- The `L²` norm of the weighted symbol kernel in the frequency variables, by Plancherel's theorem.
-/
theorem lintegral_sq_weightedSymbolKernel (w : 𝓢(E, ℂ)) (hw : HasCompactSupport (w : E → ℂ))
    (a : P → ℂ) (ha : ContDiff ℝ ∞ a) (z : E × E) :
    (∫⁻ k, weightedSymbolKernel w hw a ha (z, k) ^ 2 ∂volume.prod volume) =
      ∫⁻ y : P, ‖helmholtzFst (helmholtzSnd
        (localizedSymbol w hw a ha (WithLp.toLp 2 z))) y‖ₑ ^ 2 := by
  let A := localizedSymbol w hw a ha (WithLp.toLp 2 z)
  let F (y : P) := (ENNReal.ofReal (helmholtzWeight (fstL y)) *
    ENNReal.ofReal (helmholtzWeight (sndL y)) * ‖𝓕 A y‖ₑ) ^ 2
  have h : (∫⁻ y : E × E, F (WithLp.toLp 2 y) ∂volume.prod volume) = ∫⁻ y : P, F y :=
    (WithLp.volume_preserving_toLp E E).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (E × E)).measurableEmbedding F
  rw [← lintegral_enorm_sq_fourier_helmholtz A]
  change (∫⁻ k, weightedSymbolKernel w hw a ha (z, k) ^ 2 ∂volume.prod volume) = ∫⁻ y : P, F y
  rw [← h]
  change (∫⁻ k : E × E, F (WithLp.toLp 2 (k - (z.2, z.1))) ∂volume.prod volume) = _
  exact lintegral_sub_right_eq_self (μ := volume.prod volume)
    (fun k : E × E ↦ F (WithLp.toLp 2 k)) (z.2, z.1)

/-- A localized bilinear pairing, estimated by the weighted mixed kernel. -/
private theorem enorm_integral_localizedSymbol_mul_le
    (w f g : 𝓢(E, ℂ)) (hw : HasCompactSupport (w : E → ℂ))
    (a : P → ℂ) (ha : ContDiff ℝ ∞ a) (p q : E) :
    ‖∫ y : P, localizedSymbol w hw a ha (WithLp.toLp 2 (p, q)) y *
      (localizedInput w f p q (fstL y) * localizedInput w g q p (sndL y))‖ₑ ≤
      ∫⁻ k : E × E, weightedSymbolKernel w hw a ha ((p, q), k) *
        ((inverseHelmholtzWeightSq (k.1 - q) ^ (1 / 2 : ℝ) *
            ‖inverseWindowTransform w f (p, k.1)‖ₑ) *
          (inverseHelmholtzWeightSq (k.2 - p) ^ (1 / 2 : ℝ) *
            ‖inverseWindowTransform w g (q, k.2)‖ₑ))
          ∂volume.prod volume := by
  let A := localizedSymbol w hw a ha (WithLp.toLp 2 (p, q))
  let f₁ := localizedInput w f p q
  let g₁ := localizedInput w g q p
  let B (y : P) := f₁ (WithLp.ofLp y).1 * g₁ (WithLp.ofLp y).2
  have hB : Integrable B := by
    rw [← (WithLp.volume_preserving_toLp E E).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (E × E)).measurableEmbedding]
    exact (f₁.integrable).mul_prod g₁.integrable
  change ‖∫ y, A y * B y‖ₑ ≤ _
  have he := FourierL2.integral_fourierInv_mul_eq (𝓕 A).integrable hB
  rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq,
    SchwartzMap.fourier_coe] at he
  rw [he]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have h (F : P → ℝ≥0∞) : (∫⁻ y : E × E, F (WithLp.toLp 2 y) ∂volume.prod volume) =
      ∫⁻ y : P, F y := (WithLp.volume_preserving_toLp E E).lintegral_comp_emb
    (MeasurableEquiv.toLp 2 (E × E)).measurableEmbedding F
  rw [← h]
  rw [← lintegral_sub_right_eq_self (μ := volume.prod volume) _ (q, p)]
  apply le_of_eq
  apply lintegral_congr
  intro k
  change ‖𝓕 A (WithLp.toLp 2 (k.1 - q, k.2 - p)) *
    𝓕⁻ B (WithLp.toLp 2 (k.1 - q, k.2 - p))‖ₑ = _
  have hfac (u : E) :
      (inverseHelmholtzWeightSq u) ^ (1 / 2 : ℝ) = (ENNReal.ofReal (helmholtzWeight u))⁻¹ := by
    unfold inverseHelmholtzWeightSq
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hc (u : E) :
      ENNReal.ofReal (helmholtzWeight u) * (ENNReal.ofReal (helmholtzWeight u))⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr (helmholtzWeight_pos u))
      ENNReal.ofReal_ne_top
  have hsep : 𝓕⁻ B (WithLp.toLp 2 (k.1 - q, k.2 - p)) =
      𝓕⁻ f₁ (k.1 - q) * 𝓕⁻ g₁ (k.2 - p) := by
    simpa only [SchwartzMap.fourierInv_coe, B] using
      fourierInv_separated_mul f₁ g₁ (k.1 - q) (k.2 - p)
  simp only [hsep, f₁, g₁, eNorm_mul, enorm_fourierInv_localizedInput,
    sub_add_cancel, weightedSymbolKernel, hfac]
  symm
  calc
    _ = (ENNReal.ofReal (helmholtzWeight (k.1 - q)) *
        (ENNReal.ofReal (helmholtzWeight (k.1 - q)))⁻¹) *
        (ENNReal.ofReal (helmholtzWeight (k.2 - p)) *
        (ENNReal.ofReal (helmholtzWeight (k.2 - p)))⁻¹) *
        (‖𝓕 A (WithLp.toLp 2 (k.1 - q, k.2 - p))‖ₑ *
          (‖inverseWindowTransform w f (p, k.1)‖ₑ *
            ‖inverseWindowTransform w g (q, k.2)‖ₑ)) := by
      dsimp only [A]
      ac_rfl
    _ = _ := by rw [hc, hc, one_mul, one_mul]

/-- The left-quantization pairing with an input already in Fourier variables. -/
def leftSymbolPairing (a : P → ℂ) (f g : 𝓢(E, ℂ)) : ℂ :=
  ∫ y : P, a y * (𝐞 (⟪fstL y, sndL y⟫) : ℂ) * (f (fstL y) * g (sndL y))

/-- The integrand of the pairing `⟨a(x, D) g, f⟩` on phase space. -/
private def pairIntegrand (a : P → ℂ) (f g : 𝓢(E, ℂ)) (y : P) : ℂ :=
  a y * (𝐞 (⟪fstL y, sndL y⟫) : ℂ) * (f (fstL y) * g (sndL y))

/-- The integrand of the pairing, localized by the window near `z`. -/
private def localizedPairIntegrand (w : 𝓢(E, ℂ)) (a : P → ℂ) (f g : 𝓢(E, ℂ))
    (y : P) (z : E × E) : ℂ :=
  pairIntegrand a f g y * ((‖w (fstL y - z.1)‖ ^ 2 : ℝ) : ℂ) *
    ((‖w (sndL y - z.2)‖ ^ 2 : ℝ) : ℂ)

/-- The localized pairing written with the localized symbol and the localized inputs. -/
private theorem enorm_integral_localizedPairIntegrand (w f g : 𝓢(E, ℂ))
    (hw : HasCompactSupport (w : E → ℂ)) (a : P → ℂ) (ha : ContDiff ℝ ∞ a) (p q : E) :
    ‖∫ y, localizedPairIntegrand w a f g y (p, q)‖ₑ =
      ‖∫ y : P, localizedSymbol w hw a ha (WithLp.toLp 2 (p, q)) y *
        (localizedInput w f p q (fstL y) * localizedInput w g q p (sndL y))‖ₑ := by
  let t : P := WithLp.toLp 2 (p, q)
  rw [← integral_add_left_eq_self (fun y ↦ localizedPairIntegrand w a f g y (p, q)) t]
  have he (y : P) : localizedPairIntegrand w a f g (t + y) (p, q) =
      (𝐞 (⟪p, q⟫) : ℂ) * (localizedSymbol w hw a ha t y *
        (localizedInput w f p q (fstL y) * localizedInput w g q p (sndL y))) := by
    have hp : fstL t = p := rfl
    have hq : sndL t = q := rfl
    simp only [localizedPairIntegrand, pairIntegrand, map_add, hp, hq, add_sub_cancel_left,
      localizedSymbol_apply, symbolWindow, localizedInput_apply]
    rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [AddChar.map_add_eq_mul, Circle.coe_mul]
    have hsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
      rw [← Complex.normSq_eq_norm_sq, mul_comm, Complex.mul_conj]
    rw [hsq, hsq, real_inner_comm p (sndL y)]
    ring
  simp_rw [he, integral_const_mul, eNorm_mul]
  rw [← ofReal_norm (↑(𝐞 (⟪p, q⟫)) : ℂ), Circle.norm_coe, ENNReal.ofReal_one, one_mul]

/-- The square of a Schwartz function is integrable. -/
private theorem integrable_sq_schwartz (w : 𝓢(E, ℂ)) :
    Integrable (fun x ↦ ‖w x‖ ^ 2) :=
  (w.memLp 2 two_ne_zero volume).integrable_norm_pow (by norm_num)

/-- The integrand of the pairing is integrable for a bounded continuous symbol. -/
private theorem integrable_pairIntegrand {a : P → ℂ} (ha : Continuous a)
    {M : ℝ} (hM : ∀ y, ‖a y‖ ≤ M) (f g : 𝓢(E, ℂ)) : Integrable (pairIntegrand a f g) := by
  have hi : Integrable (fun y : P ↦ ‖f (fstL y)‖ * ‖g (sndL y)‖) := by
    rw [← (WithLp.volume_preserving_toLp E E).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (E × E)).measurableEmbedding]
    exact f.integrable.norm.mul_prod g.integrable.norm
  apply (hi.const_mul M).mono'
  · apply Continuous.aestronglyMeasurable
    unfold pairIntegrand
    fun_prop
  · filter_upwards with y
    simp only [pairIntegrand, norm_mul, Circle.norm_coe, mul_one]
    gcongr
    exact hM _

/-- Express the phase-space pairing as an iterated position and
frequency integral. -/
theorem leftSymbolPairing_eq_integral_iterated {a : P → ℂ} (ha : Continuous a)
    {M : ℝ} (hM : ∀ y, ‖a y‖ ≤ M) (f g : 𝓢(E, ℂ)) :
    leftSymbolPairing a f g =
      ∫ x, f x * ∫ ξ, a (WithLp.toLp 2 (x, ξ)) * (𝐞 (⟪x, ξ⟫) : ℂ) * g ξ := by
  have hp := WithLp.volume_preserving_toLp E E
  let T (z : E × E) := pairIntegrand a f g (WithLp.toLp 2 z)
  have hi : Integrable T (volume.prod volume) :=
    (hp.integrable_comp_emb (MeasurableEquiv.toLp 2 (E × E)).measurableEmbedding).2
      (integrable_pairIntegrand ha hM f g)
  change (∫ y, pairIntegrand a f g y) = _
  rw [← hp.integral_comp (MeasurableEquiv.toLp 2 (E × E)).measurableEmbedding]
  change (∫ z, T z ∂volume.prod volume) = _
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  change a (WithLp.toLp 2 (x, ξ)) * (𝐞 (⟪x, ξ⟫) : ℂ) * (f x * g ξ) = _
  ring

/-- Integrating the localized integrand over all window positions gives back the integrand, times a
constant. -/
private theorem integral_localizedPairIntegrand
    (w : 𝓢(E, ℂ)) (a : P → ℂ) (f g : 𝓢(E, ℂ)) (y : P) :
    (∫ z : E × E, localizedPairIntegrand w a f g y z ∂volume.prod volume) =
      (((∫ v, ‖w v‖ ^ 2 : ℝ) : ℂ) ^ 2) * pairIntegrand a f g y := by
  have h₀ (x : E) :
      (∫ v, ((‖w (x - v)‖ ^ 2 : ℝ) : ℂ)) = ((∫ v, ‖w v‖ ^ 2 : ℝ) : ℂ) := by
    rw [integral_sub_left_eq_self (fun v ↦ ((‖w v‖ ^ 2 : ℝ) : ℂ)) volume x,
      integral_complex_ofReal]
  have hprod : (∫ z : E × E, ((‖w (fstL y - z.1)‖ ^ 2 : ℝ) : ℂ) *
      ((‖w (sndL y - z.2)‖ ^ 2 : ℝ) : ℂ) ∂volume.prod volume) =
      (((∫ v, ‖w v‖ ^ 2 : ℝ) : ℂ) ^ 2) := by
    rw [integral_prod_mul (fun v ↦ ((‖w (fstL y - v)‖ ^ 2 : ℝ) : ℂ))
      (fun v ↦ ((‖w (sndL y - v)‖ ^ 2 : ℝ) : ℂ)), h₀, h₀, pow_two]
  change (∫ z : E × E, pairIntegrand a f g y * _ * _ ∂volume.prod volume) = _
  simp_rw [mul_assoc, integral_const_mul, hprod]
  ring

/-- The localized integrand is integrable in all variables together. -/
private theorem integrable_localizedPairIntegrand
    (w f g : 𝓢(E, ℂ)) {a : P → ℂ} (ha : Continuous a) {M : ℝ}
    (hM : ∀ y, ‖a y‖ ≤ M) :
    Integrable (fun yz : P × (E × E) ↦ localizedPairIntegrand w a f g yz.1 yz.2)
      (volume.prod (volume.prod volume)) := by
  have hc : Continuous (fun yz : P × (E × E) ↦ localizedPairIntegrand w a f g yz.1 yz.2) := by
    unfold localizedPairIntegrand pairIntegrand
    fun_prop
  refine (integrable_prod_iff hc.aestronglyMeasurable).2
    ⟨Filter.Eventually.of_forall fun y ↦ ?_, ?_⟩
  · have hi (x : E) : Integrable (fun v ↦ ((‖w (x - v)‖ ^ 2 : ℝ) : ℂ)) :=
      (show Integrable (fun v ↦ ((‖w v‖ ^ 2 : ℝ) : ℂ)) from
        (integrable_sq_schwartz w).ofReal).comp_sub_left x
    simpa only [localizedPairIntegrand, mul_assoc] using
      ((hi (fstL y)).mul_prod (hi (sndL y))).const_mul (pairIntegrand a f g y)
  · have he (y : P) : (∫ z : E × E, ‖localizedPairIntegrand w a f g y z‖ ∂volume.prod volume) =
        ‖pairIntegrand a f g y‖ * (∫ v, ‖w v‖ ^ 2 : ℝ) ^ 2 := by
      simp only [localizedPairIntegrand, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg (_ : ℝ))]
      simp_rw [mul_assoc]
      rw [integral_const_mul, integral_prod_mul (fun v ↦ ‖w (fstL y - v)‖ ^ 2)
        (fun v ↦ ‖w (sndL y - v)‖ ^ 2), pow_two]
      rw [integral_sub_left_eq_self (fun v ↦ ‖w v‖ ^ 2) volume (fstL y),
        integral_sub_left_eq_self (fun v ↦ ‖w v‖ ^ 2) volume (sndL y)]
    simp_rw [he]
    exact (integrable_pairIntegrand ha hM f g).norm.mul_const _

/-- A dominated Fourier integral depends continuously on its parameters. -/
private theorem continuous_integral_fourierChar_smul {X V : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {G : X → V → ℂ} (hG : Continuous fun q : X × V ↦ G q.1 q.2)
    {k : X → V} (hk : Continuous k) {b : V → ℝ} (hb : Integrable b) (h : ∀ x y, ‖G x y‖ ≤ b y) :
    Continuous fun x ↦ ∫ y, 𝐞 (-⟪y, k x⟫) • G x y := by
  have hF : Continuous (fun q : X × V ↦ 𝐞 (-⟪q.2, k q.1⟫) • G q.1 q.2) :=
    (Real.continuous_fourierChar.comp
      (continuous_snd.inner (hk.comp continuous_fst)).neg).smul hG
  have h₁ (x : X) : Continuous fun y ↦ 𝐞 (-⟪y, k x⟫) • G x y :=
    hF.comp (f := fun y ↦ (x, y)) (Continuous.prodMk_right x)
  have h₂ (y : V) : Continuous fun x ↦ 𝐞 (-⟪y, k x⟫) • G x y :=
    hF.comp (f := fun x ↦ (x, y)) (Continuous.prodMk_left y)
  refine continuous_of_dominated (bound := b) (fun x ↦ (h₁ x).aestronglyMeasurable)
    (fun x ↦ Eventually.of_forall fun y ↦ ?_) hb (Eventually.of_forall h₂)
  rw [Circle.norm_smul]
  exact h x y

/-- The weighted symbol kernel is measurable. -/
private theorem measurable_weightedSymbolKernel (w : 𝓢(E, ℂ)) (hw : HasCompactSupport (w : E → ℂ))
    {a : P → ℂ} (ha : ContDiff ℝ ∞ a) {M : ℝ} (hM : ∀ y, ‖a y‖ ≤ M) :
    Measurable (weightedSymbolKernel w hw a ha) := by
  let A (z : (E × E) × (E × E)) := localizedSymbol w hw a ha (WithLp.toLp 2 z.1)
  let k (z : (E × E) × (E × E)) : P :=
    WithLp.toLp 2 (z.2.1 - z.1.2, z.2.2 - z.1.1)
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  have hkc : Continuous k := e.symm.continuous.comp (by fun_prop :
    Continuous (fun z : (E × E) × (E × E) ↦ (z.2.1 - z.1.2, z.2.2 - z.1.1)))
  have hpc : Continuous (fun z : (E × E) × (E × E) ↦ WithLp.toLp 2 z.1) :=
    e.symm.continuous.comp continuous_fst
  have hwindow := (contDiff_symbolWindow w).continuous
  have hac := ha.continuous
  have hC : Continuous (fun z ↦ 𝓕 (A z) (k z)) := by
    simp only [SchwartzMap.fourier_coe, Real.fourier_eq, A, localizedSymbol_apply]
    let G (z : (E × E) × (E × E)) (y : P) : ℂ := a (WithLp.toLp 2 z.1 + y) * symbolWindow w y
    have hG : Continuous fun q : ((E × E) × (E × E)) × P ↦ G q.1 q.2 :=
      (hac.comp ((hpc.comp continuous_fst).add continuous_snd)).mul (hwindow.comp continuous_snd)
    have hb : Integrable fun y : P ↦ M * ‖symbolWindow w y‖ :=
      (hwindow.integrable_of_hasCompactSupport (hasCompactSupport_symbolWindow w hw)).norm.const_mul
        M
    have hGb (z : (E × E) × (E × E)) (y : P) : ‖G z y‖ ≤ M * ‖symbolWindow w y‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    exact continuous_integral_fourierChar_smul hG hkc hb hGb
  change Measurable (fun z : (E × E) × (E × E) ↦
    ENNReal.ofReal (helmholtzWeight (z.2.1 - z.1.2)) *
      ENNReal.ofReal (helmholtzWeight (z.2.2 - z.1.1)) * ‖𝓕 (A z) (k z)‖ₑ)
  have h1 : Measurable (fun z : (E × E) × (E × E) ↦
      ENNReal.ofReal (helmholtzWeight (z.2.1 - z.1.2))) := by
    unfold helmholtzWeight
    fun_prop
  have h2 : Measurable (fun z : (E × E) × (E × E) ↦
      ENNReal.ofReal (helmholtzWeight (z.2.2 - z.1.1))) := by
    unfold helmholtzWeight
    fun_prop
  exact (h1.mul h2).mul hC.eNorm.measurable

/-- The localized Sobolev estimate implies the full bilinear pairing bound.
The overlap of the windows is accounted for explicitly by their squared mass. -/
theorem enorm_leftSymbolPairing_mul_window_le (w f g : 𝓢(E, ℂ))
    (hw : HasCompactSupport (w : E → ℂ))
    {a : P → ℂ} (ha : ContDiff ℝ ∞ a) {M : ℝ} (hM : ∀ y, ‖a y‖ ≤ M)
    {C : ℝ≥0∞}
    (hSob : ∀ z : P, (∫⁻ y : P,
      ‖helmholtzFst (helmholtzSnd (localizedSymbol w hw a ha z)) y‖ₑ ^ 2) ≤ C ^ 2) :
    let W := ∫⁻ x, ‖w x‖ₑ ^ 2
    W ^ 2 * ‖leftSymbolPairing a f g‖ₑ ≤
      C * (∫⁻ x : E, inverseHelmholtzWeightSq x) * W *
        ((∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ x, ‖g x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) := by
  let W := ∫⁻ x, ‖w x‖ₑ ^ 2
  let c : ℝ := ∫ x, ‖w x‖ ^ 2
  have hc : 0 ≤ c := integral_nonneg fun _ ↦ sq_nonneg _
  have hW : ENNReal.ofReal c = W := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_sq_schwartz w)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    apply lintegral_congr
    intro x
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have hr :
      (∫ y : P, ∫ z : E × E, localizedPairIntegrand w a f g y z ∂volume.prod volume) =
      (c : ℂ) ^ 2 * leftSymbolPairing a f g := by
    simp_rw [integral_localizedPairIntegrand, integral_const_mul]
    rfl
  rw [integral_integral_swap (integrable_localizedPairIntegrand w f g ha.continuous hM)] at hr
  have hnorm := congrArg (fun z : ℂ ↦ ‖z‖ₑ) hr
  beta_reduce at hnorm
  have hco : ‖(c : ℂ)‖ₑ = W := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc, hW]
  rw [eNorm_mul, eNorm_pow, hco] at hnorm
  change W ^ 2 * ‖leftSymbolPairing a f g‖ₑ ≤ _
  rw [← hnorm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hloc (z : E × E) := (le_of_eq
    (enorm_integral_localizedPairIntegrand w f g hw a ha z.1 z.2)).trans
    (enorm_integral_localizedSymbol_mul_le w f g hw a ha z.1 z.2)
  refine (lintegral_mono hloc).trans ?_
  have hK (z : E × E) : (∫⁻ k, weightedSymbolKernel w hw a ha (z, k) ^ 2 ∂volume.prod volume) ≤
      C ^ 2 :=
    (lintegral_sq_weightedSymbolKernel w hw a ha z).trans_le (hSob _)
  have h := lintegral_mixed_kernel_le (μ := volume) measurable_inverseHelmholtzWeightSq
    (continuous_inverseWindowTransform w f).eNorm.measurable
    (continuous_inverseWindowTransform w g).eNorm.measurable
    (measurable_weightedSymbolKernel w hw ha hM) hK
  refine h.trans_eq ?_
  rw [lintegral_enorm_sq_inverseWindowTransform, lintegral_enorm_sq_inverseWindowTransform,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  change _ = C * (∫⁻ x, inverseHelmholtzWeightSq x) * W * _
  rw [show W = W ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) by
    rw [← pow_two, VolterraKernel.rpow_half_pow_two]]
  ac_rfl

end PDEResLib
