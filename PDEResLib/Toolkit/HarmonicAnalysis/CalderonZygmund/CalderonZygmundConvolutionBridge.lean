import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.ConvolutionL2Fourier
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.FourierL2Integrable
import PDEResLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.LittlewoodPaleySquareL2
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Convolution with a bounded kernel and the convolution theorem (Calderón–Zygmund bridge)

Elementary facts about the pointwise convolution `ConvolutionL2.conv K h x = ∫ K(x − y) h(y) dy`
on a finite-dimensional real inner product space `V`, used to connect the Calderón–Zygmund kernel
estimates with the Fourier-side (`L²`) bounds of a multiplier.

* For a bounded measurable kernel `K` and integrable `h`, the convolution integrand is
  integrable (`integrable_conv_integrand`), `|K ⋆ h (x)| ≤ M ‖h‖₁` (`norm_conv_le`), and
  `K ⋆ ·` is additive on integrable functions (`conv_add`, `conv_sub`); convolving with an
  indicator restricts the integral (`conv_indicator_eq_setIntegral`).
* **The convolution theorem** for an integrable multiplier `m` and integrable `h`
  (`conv_fourierInv_eq`): `(𝓕⁻m) ⋆ h = 𝓕⁻(m · 𝓕h)` pointwise, so `(𝓕⁻m) ⋆ h` is continuous
  (`continuous_conv_fourierInv`). The proof writes `𝓕⁻m (x − y)` as the Fourier transform at `y` of
  the modulated function `w ↦ 𝐞⟪w, x⟫ m(w)` and uses the self-adjointness identity
  `∫ 𝓕φ · F = ∫ φ · 𝓕F` of `FourierL2.integral_fourier_mul_eq`.
* **Plancherel bound** (`lintegral_enorm_conv_fourierInv_sq_le`): if `|m| ≤ C₀` then
  `∫ |(𝓕⁻m) ⋆ h|² ≤ C₀² ∫ |h|²` in `ℝ≥0∞` (both sides may be infinite), from the convolution
  theorem and Plancherel for integrable functions
  (`LittlewoodPaleySquare.lintegral_enorm_sq_eq_lintegral_enorm_fourier_sq`).
-/

open MeasureTheory ConvolutionL2
open scoped FourierTransform ENNReal RealInnerProductSpace

noncomputable section
namespace CZKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Convolution with a bounded kernel -/

/-- The convolution integrand `y ↦ K(x − y) h(y)` is integrable for bounded measurable `K`, integrable `h`. -/
theorem integrable_conv_integrand {K h : V → ℂ} {M : ℝ} (hKm : AEStronglyMeasurable K volume)
    (hK : ∀ x, ‖K x‖ ≤ M) (hh : Integrable h) (x : V) :
    Integrable (fun y ↦ K (x - y) * h y) :=
  hh.bdd_mul (hKm.comp_measurePreserving (Measure.measurePreserving_sub_left volume x))
    (Filter.Eventually.of_forall fun y ↦ hK (x - y))

/-- If `∀ x, ‖K x‖ ≤ M` and `h` is integrable, then the norm of `conv K h x` is bounded above by
`M * ∫ y, ‖h y‖`. -/
theorem norm_conv_le {K h : V → ℂ} {M : ℝ} (hK : ∀ x, ‖K x‖ ≤ M) (hh : Integrable h) (x : V) :
    ‖conv K h x‖ ≤ M * ∫ y, ‖h y‖ := by
  unfold conv
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hh.norm.const_mul M) (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)

/-- Assume `K` is almost everywhere strongly measurable with respect to `volume`, `∀ x, ‖K x‖ ≤
M`, `h₁` is integrable, and `h₂` is integrable. Then `conv K` preserves addition. -/
theorem conv_add {K h₁ h₂ : V → ℂ} {M : ℝ} (hKm : AEStronglyMeasurable K volume)
    (hK : ∀ x, ‖K x‖ ≤ M) (hh₁ : Integrable h₁) (hh₂ : Integrable h₂) :
    conv K (h₁ + h₂) = conv K h₁ + conv K h₂ := by
  funext x
  simp only [conv, Pi.add_apply, mul_add]
  exact integral_add (integrable_conv_integrand hKm hK hh₁ x) (integrable_conv_integrand hKm hK hh₂ x)

theorem conv_sub {K h₁ h₂ : V → ℂ} {M : ℝ} (hKm : AEStronglyMeasurable K volume)
    (hK : ∀ x, ‖K x‖ ≤ M) (hh₁ : Integrable h₁) (hh₂ : Integrable h₂) :
    conv K (h₁ - h₂) = conv K h₁ - conv K h₂ := by
  funext x
  simp only [conv, Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_conv_integrand hKm hK hh₁ x) (integrable_conv_integrand hKm hK hh₂ x)

theorem conv_indicator_eq_setIntegral (K h : V → ℂ) {s : Set V} (hs : MeasurableSet s) (x : V) :
    conv K (s.indicator h) x = ∫ y in s, K (x - y) * h y := by
  unfold conv
  rw [← integral_indicator hs]
  congr 1
  funext y
  exact (Set.indicator_mul_right s (fun y ↦ K (x - y)) h).symm

/-! ### The convolution theorem for an integrable multiplier -/

/-- `m · 𝓕h` is integrable for `m` integrable and `h` integrable (`𝓕 h` is bounded). -/
theorem integrable_mul_fourier {m h : V → ℂ} (hm : Integrable m) (hh : Integrable h) :
    Integrable (fun w ↦ m w * 𝓕 h w) := by
  have := hm.bdd_mul (c := ∫ ξ, ‖h ξ‖)
    (FourierL2.continuous_fourier_of_integrable hh).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w ↦ FourierL2.norm_fourier_le h w)
  simpa only [mul_comm] using this

/-- The modulated multiplier `w ↦ 𝐞⟪w, x⟫ m(w)` is integrable. -/
theorem integrable_modulate {m : V → ℂ} (hm : Integrable m) (x : V) :
    Integrable (fun w ↦ (𝐞 ⟪w, x⟫ : ℂ) * m w) := by
  refine hm.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun w ↦ ?_)
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · exact (Circle.norm_coe _).le

/-- The Fourier transform of the modulated multiplier is the translated inverse transform:
`𝓕 (𝐞⟪·, x⟫ m) (y) = 𝓕⁻ m (x − y)`. -/
theorem fourier_modulate (m : V → ℂ) (x y : V) :
    𝓕 (fun w ↦ (𝐞 ⟪w, x⟫ : ℂ) * m w) y = 𝓕⁻ m (x - y) := by
  rw [Real.fourier_eq, Real.fourierInv_eq]
  congr 1
  funext w
  rw [Circle.smul_def, Circle.smul_def, inner_sub_right, sub_eq_add_neg, AddChar.map_add_eq_mul,
    Circle.coe_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- **The convolution theorem**: `(𝓕⁻m) ∗ h = 𝓕⁻(m · 𝓕h)` pointwise for integrable `m`, `h`. -/
theorem conv_fourierInv_eq {m h : V → ℂ} (hm : Integrable m) (hh : Integrable h) (x : V) :
    conv (𝓕⁻ m) h x = 𝓕⁻ (fun w ↦ m w * 𝓕 h w) x := by
  unfold conv
  simp_rw [← fourier_modulate m x]
  rw [FourierL2.integral_fourier_mul_eq (integrable_modulate hm x) hh, Real.fourierInv_eq]
  congr 1
  funext w
  rw [Circle.smul_def, smul_eq_mul]
  ring

/-- If `m` is integrable and `h` is integrable, then `conv (𝓕⁻ m) h` is continuous. -/
theorem continuous_conv_fourierInv {m h : V → ℂ} (hm : Integrable m) (hh : Integrable h) :
    Continuous (conv (𝓕⁻ m) h) := by
  have : conv (𝓕⁻ m) h = 𝓕⁻ (fun w ↦ m w * 𝓕 h w) := funext (conv_fourierInv_eq hm hh)
  rw [this]
  exact FourierL2.continuous_fourierInv_of_integrable (integrable_mul_fourier hm hh)

/-! ### Plancherel bound -/

/-- Plancherel for the inverse transform of an integrable function (extended sense). -/
theorem lintegral_enorm_fourierInv_sq {G : V → ℂ} (hG : Integrable G) :
    ∫⁻ x, ‖𝓕⁻ G x‖ₑ ^ 2 = ∫⁻ w, ‖G w‖ₑ ^ 2 := by
  rw [Real.fourierInv_eq_fourier_comp_neg,
    ← LittlewoodPaleySquare.lintegral_enorm_sq_eq_lintegral_enorm_fourier_sq
      (hG.comp_neg)]
  exact lintegral_neg_eq_self (fun w ↦ ‖G w‖ₑ ^ 2)

/-- Plancherel bound: `∫ |𝓕⁻m ∗ h|² ≤ C₀² ∫ |h|²` when `|m| ≤ C₀` (both sides may be `∞`). -/
theorem lintegral_enorm_conv_fourierInv_sq_le {m : V → ℂ} (hm : Integrable m) {C₀ : ℝ}
    (hC₀ : ∀ w, ‖m w‖ ≤ C₀) {h : V → ℂ} (hh : Integrable h) :
    ∫⁻ x, ‖conv (𝓕⁻ m) h x‖ₑ ^ 2 ≤ ENNReal.ofReal (C₀ ^ 2) * ∫⁻ x, ‖h x‖ₑ ^ 2 := by
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  have hconv : (fun x ↦ conv (𝓕⁻ m) h x) = 𝓕⁻ (fun w ↦ m w * 𝓕 h w) :=
    funext (conv_fourierInv_eq hm hh)
  simp_rw [hconv]
  rw [lintegral_enorm_fourierInv_sq (integrable_mul_fourier hm hh),
    LittlewoodPaleySquare.lintegral_enorm_sq_eq_lintegral_enorm_fourier_sq hh,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w ↦ ?_
  rw [eNorm_mul, mul_pow, ENNReal.ofReal_pow hC₀0]
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC₀ w)

end CZKernel
end
