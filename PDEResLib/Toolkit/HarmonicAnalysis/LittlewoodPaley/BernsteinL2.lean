import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.ConvolutionL2Fourier
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.L2.FourierMultiplierL2
import PDEResLib.Toolkit.MeasureTheory.Lp.LpInterpolation
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp

/-!
# Bernstein's inequality on `L²`: frequency-localised functions are bounded

For `h ∈ L²(V)` vanishing a.e. outside a measurable set `A` of finite measure:

* `integrable_of_ae_zero_off`: `h ∈ L¹`;
* `integral_norm_le_sqrt_measure_mul_norm`: `‖h‖_{L¹} ≤ |A|^{1/2} ‖h‖_{L²}` (Cauchy–Schwarz);
* `ae_norm_fourierInv_le`: `|𝓕⁻h(x)| ≤ |A|^{1/2} ‖h‖_{L²}` for a.e. `x`.

Consequently (`ae_norm_le_sqrt_measure_mul_norm`): if `f ∈ L²(V)` has `𝓕 f = 0` a.e. outside
`A`, then `|f(x)| ≤ |A|^{1/2} ‖f‖_{L²}` for a.e. `x` — the `L²`–`L^∞` Bernstein inequality with
the sharp constant `|A|^{1/2}` (for `A` an interval of length `a` in `ℝ`: `‖f‖_∞ ≤ a^{1/2} ‖f‖_2`).
-/

open MeasureTheory Metric
open scoped FourierTransform ENNReal SchwartzMap

noncomputable section

namespace FourierL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- An `L²` function vanishing a.e. outside a set of finite measure is integrable. -/
theorem integrable_of_ae_zero_off (h : Lp ℂ 2 (volume : Measure V)) {A : Set V}
    (hA : MeasurableSet A) (hAfin : volume A < ∞) (hsupp : ∀ᵐ x, x ∉ A → h x = 0) :
    Integrable (h : V → ℂ) := by
  have _ := hA
  have : IsFiniteMeasure (volume.restrict A) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  exact IntegrableOn.integrable_of_ae_notMem_eq_zero
    (((Lp.memLp h).restrict A).integrable one_le_two) hsupp

/-- **Cauchy–Schwarz**: `∫ ‖h‖ ≤ |A|^{1/2} ‖h‖_{L²}` for `h ∈ L²` vanishing a.e. outside `A`. -/
theorem integral_norm_le_sqrt_measure_mul_norm (h : Lp ℂ 2 (volume : Measure V)) {A : Set V}
    (hA : MeasurableSet A) (hAfin : volume A ≠ ∞) (hsupp : ∀ᵐ x, x ∉ A → h x = 0) :
    ∫ x, ‖h x‖ ≤ Real.sqrt (volume A).toReal * ‖h‖ := by
  have _ := hA
  have hm := (Lp.aestronglyMeasurable h).restrict (s := A)
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (hsupp.mono fun x hx hxA ↦ by
      rw [hx hxA, norm_zero]), integral_norm_eq_lintegral_eNorm hm,
    ← eLpNorm_one_eq_lintegral_eNorm hm, mul_comm, Lp.norm_def, Real.sqrt_eq_rpow,
    ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top h)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hAfin))
    ((eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hm).trans ?_)
  rw [Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    show (1 / 1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  gcongr
  exact Measure.restrict_le_self

/-- **Pointwise bound for the inverse transform of a frequency-localised `L²` function**:
`|𝓕⁻h(x)| ≤ |A|^{1/2} ‖h‖_{L²}` for a.e. `x`, if `h = 0` a.e. outside `A`. -/
theorem ae_norm_fourierInv_le (h : Lp ℂ 2 (volume : Measure V)) {A : Set V}
    (hA : MeasurableSet A) (hAfin : volume A < ∞) (hsupp : ∀ᵐ x, x ∉ A → h x = 0) :
    ∀ᵐ x, ‖(𝓕⁻ h : Lp ℂ 2 (volume : Measure V)) x‖ ≤ Real.sqrt (volume A).toReal * ‖h‖ := by
  have hInt := integrable_of_ae_zero_off h hA hAfin hsupp
  filter_upwards [coeFn_fourierInv_ae_eq h hInt] with x hx
  rw [hx]
  exact (norm_fourierInv_le _ x).trans (integral_norm_le_sqrt_measure_mul_norm h hA hAfin.ne hsupp)

/-- **Bernstein's inequality**: if `f ∈ L²(V)` and `𝓕 f = 0` a.e. outside a set `A` of finite
measure, then `|f(x)| ≤ |A|^{1/2} ‖f‖_{L²}` for a.e. `x`. -/
theorem ae_norm_le_sqrt_measure_mul_norm (f : Lp ℂ 2 (volume : Measure V)) {A : Set V}
    (hA : MeasurableSet A) (hAfin : volume A < ∞)
    (hsupp : ∀ᵐ ξ, ξ ∉ A → (𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ = 0) :
    ∀ᵐ x, ‖f x‖ ≤ Real.sqrt (volume A).toReal * ‖f‖ := by
  have h := ae_norm_fourierInv_le (𝓕 f) hA hAfin hsupp
  rw [FourierTransform.fourierInv_fourier_eq, Lp.norm_fourier_eq] at h
  exact h

/-- The pointwise Bernstein bound for a Schwartz function supported in
a frequency ball, with the scale factored from the unit ball volume. -/
theorem ae_enorm_schwartz_le_of_fourier_support_ball
    (f : 𝓢(V, ℂ)) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ ξ, 𝓕 (f : V → ℂ) ξ ≠ 0 → ‖ξ‖ < R) :
    ∀ᵐ x ∂volume, ‖f x‖ₑ ≤
      (volume (ball (0 : V) 1)) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (R ^ ((Module.finrank ℝ V : ℝ) / 2)) * eLpNorm f 2 volume := by
  let A := ball (0 : V) R
  have ha : ∀ᵐ ξ ∂volume, ξ ∉ A → (𝓕 (f.toLp 2 volume) : Lp ℂ 2 volume) ξ = 0 :=
    (ConvolutionL2.coeFn_fourier_toLp f).mono fun ξ hξ hnot ↦ hξ.trans
      (not_ne_iff.mp fun h ↦ hnot (mem_ball_zero_iff.mpr (hsupp ξ h)))
  have hb := ae_norm_le_sqrt_measure_mul_norm (f.toLp 2 volume) (A := A)
    measurableSet_ball measure_ball_lt_top ha
  have hvol : volume A ≠ ⊤ := measure_ball_lt_top.ne
  have hscale : ENNReal.ofReal (Real.sqrt (volume A).toReal) =
      volume (ball (0 : V) 1) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (R ^ ((Module.finrank ℝ V : ℝ) / 2)) := by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal hvol]
    change volume (ball (0 : V) R) ^ (1 / 2 : ℝ) = _
    rw [Measure.addHaar_ball_of_pos volume 0 hR,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← Real.rpow_natCast R, ← Real.rpow_mul hR.le]
    simp only [div_eq_mul_inv, one_mul]
    exact mul_comm _ _
  have hn : ENNReal.ofReal ‖f.toLp 2 volume‖ = eLpNorm f 2 volume := by
    rw [SchwartzMap.norm_toLp, ENNReal.ofReal_toReal (f.memLp 2 two_ne_zero volume).eLpNorm_ne_top]
  filter_upwards [hb, f.coeFn_toLp two_ne_zero (volume : Measure V)] with x hx hfx
  rw [hfx] at hx
  rw [← ofReal_norm]
  apply (ENNReal.ofReal_le_ofReal hx).trans_eq
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), hscale, hn]

/-- **Bernstein's inequality** `L² → L^∞`: if `𝓕f` vanishes outside the ball of radius `R`, then
`‖f‖_∞ ≤ |B₁|^{1/2} R^{d/2} ‖f‖₂`. -/
theorem eLpNorm_top_schwartz_le_of_fourier_support_ball (f : 𝓢(V, ℂ)) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ ξ, 𝓕 (f : V → ℂ) ξ ≠ 0 → ‖ξ‖ < R) :
    eLpNorm f ∞ volume ≤ (volume (ball (0 : V) 1)) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal (R ^ ((Module.finrank ℝ V : ℝ) / 2)) * eLpNorm f 2 volume := by
  rw [eLpNorm_exponent_top f.continuous.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_eNorm_bound (ae_enorm_schwartz_le_of_fourier_support_ball f hR hsupp)

/-- Multiplying by a Schwartz function supported in a frequency ball
costs the square root of the volume of that ball in the product estimate. -/
theorem eLpNorm_schwartz_mul_le_of_fourier_support_ball
    (f g : 𝓢(V, ℂ)) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ ξ, 𝓕 (f : V → ℂ) ξ ≠ 0 → ‖ξ‖ < R) :
    eLpNorm (fun x ↦ f x * g x) 2 volume ≤
      (volume (ball (0 : V) 1)) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (R ^ ((Module.finrank ℝ V : ℝ) / 2)) *
        (eLpNorm f 2 volume * eLpNorm g 2 volume) := by
  rw [← mul_assoc]
  exact (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 f.continuous.aestronglyMeasurable).trans
    (mul_le_mul_left (eLpNorm_top_schwartz_le_of_fourier_support_ball f hR hsupp) _)

/-- Interpolating the support bound with (L²) gives the (L⁶) Bernstein
estimate. Its radius exponent is one in dimension three. -/
theorem eLpNorm_schwartz_six_le_of_fourier_support_ball
    (f : 𝓢(V, ℂ)) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ ξ, 𝓕 (f : V → ℂ) ξ ≠ 0 → ‖ξ‖ < R) :
    eLpNorm f 6 volume ≤ (volume (ball (0 : V) 1)) ^ (1 / 3 : ℝ) *
      ENNReal.ofReal (R ^ ((Module.finrank ℝ V : ℝ) / 3)) * eLpNorm f 2 volume := by
  let v := volume (ball (0 : V) 1)
  let C := v ^ (1 / 2 : ℝ) * ENNReal.ofReal (R ^ ((Module.finrank ℝ V : ℝ) / 2))
  have htop : eLpNorm f ∞ volume ≤ C * eLpNorm f 2 volume :=
    eLpNorm_top_schwartz_le_of_fourier_support_ball f hR hsupp
  have h := Inequalities.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow
    (μ := (volume : Measure V)) f.continuous.aestronglyMeasurable
    (p := 2) (q := ∞) (r := 6) (a := 1 / 3)
    (by norm_num) (by simp) (by norm_num) (by norm_num) (by
      have he : ENNReal.ofReal (1 / 3 : ℝ) = (3 : ℝ≥0∞)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      rw [he, ENNReal.inv_top, mul_zero, add_zero,
        ← ENNReal.mul_inv (Or.inl (by norm_num : (3 : ℝ≥0∞) ≠ 0))
          (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ 0))]
      norm_num)
  refine h.trans ((mul_le_mul' (le_refl _) (ENNReal.rpow_le_rpow htop (by norm_num))).trans_eq ?_)
  rw [show (1 - (1 / 3 : ℝ)) = 2 / 3 by norm_num]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have hC : C ^ (2 / 3 : ℝ) = v ^ (1 / 3 : ℝ) *
      ENNReal.ofReal (R ^ ((Module.finrank ℝ V : ℝ) / 3)) := by
    dsimp only [C]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul hR.le]
    rw [show (1 / 2 : ℝ) * (2 / 3) = 1 / 3 by norm_num,
      show ((Module.finrank ℝ V : ℝ) / 2) * (2 / 3) = (Module.finrank ℝ V : ℝ) / 3 by ring]
  rw [hC, mul_left_comm, ← ENNReal.rpow_add_of_nonneg (1 / 3) (2 / 3) (by norm_num) (by norm_num),
    show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, ENNReal.rpow_one]

end FourierL2

end
