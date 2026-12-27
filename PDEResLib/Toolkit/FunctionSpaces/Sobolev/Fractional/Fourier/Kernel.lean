import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Homogeneous.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The translation-difference multiplier and the fractional Fourier constant

Let `E` be a finite-dimensional real inner-product space of dimension `n` with Lebesgue measure,
and `F` a complex Hilbert space. With Mathlib's Fourier transform
`𝓕f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`, the translation difference `f ↦ f(· + h) - f` is the Fourier
multiplier with symbol `e^{2πi⟪h, ξ⟫} - 1`. Plancherel then gives, for `f ∈ L²(E; F)`,

`∫ ‖f(x + h) - f(x)‖² dx = ∫ |e^{2πi⟪h, ξ⟫} - 1|² ‖𝓕f(ξ)‖² dξ`,

and integrating against `‖h‖^{-n-2σ}` (Tonelli, rotation invariance and scaling of the symbol
integral) gives the Fourier form of the Sobolev–Slobodeckij double integral:

`∫∫ ‖f(x + h) - f(x)‖² ‖h‖^{-n-2σ} dx dh = fracFourierConst n σ ‖f‖²_{Ḣ^σ}`.

This file contains only these Fourier-side facts; it does not use the fractional Sobolev
seminorms themselves, which are linked to it in `Sobolev/Fractional/Fourier/Basic.lean`.

## Main definitions

* `PDEResLib.translationDiffSymbol h ξ = e^{2πi⟪h, ξ⟫} - 1`, the translation-difference symbol.
* `PDEResLib.fracFourierConst n σ = ∫_{ℝⁿ} |e^{2πi⟪z, e⟫} - 1|² ‖z‖^{-n-2σ} dz` (`e` a unit vector;
  `0` for `n = 0`).

## Main results

* The symbol: `enorm_translationDiffSymbol_sq_le` (`|m_h(ξ)|² ≤ min(4, 4π² ‖h‖² ‖ξ‖²)`),
  `hasTemperateGrowth_translationDiffSymbol`, `hasTemperateGrowth_fourierChar_inner`.
* `fourier_comp_add_right_ae_eq`: `𝓕(f(· + h)) = e^{2πi⟪h, ·⟫} 𝓕f` a.e., for `f ∈ L²(E; F)`;
  `fourier_sub_comp_add_right_ae_eq`: `𝓕(f(· + h) - f) = m_h 𝓕f` a.e.
* `lintegral_enorm_sub_comp_add_right_sq`: Plancherel for the translation difference.
* The constant: `lintegral_translationDiffSymbol_unit` (the integral through any unit vector of
  any `n`-dimensional space is `fracFourierConst n σ`), `lintegral_translationDiffSymbol_eq`
  (scaling: `∫ |m_z(ξ)|² ‖z‖^{-n-2σ} dz = ‖ξ‖^{2σ} fracFourierConst n σ` for `ξ ≠ 0`),
  `fracFourierConst_pos` (`n ≠ 0`, every `σ`), `fracFourierConst_lt_top` (`0 < σ < 1`),
  `fracFourierConst_le_lintegral_min`.
* `lintegral_lintegral_enorm_sub_comp_add_right_sq`: the double integral formula above, for every
  real `σ` and every `f ∈ L²(E; F)` (both sides possibly `∞`), with the finiteness corollaries
  `lintegral_lintegral_enorm_sub_comp_add_right_sq_lt_top(_iff)` for `0 < σ < 1`.

## Implementation notes

* The multiplier identity is proved on the level of tempered distributions
  (`ae_eq_smul_of_smulLeftCLM_toTemperedDistribution_eq`): the character `e^{2πi⟪h, ·⟫}` has
  temperate growth, and its action on the Schwartz side is the modulation identity
  `𝓕(e^{2πi⟪h, ·⟫} φ)(x) = 𝓕φ(x - h)`. No density argument in `L²` is needed.
* `fracFourierConst` is defined on `EuclideanSpace ℝ (Fin n)` with the first basis vector, by
  recursion on `n` so that no unit vector is needed in dimension `0`. All statements on `E` are
  basis-free and go through `lintegral_translationDiffSymbol_unit` (a linear isometry
  `E ≃ₗᵢ ℝⁿ` and a reflection).
* The weight `(‖h‖ₑ ^ (n + 2σ))⁻¹` is an extended real; at `h = 0` the symbol vanishes, so the
  value of the weight there is irrelevant, and no `Nontrivial E` hypothesis is needed in the main
  formula (for `E = 0` both sides are `0`).
-/

open MeasureTheory TemperedDistribution FourierTransform Metric
open scoped ENNReal SchwartzMap Real

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The translation-difference symbol -/

section Symbol

/-- The **translation-difference symbol** `m_h(ξ) = e^{2πi⟪h, ξ⟫} - 1`. With Mathlib's Fourier
transform `𝓕f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`, it is the Fourier multiplier of
`f ↦ f(· + h) - f` (`fourier_sub_comp_add_right_ae_eq`). -/
def translationDiffSymbol (h ξ : E) : ℂ :=
  (Real.fourierChar (inner ℝ h ξ) : ℂ) - 1

/-- Unfolding `translationDiffSymbol`. -/
theorem translationDiffSymbol_apply (h ξ : E) :
    translationDiffSymbol h ξ = (Real.fourierChar (inner ℝ h ξ) : ℂ) - 1 :=
  rfl

/-- The symbol is symmetric: `m_h(ξ) = m_ξ(h)`. -/
theorem translationDiffSymbol_comm (h ξ : E) :
    translationDiffSymbol h ξ = translationDiffSymbol ξ h := by
  rw [translationDiffSymbol, translationDiffSymbol, real_inner_comm]

/-- `m_0(ξ) = 0`. -/
@[simp]
theorem translationDiffSymbol_zero_left (ξ : E) : translationDiffSymbol 0 ξ = 0 := by
  simp [translationDiffSymbol]

/-- `m_h(0) = 0`. -/
@[simp]
theorem translationDiffSymbol_zero_right (h : E) : translationDiffSymbol h 0 = 0 := by
  simp [translationDiffSymbol]

/-- The symbol is jointly continuous. -/
theorem continuous_translationDiffSymbol :
    Continuous fun p : E × E => translationDiffSymbol p.1 p.2 := by
  unfold translationDiffSymbol
  fun_prop

/-- The symbol is jointly measurable. -/
theorem measurable_translationDiffSymbol [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] :
    Measurable fun p : E × E => translationDiffSymbol p.1 p.2 :=
  continuous_translationDiffSymbol.measurable

/-- `|e^{2πi⟪h, ξ⟫} - 1| ≤ 2`. -/
theorem norm_translationDiffSymbol_le_two (h ξ : E) : ‖translationDiffSymbol h ξ‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [Circle.norm_coe, norm_one]
  norm_num

/-- `|e^{2πi⟪h, ξ⟫} - 1| ≤ 2π |⟪h, ξ⟫|`. -/
theorem norm_translationDiffSymbol_le_abs_inner (h ξ : E) :
    ‖translationDiffSymbol h ξ‖ ≤ 2 * π * |inner ℝ h ξ| := by
  rw [translationDiffSymbol, Real.fourierChar_apply]
  have H := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * inner ℝ h ξ)
  rw [mul_comm Complex.I] at H
  refine H.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]

/-- `|e^{2πi⟪h, ξ⟫} - 1| ≤ 2π ‖h‖ ‖ξ‖`. -/
theorem norm_translationDiffSymbol_le_mul (h ξ : E) :
    ‖translationDiffSymbol h ξ‖ ≤ 2 * π * (‖h‖ * ‖ξ‖) :=
  (norm_translationDiffSymbol_le_abs_inner h ξ).trans
    (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm h ξ) (by positivity))

/-- `|e^{2πi⟪h, ξ⟫} - 1|² ≤ min(4, 4π² ‖h‖² ‖ξ‖²)`. -/
theorem enorm_translationDiffSymbol_sq_le (h ξ : E) :
    ‖translationDiffSymbol h ξ‖ₑ ^ 2 ≤
      min 4 (ENNReal.ofReal (2 * π) ^ 2 * (‖h‖ₑ ^ 2 * ‖ξ‖ₑ ^ 2)) := by
  refine le_min ?_ ?_
  · have h' : ‖translationDiffSymbol h ξ‖ₑ ≤ 2 := by
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal (norm_translationDiffSymbol_le_two h ξ)).trans (by simp)
    calc ‖translationDiffSymbol h ξ‖ₑ ^ 2 ≤ (2 : ℝ≥0∞) ^ 2 := by gcongr
      _ = 4 := by norm_num
  · have h' : ‖translationDiffSymbol h ξ‖ₑ ≤ ENNReal.ofReal (2 * π) * (‖h‖ₑ * ‖ξ‖ₑ) := by
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (norm_translationDiffSymbol_le_mul h ξ)
    calc ‖translationDiffSymbol h ξ‖ₑ ^ 2
        ≤ (ENNReal.ofReal (2 * π) * (‖h‖ₑ * ‖ξ‖ₑ)) ^ 2 := by gcongr
      _ = ENNReal.ofReal (2 * π) ^ 2 * (‖h‖ₑ ^ 2 * ‖ξ‖ₑ ^ 2) := by ring

/-- The character `t ↦ e^{2πit}` on `ℝ` has temperate growth: all its derivatives are bounded. -/
theorem hasTemperateGrowth_fourierChar :
    (fun t : ℝ => (Real.fourierChar t : ℂ)).HasTemperateGrowth := by
  have hd : ∀ n : ℕ, iteratedDeriv n (fun t : ℝ => (Real.fourierChar t : ℂ)) =
      fun t => (2 * π * Complex.I) ^ n * Real.fourierChar t := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      ext t
      rw [deriv_const_mul _ (Real.differentiable_fourierChar t), Real.deriv_fourierChar]
      ring
  have hc : ContDiff ℝ ⊤ (fun t : ℝ => (Real.fourierChar t : ℂ)) := by
    simp_rw [Real.fourierChar_apply]
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id)).mul contDiff_const)
  refine ⟨hc.of_le le_top, fun n => ⟨0, (2 * π) ^ n, fun t => ?_⟩⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hd, norm_mul, Circle.norm_coe, mul_one,
    norm_pow, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat,
    Real.norm_of_nonneg Real.pi_pos.le]
  simp

/-- The character `ξ ↦ e^{2πi⟪h, ξ⟫}` has temperate growth. -/
theorem hasTemperateGrowth_fourierChar_inner (h : E) :
    (fun ξ : E => (Real.fourierChar (inner ℝ h ξ) : ℂ)).HasTemperateGrowth :=
  hasTemperateGrowth_fourierChar.comp (Function.hasTemperateGrowth_inner_right h)

/-- The symbol `ξ ↦ e^{2πi⟪h, ξ⟫} - 1` has temperate growth. -/
theorem hasTemperateGrowth_translationDiffSymbol (h : E) :
    (translationDiffSymbol h).HasTemperateGrowth :=
  (hasTemperateGrowth_fourierChar_inner h).sub (Function.HasTemperateGrowth.const 1)

end Symbol

/-! ### Translations of `L²` functions on the Fourier side -/

section Translation

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Translates of `Lᵖ` functions are in `Lᵖ`. -/
theorem memLp_comp_add_right {G : Type*} [NormedAddCommGroup G] {p : ℝ≥0∞} {f : E → G}
    (hf : MemLp f p volume) (h : E) : MemLp (fun x => f (x + h)) p volume :=
  hf.comp_measurePreserving (measurePreserving_add_right volume h)

/-- Translation differences of `Lᵖ` functions are in `Lᵖ`. -/
theorem memLp_sub_comp_add_right {G : Type*} [NormedAddCommGroup G] {p : ℝ≥0∞} {f : E → G}
    (hf : MemLp f p volume) (h : E) : MemLp (fun x => f (x + h) - f x) p volume :=
  (memLp_comp_add_right hf h).sub hf

/-- **Modulation**: `𝓕(e^{2πi⟪h, ·⟫} φ)(x) = 𝓕φ(x - h)` for a Schwartz function `φ`. -/
theorem fourier_smulLeftCLM_fourierChar_inner_apply (h : E) (φ : 𝓢(E, ℂ)) (x : E) :
    𝓕 (SchwartzMap.smulLeftCLM ℂ (fun ξ : E => (Real.fourierChar (inner ℝ h ξ) : ℂ)) φ) x =
      𝓕 φ (x - h) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_fourierChar_inner h),
    Circle.smul_def, smul_eq_mul]
  rw [inner_sub_right, sub_eq_add_neg (inner ℝ v x), neg_add, neg_neg, real_inner_comm v h,
    AddChar.map_add_eq_mul, Circle.coe_mul]
  ring

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {f : E → F}

/-- **The Fourier transform of a translate**: for `f ∈ L²(E; F)`,
`𝓕(f(· + h))(ξ) = e^{2πi⟪h, ξ⟫} 𝓕f(ξ)` for almost every `ξ` (Plancherel transforms). -/
theorem fourier_comp_add_right_ae_eq (hf : MemLp f 2 volume) (h : E) :
    (𝓕 ((memLp_comp_add_right hf h).toLp _) : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ => (Real.fourierChar (inner ℝ h ξ) : ℂ) • (𝓕 (hf.toLp f) : Lp F 2 volume) ξ := by
  refine ae_eq_smul_of_smulLeftCLM_toTemperedDistribution_eq
    (hasTemperateGrowth_fourierChar_inner h) ?_
  rw [← Lp.fourier_toTemperedDistribution_eq, ← Lp.fourier_toTemperedDistribution_eq]
  ext φ
  rw [smulLeftCLM_apply_apply, TemperedDistribution.fourier_apply,
    TemperedDistribution.fourier_apply, toTemperedDistribution_toLp_apply,
    toTemperedDistribution_toLp_apply]
  simp_rw [fourier_smulLeftCLM_fourierChar_inner_apply]
  rw [← integral_add_right_eq_self (fun x => 𝓕 φ (x - h) • f x) h]
  simp only [add_sub_cancel_right]

/-- **The translation difference as a Fourier multiplier**: for `f ∈ L²(E; F)`,
`𝓕(f(· + h) - f)(ξ) = (e^{2πi⟪h, ξ⟫} - 1) 𝓕f(ξ)` for almost every `ξ`. -/
theorem fourier_sub_comp_add_right_ae_eq (hf : MemLp f 2 volume) (h : E) :
    (𝓕 ((memLp_sub_comp_add_right hf h).toLp _) : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ => translationDiffSymbol h ξ • (𝓕 (hf.toLp f) : Lp F 2 volume) ξ := by
  have e : (memLp_sub_comp_add_right hf h).toLp (fun x => f (x + h) - f x) =
      (memLp_comp_add_right hf h).toLp _ - hf.toLp f :=
    MemLp.toLp_sub (memLp_comp_add_right hf h) hf
  rw [e, show (𝓕 ((memLp_comp_add_right hf h).toLp _ - hf.toLp f) : Lp F 2 volume) =
    𝓕 ((memLp_comp_add_right hf h).toLp _) - 𝓕 (hf.toLp f) from
    (Lp.fourierTransformₗᵢ E F).map_sub _ _]
  filter_upwards [Lp.coeFn_sub (𝓕 ((memLp_comp_add_right hf h).toLp _) : Lp F 2 volume)
      (𝓕 (hf.toLp f)), fourier_comp_add_right_ae_eq hf h] with ξ h1 h2
  rw [h1, Pi.sub_apply, h2, translationDiffSymbol, sub_smul, one_smul]

/-- **Plancherel for the translation difference**: for `f ∈ L²(E; F)` and `h ∈ E`,
`∫ ‖f(x + h) - f(x)‖² dx = ∫ |e^{2πi⟪h, ξ⟫} - 1|² ‖𝓕f(ξ)‖² dξ`. -/
theorem lintegral_enorm_sub_comp_add_right_sq (hf : MemLp f 2 volume) (h : E) :
    ∫⁻ x, ‖f (x + h) - f x‖ₑ ^ 2 =
      ∫⁻ ξ, ‖translationDiffSymbol h ξ‖ₑ ^ 2 *
        ‖(𝓕 (hf.toLp f) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  have hg := memLp_sub_comp_add_right hf h
  calc ∫⁻ x, ‖f (x + h) - f x‖ₑ ^ 2 = ‖hg.toLp _‖ₑ ^ 2 := by
        rw [← lintegral_enorm_sq_eq_enorm_sq]
        exact lintegral_congr_ae (hg.coeFn_toLp.mono fun x hx => by simp only [hx])
    _ = ‖(𝓕 (hg.toLp _) : Lp F 2 (volume : Measure E))‖ₑ ^ 2 := by
        rw [show ‖(𝓕 (hg.toLp _) : Lp F 2 (volume : Measure E))‖ₑ = ‖hg.toLp _‖ₑ from
          (Lp.fourierTransformₗᵢ E F).enorm_map _]
    _ = _ := by
        rw [← lintegral_enorm_sq_eq_enorm_sq]
        exact lintegral_congr_ae ((fourier_sub_comp_add_right_ae_eq hf h).mono fun ξ hξ => by
          simp only [hξ, enorm_smul, mul_pow])

end Translation

/-! ### The constant `fracFourierConst` -/

section Constant

/-- The **fractional Fourier constant**
`fracFourierConst n σ = ∫_{ℝⁿ} |e^{2πi⟪z, e⟫} - 1|² ‖z‖^{-n-2σ} dz` for a unit vector `e` (here the
first standard basis vector; by rotation invariance any unit vector of any `n`-dimensional real
inner-product space gives the same value, `lintegral_translationDiffSymbol_unit`). It is the
constant in `∫∫ ‖f(x + h) - f(x)‖² ‖h‖^{-n-2σ} dx dh = fracFourierConst n σ ‖f‖²_{Ḣ^σ}`, positive
for `n ≠ 0` and finite for `0 < σ < 1`. In dimension `0` the space is a point, the integrand
vanishes, and the constant is `0`. -/
def fracFourierConst : ℕ → ℝ → ℝ≥0∞
  | 0, _ => 0
  | n + 1, σ => ∫⁻ z : EuclideanSpace ℝ (Fin (n + 1)),
      ‖translationDiffSymbol z (EuclideanSpace.single 0 1)‖ₑ ^ 2 *
        (‖z‖ₑ ^ (((n + 1 : ℕ) : ℝ) + 2 * σ))⁻¹

/-- In dimension `0` the constant is `0`. -/
@[simp]
theorem fracFourierConst_zero (σ : ℝ) : fracFourierConst 0 σ = 0 :=
  rfl

/-- The integrand `z ↦ |e^{2πi⟪z, e⟫} - 1|² ‖z‖^{-p}` is measurable. -/
theorem measurable_enorm_translationDiffSymbol_sq_mul [MeasurableSpace E] [BorelSpace E]
    (e : E) (p : ℝ) :
    Measurable fun z : E => ‖translationDiffSymbol z e‖ₑ ^ 2 * (‖z‖ₑ ^ p)⁻¹ := by
  have hc : Continuous fun z : E => translationDiffSymbol z e := by
    unfold translationDiffSymbol
    fun_prop
  exact (hc.measurable.enorm.pow_const 2).mul (measurable_enorm.pow_const p).inv

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- **Isometry invariance** of the symbol integral: for a linear isometric equivalence `L`,
`∫ |e^{2πi⟪w, L e⟫} - 1|² ‖w‖^{-p} dw = ∫ |e^{2πi⟪z, e⟫} - 1|² ‖z‖^{-p} dz`. -/
theorem lintegral_translationDiffSymbol_linearIsometryEquiv {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [FiniteDimensional ℝ E']
    (L : E ≃ₗᵢ[ℝ] E') (e : E) (p : ℝ) :
    ∫⁻ w : E', ‖translationDiffSymbol w (L e)‖ₑ ^ 2 * (‖w‖ₑ ^ p)⁻¹ =
      ∫⁻ z : E, ‖translationDiffSymbol z e‖ₑ ^ 2 * (‖z‖ₑ ^ p)⁻¹ := by
  rw [← L.measurePreserving.lintegral_comp_emb L.toHomeomorph.measurableEmbedding]
  refine lintegral_congr fun z => ?_
  simp only [translationDiffSymbol, LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.enorm_map]

/-- **Rotation invariance** of the symbol integral: it only depends on `‖e‖`. -/
theorem lintegral_translationDiffSymbol_eq_of_norm_eq {e e' : E} (he : ‖e‖ = ‖e'‖) (p : ℝ) :
    ∫⁻ z : E, ‖translationDiffSymbol z e‖ₑ ^ 2 * (‖z‖ₑ ^ p)⁻¹ =
      ∫⁻ z : E, ‖translationDiffSymbol z e'‖ₑ ^ 2 * (‖z‖ₑ ^ p)⁻¹ := by
  rw [← lintegral_translationDiffSymbol_linearIsometryEquiv (ℝ ∙ (e - e'))ᗮ.reflection e p,
    Submodule.reflection_sub he]

/-- **The constant through any unit vector**: for `‖e‖ = 1` in an `n`-dimensional real
inner-product space, `∫ |e^{2πi⟪z, e⟫} - 1|² ‖z‖^{-n-2σ} dz = fracFourierConst n σ`. -/
theorem lintegral_translationDiffSymbol_unit {e : E} (he : ‖e‖ = 1) (σ : ℝ) :
    ∫⁻ z : E, ‖translationDiffSymbol z e‖ₑ ^ 2 *
        (‖z‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * σ))⁻¹ =
      fracFourierConst (Module.finrank ℝ E) σ := by
  have hnt : Nontrivial E := ⟨⟨e, 0, fun h => by simp [h] at he⟩⟩
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank ℝ E = m + 1 :=
    Nat.exists_eq_add_one.mpr Module.finrank_pos
  set L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hm)).repr
  rw [← lintegral_translationDiffSymbol_linearIsometryEquiv L, hm, fracFourierConst]
  refine lintegral_translationDiffSymbol_eq_of_norm_eq ?_ _
  rw [LinearIsometryEquiv.norm_map, he, PiLp.norm_single, norm_one]

/-- **Scaling**: for `ξ ≠ 0` and every real `σ`,
`∫ |e^{2πi⟪z, ξ⟫} - 1|² ‖z‖^{-n-2σ} dz = ‖ξ‖^{2σ} fracFourierConst n σ`. -/
theorem lintegral_translationDiffSymbol_eq {ξ : E} (hξ : ξ ≠ 0) (σ : ℝ) :
    ∫⁻ z : E, ‖translationDiffSymbol z ξ‖ₑ ^ 2 *
        (‖z‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * σ))⁻¹ =
      ‖ξ‖ₑ ^ (2 * σ) * fracFourierConst (Module.finrank ℝ E) σ := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set p : ℝ := n + 2 * σ
  set r : ℝ := ‖ξ‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr hξ
  set e : E := r⁻¹ • ξ
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr0.ne']
  set G : E → ℝ≥0∞ := fun w => ‖translationDiffSymbol w e‖ₑ ^ 2 * (‖w‖ₑ ^ p)⁻¹
  have hG : Measurable G := measurable_enorm_translationDiffSymbol_sq_mul e p
  have hre0 : ‖ξ‖ₑ ≠ 0 := enorm_ne_zero.mpr hξ
  have hpow0 : ‖ξ‖ₑ ^ p ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hre0) enorm_ne_top).ne'
  have hpowT : ‖ξ‖ₑ ^ p ≠ ⊤ := by
    rw [Ne, ENNReal.rpow_eq_top_iff]
    simp [hre0]
  -- pointwise: the integrand is `‖ξ‖^p G(‖ξ‖ z)`
  have hpt : ∀ z : E, ‖translationDiffSymbol z ξ‖ₑ ^ 2 * (‖z‖ₑ ^ p)⁻¹ =
      ‖ξ‖ₑ ^ p * G (r • z) := by
    intro z
    have hin : inner ℝ (r • z) e = inner ℝ z ξ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr0.ne',
        one_mul]
    simp only [G, translationDiffSymbol, hin]
    rw [enorm_smul, hr, enorm_norm, ENNReal.mul_rpow_of_ne_top enorm_ne_top enorm_ne_top,
      ENNReal.mul_inv (Or.inl hpow0) (Or.inl hpowT), ← mul_assoc, mul_comm (‖ξ‖ₑ ^ p),
      mul_assoc, ← mul_assoc (‖ξ‖ₑ ^ p), ENNReal.mul_inv_cancel hpow0 hpowT, one_mul]
  have hmap : ∫⁻ z, G (r • z) = ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| * ∫⁻ w, G w := by
    rw [← lintegral_map hG (measurable_const_smul r), Measure.map_addHaar_smul volume hr0.ne',
      lintegral_smul_measure, smul_eq_mul]
  simp_rw [hpt]
  rw [lintegral_const_mul _ (f := fun z => G (r • z)) (hG.comp (measurable_const_smul r)), hmap,
    lintegral_translationDiffSymbol_unit he, ← mul_assoc]
  congr 1
  rw [abs_of_pos (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow hr0.le, hr, ofReal_norm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_neg,
    ← ENNReal.rpow_add _ _ hre0 enorm_ne_top]
  congr 1
  ring

/-- `fracFourierConst n σ > 0` in positive dimension, for every real `σ`: the integrand is
positive on the nonempty open set where `e^{2πi⟪z, e⟫} ≠ 1`. -/
theorem fracFourierConst_pos {n : ℕ} (hn : n ≠ 0) (σ : ℝ) : 0 < fracFourierConst n σ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_add_one.mpr (Nat.pos_of_ne_zero hn)
  set e : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  have hs : Continuous (fun z : EuclideanSpace ℝ (Fin (m + 1)) => (z, e)) :=
    continuous_id.prodMk continuous_const
  have hsym : Continuous (fun z : EuclideanSpace ℝ (Fin (m + 1)) => translationDiffSymbol z e) := by
    have h := continuous_translationDiffSymbol.comp hs
    simpa only [Function.comp_def] using h
  have hU : IsOpen {z : EuclideanSpace ℝ (Fin (m + 1)) | translationDiffSymbol z e ≠ 0} :=
    isOpen_ne_fun hsym continuous_const
  have hz : translationDiffSymbol ((1 / 2 : ℝ) • e) e ≠ 0 := by
    have he : inner ℝ ((1 / 2 : ℝ) • e) e = 1 / 2 := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one]
      norm_num
    rw [translationDiffSymbol, he, Real.fourierChar_apply,
      show ((2 * π * (1 / 2) : ℝ) : ℂ) * Complex.I = π * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
    norm_num
  rw [fracFourierConst,
    lintegral_pos_iff_support (measurable_enorm_translationDiffSymbol_sq_mul _ _)]
  refine lt_of_lt_of_le (hU.measure_pos volume ⟨_, hz⟩) (measure_mono fun z hz => ?_)
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hz (translationDiffSymbol_zero_left e)
  refine mul_ne_zero (pow_ne_zero 2 (enorm_ne_zero.mpr hz)) (ENNReal.inv_ne_zero.mpr ?_)
  rw [Ne, ENNReal.rpow_eq_top_iff]
  simp [hz0]

/-- **An explicit bound for the constant**:
`fracFourierConst n σ ≤ ∫ min(4, 4π² ‖z‖²) ‖z‖^{-n-2σ} dz` on any `n`-dimensional real
inner-product space, from `|e^{2πit} - 1| ≤ min(2, 2π|t|)`. -/
theorem fracFourierConst_le_lintegral_min (σ : ℝ) :
    fracFourierConst (Module.finrank ℝ E) σ ≤
      ∫⁻ z : E, min 4 (ENNReal.ofReal (2 * π) ^ 2 * ‖z‖ₑ ^ 2) *
        (‖z‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * σ))⁻¹ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Module.finrank_zero_of_subsingleton, fracFourierConst_zero]
    exact zero_le
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have he : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  rw [← lintegral_translationDiffSymbol_unit he]
  refine lintegral_mono fun z => ?_
  have hz := enorm_translationDiffSymbol_sq_le z (‖v‖⁻¹ • v)
  rw [← ofReal_norm (‖v‖⁻¹ • v), he, ENNReal.ofReal_one, one_pow, mul_one] at hz
  gcongr

/-- `∫ min(4, C ‖z‖²) ‖z‖^{-n-2σ} dz < ∞` for `0 < σ < 1` and `C < ∞`. -/
private theorem lintegral_min_mul_rpow_lt_top [Nontrivial E] {σ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ < 1) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    ∫⁻ z : E, min 4 (C * ‖z‖ₑ ^ 2) * (‖z‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * σ))⁻¹ < ⊤ := by
  have hme : Measurable fun z : E => ‖z‖ₑ := measurable_enorm
  set d : ℝ := (Module.finrank ℝ E : ℝ) with hd
  have hd1 : (1 : ℝ) ≤ d := by
    rw [hd]
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℝ E)
  have hne : ∀ᵐ z ∂(volume : Measure E), z ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not, Set.setOf_eq_eq_singleton, measure_singleton]
  -- pointwise bound by the two radial pieces
  have hbound : ∀ᵐ z ∂(volume : Measure E), min 4 (C * ‖z‖ₑ ^ 2) * (‖z‖ₑ ^ (d + 2 * σ))⁻¹ ≤
      (ball (0 : E) 1).indicator (fun z => C * ‖z‖ₑ ^ (2 - (d + 2 * σ))) z +
      (ball (0 : E) 1)ᶜ.indicator (fun z => 4 * ‖z‖ₑ ^ (-(d + 2 * σ))) z := by
    filter_upwards [hne] with z hz0
    have hz0' : ‖z‖ₑ ≠ 0 := enorm_ne_zero.mpr hz0
    by_cases hz : z ∈ ball (0 : E) 1
    · rw [Set.indicator_of_mem hz, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz),
        add_zero]
      calc min 4 (C * ‖z‖ₑ ^ 2) * (‖z‖ₑ ^ (d + 2 * σ))⁻¹
          ≤ (C * ‖z‖ₑ ^ 2) * (‖z‖ₑ ^ (d + 2 * σ))⁻¹ := by
            gcongr
            exact min_le_right _ _
        _ = C * ‖z‖ₑ ^ (2 - (d + 2 * σ)) := by
            rw [sub_eq_add_neg, ENNReal.rpow_add (2 : ℝ) (-(d + 2 * σ)) hz0' enorm_ne_top,
              ENNReal.rpow_neg, ENNReal.rpow_two]
            ring
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_mem (Set.mem_compl hz), zero_add]
      calc min 4 (C * ‖z‖ₑ ^ 2) * (‖z‖ₑ ^ (d + 2 * σ))⁻¹
          ≤ 4 * (‖z‖ₑ ^ (d + 2 * σ))⁻¹ := by
            gcongr
            exact min_le_left _ _
        _ = 4 * ‖z‖ₑ ^ (-(d + 2 * σ)) := by rw [ENNReal.rpow_neg]
  have hmeas1 : Measurable fun z : E => C * ‖z‖ₑ ^ (2 - (d + 2 * σ)) :=
    measurable_const.mul (hme.pow_const _)
  -- the piece near the origin
  have h1 : ∫⁻ z in ball (0 : E) 1, C * ‖z‖ₑ ^ (2 - (d + 2 * σ)) < ⊤ := by
    rw [lintegral_const_mul _ (hme.pow_const _)]
    refine ENNReal.mul_lt_top hC.lt_top ?_
    have hint : IntegrableOn (fun x : E => ‖x‖ ^ (-(d + 2 * σ - 2))) (ball (0 : E) 1) := by
      rw [integrableOn_fun_norm_addHaar (μ := volume) (f := fun y : ℝ => y ^ (-(d + 2 * σ - 2)))]
      have hcongr : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ E - 1) •
          y ^ (-(d + 2 * σ - 2))) (Set.Ioo 0 1) ↔
          IntegrableOn (fun y : ℝ => y ^ (d - 1 + -(d + 2 * σ - 2))) (Set.Ioo 0 1) := by
        refine integrableOn_congr_fun (fun y hy => ?_) measurableSet_Ioo
        simp only [smul_eq_mul]
        rw [← Real.rpow_natCast y (Module.finrank ℝ E - 1), ← Real.rpow_add hy.1,
          Nat.cast_sub Module.finrank_pos, Nat.cast_one]
      rw [hcongr, intervalIntegral.integrableOn_Ioo_rpow_iff one_pos]
      linarith
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hint.lintegral_lt_top
    filter_upwards [ae_restrict_of_ae hne] with z hz
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hz)]
    refine le_of_eq ?_
    congr 2
    ring
  -- the piece at infinity
  have h2 : ∫⁻ z in (ball (0 : E) 1)ᶜ, (4 : ℝ≥0∞) * ‖z‖ₑ ^ (-(d + 2 * σ)) < ⊤ := by
    rw [lintegral_const_mul _ (hme.pow_const _)]
    refine ENNReal.mul_lt_top (by simp) ?_
    have hint : Integrable (fun z : E => 2 ^ (d + 2 * σ) * (1 + ‖z‖) ^ (-(d + 2 * σ))) :=
      (integrable_one_add_norm (E := E) (r := d + 2 * σ) (by rw [hd]; linarith)).const_mul _
    refine lt_of_le_of_lt ?_ hint.lintegral_lt_top
    calc ∫⁻ z in (ball (0 : E) 1)ᶜ, ‖z‖ₑ ^ (-(d + 2 * σ))
        ≤ ∫⁻ z in (ball (0 : E) 1)ᶜ,
            ENNReal.ofReal (2 ^ (d + 2 * σ) * (1 + ‖z‖) ^ (-(d + 2 * σ))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
          rw [Set.mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hz
          have hz0 : 0 < ‖z‖ := by linarith
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hz0]
          refine ENNReal.ofReal_le_ofReal ?_
          have hp : -(d + 2 * σ) ≤ 0 := by linarith
          have h3 : (2 * ‖z‖) ^ (-(d + 2 * σ)) ≤ (1 + ‖z‖) ^ (-(d + 2 * σ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hp
          rw [Real.mul_rpow (by norm_num) hz0.le, Real.rpow_neg (by norm_num)] at h3
          have h4 : 0 < (2 : ℝ) ^ (d + 2 * σ) := Real.rpow_pos_of_pos two_pos _
          calc ‖z‖ ^ (-(d + 2 * σ))
              = 2 ^ (d + 2 * σ) * (((2 : ℝ) ^ (d + 2 * σ))⁻¹ * ‖z‖ ^ (-(d + 2 * σ))) := by
                field_simp
            _ ≤ 2 ^ (d + 2 * σ) * (1 + ‖z‖) ^ (-(d + 2 * σ)) := by gcongr
      _ ≤ ∫⁻ z, ENNReal.ofReal (2 ^ (d + 2 * σ) * (1 + ‖z‖) ^ (-(d + 2 * σ))) :=
          setLIntegral_le_lintegral _ _
  calc ∫⁻ z, min 4 (C * ‖z‖ₑ ^ 2) * (‖z‖ₑ ^ (d + 2 * σ))⁻¹
      ≤ ∫⁻ z, (ball (0 : E) 1).indicator (fun z => C * ‖z‖ₑ ^ (2 - (d + 2 * σ))) z +
          (ball (0 : E) 1)ᶜ.indicator (fun z => 4 * ‖z‖ₑ ^ (-(d + 2 * σ))) z :=
        lintegral_mono_ae hbound
    _ = (∫⁻ z in ball (0 : E) 1, C * ‖z‖ₑ ^ (2 - (d + 2 * σ))) +
          ∫⁻ z in (ball (0 : E) 1)ᶜ, (4 : ℝ≥0∞) * ‖z‖ₑ ^ (-(d + 2 * σ)) := by
        rw [lintegral_add_left (hmeas1.indicator measurableSet_ball),
          lintegral_indicator measurableSet_ball, lintegral_indicator measurableSet_ball.compl]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨h1, h2⟩

/-- **Finiteness**: `fracFourierConst n σ < ∞` for `0 < σ < 1`, via
`|e^{2πi⟪z, e⟫} - 1|² ≤ min(4, 4π² ‖z‖²)`. -/
theorem fracFourierConst_lt_top (n : ℕ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    fracFourierConst n σ < ⊤ := by
  rcases n with _ | m
  · simp
  rw [fracFourierConst]
  have h := lintegral_min_mul_rpow_lt_top (E := EuclideanSpace ℝ (Fin (m + 1))) hσ0 hσ1
    (C := ENNReal.ofReal (2 * π) ^ 2) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  rw [finrank_euclideanSpace_fin] at h
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) h
  have hz := enorm_translationDiffSymbol_sq_le z (EuclideanSpace.single 0 1)
  rw [← ofReal_norm (EuclideanSpace.single _ _), PiLp.norm_single, norm_one, ENNReal.ofReal_one,
    one_pow, mul_one] at hz
  gcongr

/-- `fracFourierConst n σ ≠ ∞` for `0 < σ < 1`. -/
theorem fracFourierConst_ne_top (n : ℕ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    fracFourierConst n σ ≠ ⊤ :=
  (fracFourierConst_lt_top n hσ0 hσ1).ne

end Constant

/-! ### The double integral of translation differences on the Fourier side -/

section DoubleIntegral

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {f : E → F}

/-- **The Fourier formula for the double integral of translation differences**: for
`f ∈ L²(E; F)`, `n = dim E` and every real `σ`,
`∫∫ ‖f(x + h) - f(x)‖² ‖h‖^{-n-2σ} dx dh = fracFourierConst n σ ‖f‖²_{Ḣ^σ}`
(both sides may be infinite). -/
theorem lintegral_lintegral_enorm_sub_comp_add_right_sq (hf : MemLp f 2 volume) (σ : ℝ) :
    ∫⁻ h : E, (∫⁻ x, ‖f (x + h) - f x‖ₑ ^ 2) *
        (‖h‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * σ))⁻¹ =
      fracFourierConst (Module.finrank ℝ E) σ *
        homogeneousSobolevENorm σ (hf.toLp f : 𝓢'(E, F)) ^ 2 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Module.finrank_zero_of_subsingleton, fracFourierConst_zero, zero_mul]
    have h0 : ∀ x h : E, f (x + h) - f x = 0 := fun x h => by
      rw [Subsingleton.elim (x + h) x, sub_self]
    simp [h0]
  set p : ℝ := (Module.finrank ℝ E : ℝ) + 2 * σ
  set Ff : E → F := ((𝓕 (hf.toLp f) : Lp F 2 (volume : Measure E)) : E → F)
  set K : E → E → ℝ≥0∞ := fun h ξ =>
    ‖translationDiffSymbol h ξ‖ₑ ^ 2 * (‖h‖ₑ ^ p)⁻¹ * ‖Ff ξ‖ₑ ^ 2 with hK
  have hFf : AEStronglyMeasurable Ff volume := Lp.aestronglyMeasurable _
  -- Plancherel in `x`
  have h1 : ∀ h : E, (∫⁻ x, ‖f (x + h) - f x‖ₑ ^ 2) * (‖h‖ₑ ^ p)⁻¹ = ∫⁻ ξ, K h ξ := by
    intro h
    rw [lintegral_enorm_sub_comp_add_right_sq hf h, ← lintegral_mul_const'' _ ?_]
    · exact lintegral_congr fun ξ => by simp only [hK]; ring
    · exact ((continuous_translationDiffSymbol.comp
        (continuous_const.prodMk continuous_id)).measurable.enorm.pow_const 2).aemeasurable.mul
        (hFf.enorm.pow_const 2)
  -- Tonelli
  have hKm : AEMeasurable (Function.uncurry K) ((volume : Measure E).prod volume) :=
    ((measurable_translationDiffSymbol.enorm.pow_const 2).mul
      ((measurable_enorm.pow_const p).inv.comp measurable_fst)).aemeasurable.mul
      ((hFf.comp_snd).enorm.pow_const 2)
  -- the `h`-integral, for `ξ ≠ 0`
  have h3 : ∀ ξ : E, ξ ≠ 0 → ∫⁻ h, K h ξ =
      fracFourierConst (Module.finrank ℝ E) σ * (‖ξ‖ₑ ^ (2 * σ) * ‖Ff ξ‖ₑ ^ 2) := by
    intro ξ hξ
    rw [lintegral_mul_const _ (measurable_enorm_translationDiffSymbol_sq_mul ξ p),
      lintegral_translationDiffSymbol_eq hξ σ]
    ring
  have hne : ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not, Set.setOf_eq_eq_singleton, measure_singleton]
  simp_rw [h1]
  rw [lintegral_lintegral_swap hKm, homogeneousSobolevENorm_lp_sq, ← lintegral_const_mul'' _ ?_]
  · exact lintegral_congr_ae (hne.mono fun ξ hξ => h3 ξ hξ)
  · exact (measurable_enorm.pow_const _).aemeasurable.mul (hFf.enorm.pow_const 2)

/-- **Finiteness of the double integral** for `f ∈ L² ∩ Ḣ^σ`, `0 < σ < 1`. -/
theorem lintegral_lintegral_enorm_sub_comp_add_right_sq_lt_top (hf : MemLp f 2 volume)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hfσ : homogeneousSobolevENorm σ (hf.toLp f : 𝓢'(E, F)) < ⊤) :
    ∫⁻ h : E, (∫⁻ x, ‖f (x + h) - f x‖ₑ ^ 2) *
        (‖h‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * σ))⁻¹ < ⊤ := by
  rw [lintegral_lintegral_enorm_sub_comp_add_right_sq hf σ]
  exact ENNReal.mul_lt_top (fracFourierConst_lt_top _ hσ0 hσ1) (ENNReal.pow_lt_top hfσ)

/-- For `f ∈ L²(E; F)` on a nontrivial `E` and `0 < σ < 1`, the double integral of translation
differences is finite iff `f ∈ Ḣ^σ`. -/
theorem lintegral_lintegral_enorm_sub_comp_add_right_sq_lt_top_iff [Nontrivial E]
    (hf : MemLp f 2 volume) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∫⁻ h : E, (∫⁻ x, ‖f (x + h) - f x‖ₑ ^ 2) *
        (‖h‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * σ))⁻¹ < ⊤ ↔
      homogeneousSobolevENorm σ (hf.toLp f : 𝓢'(E, F)) < ⊤ := by
  refine ⟨fun h => ?_, lintegral_lintegral_enorm_sub_comp_add_right_sq_lt_top hf hσ0 hσ1⟩
  rw [lintegral_lintegral_enorm_sub_comp_add_right_sq hf σ] at h
  have hc := (fracFourierConst_pos (Module.finrank_pos (R := ℝ) (M := E)).ne' σ).ne'
  have h' := ENNReal.lt_top_of_mul_ne_top_right h.ne hc
  exact lt_top_iff_ne_top.2 fun htop => by simp [htop] at h'

end DoubleIntegral

end PDEResLib
