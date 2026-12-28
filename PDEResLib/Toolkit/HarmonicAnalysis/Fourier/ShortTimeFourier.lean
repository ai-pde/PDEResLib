import PDEResLib.Toolkit.HarmonicAnalysis.Schwartz.SchwartzTranslationModulation
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp

/-!
# The short-time Fourier transform of Schwartz functions

For a window `w ∈ 𝓢(E, ℂ)` and `f ∈ 𝓢(E, F)` (`E` a finite-dimensional real inner product space,
`F` a complex Banach space) the **short-time Fourier transform** is

  `V_w f (x, ξ) = ∫ e^{-2πi⟪y, ξ⟫} w(y - x) f(y) dy = 𝓕(w(· - x) f)(ξ)`

(`PDEResLib.shortTimeFourier`), with Mathlib's convention `𝓕f(ξ) = ∫ e^{-2πi⟪y, ξ⟫} f(y) dy`.
It is a function on the phase space `E × E`.

## Main definitions

* `PDEResLib.windowMul w x f : 𝓢(E, F)`: the windowed function `y ↦ w(y - x) • f(y)`.
* `PDEResLib.shortTimeFourier w f : E × E → F`: `V_w f (x, ξ) = 𝓕(windowMul w x f)(ξ)`.

## Main results

* `shortTimeFourier_apply`: the integral formula; `continuous_shortTimeFourier`: `V_w f` is
  jointly continuous.
* `lintegral_enorm_sq_shortTimeFourier` (Plancherel in `ξ`, from Mathlib's Plancherel theorem for
  Schwartz functions, `lintegral_enorm_sq_fourier_schwartz`):
  `∫ ‖V_w f(x, ξ)‖² dξ = ∫ |w(y - x)|² ‖f(y)‖² dy` for a complex Hilbert space `F`.
* `shortTimeFourier_eq_fourier` (**phase-space symmetry**):
  `V_w f (x, ξ) = e^{-2πi⟪x, ξ⟫} V_{𝓕⁻w} (𝓕f) (ξ, -x)`, so `‖V_w f (x, ξ)‖ = ‖V_{𝓕⁻w}(𝓕f)(ξ, -x)‖`.
* `smul_shortTimeFourier_smulLeftCLM` (**reproducing formula for a multiplication**): for a
  function `φ` of temperate growth,
  `‖w‖₂² V_w(φ f)(x, ξ) = ∫∫ 𝓕⁻ψ(ξ' - ξ) V_w f(x', ξ') dξ' dx'`, where
  `ψ(y) = w(y - x) φ(y) conj(w(y - x'))` (`PDEResLib.stftKernel`). It rests on
  `‖w‖₂² f(y) = ∫ conj(w(y - x')) w(y - x') f(y) dx'` (`integral_conj_smul_windowMul`), Fourier
  inversion in `ξ'` and the multiplication formula `∫ 𝓕⁻Ψ • g = ∫ Ψ • 𝓕⁻g` for integrable `Ψ`, `g`
  (`integral_fourierInv_smul_eq_integral_smul_fourierInv`).

The phase-space description of weighted Sobolev norms built on these facts is in
`Sobolev/Bessel/Weighted/Modulation.lean`.
-/

open MeasureTheory SchwartzMap FourierTransform
open scoped Real RealInnerProductSpace ComplexConjugate

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-! ### Definition -/

/-- The windowed function `y ↦ w(y - x) • f(y)`, a Schwartz function. -/
def windowMul (w : 𝓢(E, ℂ)) (x : E) (f : 𝓢(E, F)) : 𝓢(E, F) :=
  SchwartzMap.smulLeftCLM F (⇑(SchwartzMap.compSubConstCLM ℂ x w)) f

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `windowMul w x f y` equals `w (y - x) • f y`. -/
@[simp]
theorem windowMul_apply (w : 𝓢(E, ℂ)) (x : E) (f : 𝓢(E, F)) (y : E) :
    windowMul w x f y = w (y - x) • f y := by
  rw [windowMul, SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.hasTemperateGrowth _),
    SchwartzMap.compSubConstCLM_apply]

/-- The **short-time Fourier transform** `V_w f (x, ξ) = 𝓕(w(· - x) f)(ξ)` of `f ∈ 𝓢(E, F)` with
window `w ∈ 𝓢(E, ℂ)`, a function on the phase space `E × E`. -/
def shortTimeFourier (w : 𝓢(E, ℂ)) (f : 𝓢(E, F)) (z : E × E) : F :=
  𝓕 (windowMul w z.1 f) z.2

/-- `shortTimeFourier w f (x, ξ)` is the integral `∫ y, 𝐞 (-⟪y, ξ⟫) • (w (y - x) • f y)`. -/
theorem shortTimeFourier_apply (w : 𝓢(E, ℂ)) (f : 𝓢(E, F)) (x ξ : E) :
    shortTimeFourier w f (x, ξ) = ∫ y, 𝐞 (-⟪y, ξ⟫) • (w (y - x) • f y) := by
  simp only [shortTimeFourier, SchwartzMap.fourier_coe, Real.fourier_eq, windowMul_apply]

/-- The short-time Fourier transform is jointly continuous on the phase space. -/
theorem continuous_shortTimeFourier (w : 𝓢(E, ℂ)) (f : 𝓢(E, F)) :
    Continuous (shortTimeFourier w f) := by
  have h : shortTimeFourier w f = fun z : E × E ↦ ∫ y, 𝐞 (-⟪y, z.2⟫) • (w (y - z.1) • f y) :=
    funext fun z ↦ shortTimeFourier_apply w f z.1 z.2
  rw [h]
  refine continuous_of_dominated (bound := fun y ↦ SchwartzMap.seminorm ℂ 0 0 w * ‖f y‖)
    (fun z ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (fun z ↦ Filter.Eventually.of_forall fun y ↦ ?_) (f.integrable.norm.const_mul _)
    (Filter.Eventually.of_forall fun y ↦ by fun_prop)
  rw [Circle.norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_right (w.norm_le_seminorm ℂ _) (norm_nonneg _)

/-! ### Plancherel in the frequency variable -/

section Plancherel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Plancherel's theorem for Schwartz functions, as lower integrals. -/
theorem lintegral_enorm_sq_fourier_schwartz (h : 𝓢(E, H)) :
    ∫⁻ ξ, ‖𝓕 h ξ‖ₑ ^ 2 = ∫⁻ y, ‖h y‖ₑ ^ 2 := by
  have h1 := SchwartzMap.norm_fourier_toL2_eq h
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp] at h1
  rw [← eLpNorm_two_sq (by fun_prop), ← eLpNorm_two_sq (by fun_prop),
    (ENNReal.toReal_eq_toReal_iff' ((𝓕 h).memLp 2 two_ne_zero volume).eLpNorm_ne_top
      (h.memLp 2 two_ne_zero volume).eLpNorm_ne_top).1 h1]

/-- **Plancherel in `ξ`**: `∫ ‖V_w f(x, ξ)‖² dξ = ∫ |w(y - x)|² ‖f(y)‖² dy`. -/
theorem lintegral_enorm_sq_shortTimeFourier (w : 𝓢(E, ℂ)) (f : 𝓢(E, H)) (x : E) :
    ∫⁻ ξ, ‖shortTimeFourier w f (x, ξ)‖ₑ ^ 2 = ∫⁻ y, ‖w (y - x)‖ₑ ^ 2 * ‖f y‖ₑ ^ 2 := by
  simp only [shortTimeFourier]
  rw [lintegral_enorm_sq_fourier_schwartz]
  congr 1 with y
  rw [windowMul_apply, eNorm_smul, mul_pow]

/-- Plancherel for the short-time Fourier transform on the whole phase space. -/
theorem lintegral_enorm_sq_shortTimeFourier_prod (w : 𝓢(E, ℂ)) (f : 𝓢(E, H)) :
    (∫⁻ z : E × E, ‖shortTimeFourier w f z‖ₑ ^ 2 ∂volume.prod volume) =
      (∫⁻ x, ‖w x‖ₑ ^ 2) * ∫⁻ y, ‖f y‖ₑ ^ 2 := by
  have hc := (continuous_shortTimeFourier w f).eNorm.measurable.pow_const 2
  rw [lintegral_prod _ hc.aemeasurable]
  simp_rw [lintegral_enorm_sq_shortTimeFourier]
  have hm : Measurable (fun z : E × E ↦ ‖w (z.2 - z.1)‖ₑ ^ 2 * ‖f z.2‖ₑ ^ 2) :=
    ((w.continuous.eNorm.measurable.comp (measurable_snd.sub measurable_fst)).pow_const 2).mul
      ((f.continuous.eNorm.measurable.comp measurable_snd).pow_const 2)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have he (y : E) : (∫⁻ x, ‖w (y - x)‖ₑ ^ 2 * ‖f y‖ₑ ^ 2) =
      (∫⁻ x, ‖w x‖ₑ ^ 2) * ‖f y‖ₑ ^ 2 := by
    have hw : Measurable (fun x ↦ ‖w (y - x)‖ₑ ^ 2) :=
      (w.continuous.eNorm.measurable.comp (measurable_const.sub measurable_id)).pow_const 2
    rw [lintegral_mul_const _ hw]
    exact congrArg (fun a ↦ a * ‖f y‖ₑ ^ 2)
      (lintegral_sub_left_eq_self (μ := volume) (fun u ↦ ‖w u‖ₑ ^ 2) y)
  change (∫⁻ y, ∫⁻ x, ‖w (y - x)‖ₑ ^ 2 * ‖f y‖ₑ ^ 2) = _
  simp_rw [he]
  rw [lintegral_const_mul _ (f.continuous.eNorm.measurable.pow_const 2)]

end Plancherel

/-! ### Phase-space symmetry -/

variable [CompleteSpace F]

/-- **Phase-space symmetry** of the short-time Fourier transform:
`V_w f (x, ξ) = e^{-2πi⟪x, ξ⟫} V_{𝓕⁻w} (𝓕f) (ξ, -x)`. -/
theorem shortTimeFourier_eq_fourier (w : 𝓢(E, ℂ)) (f : 𝓢(E, F)) (x ξ : E) :
    shortTimeFourier w f (x, ξ) =
      𝐞 (-⟪x, ξ⟫) • shortTimeFourier (𝓕⁻ w) (𝓕 f) (ξ, -x) := by
  set h : 𝓢(E, ℂ) := FourierSchwartz.translate ξ (FourierSchwartz.modulate x (𝓕⁻ w))
  have hh : ∀ y, 𝓕 h y = 𝐞 (-⟪y, ξ⟫) • w (y - x) := fun y ↦ by
    rw [FourierSchwartz.fourier_translate_apply, FourierSchwartz.fourier_modulate_apply,
      FourierTransform.fourier_fourierInv_eq, real_inner_comm]
  have hh' : ∀ η, h η = 𝐞 (-⟪x, ξ⟫) • (𝐞 (-⟪η, -x⟫) • 𝓕⁻ w (η - ξ)) := fun η ↦ by
    rw [FourierSchwartz.translate_apply, FourierSchwartz.modulate_apply, smul_smul,
      ← AddChar.map_add_eq_mul, inner_neg_right, neg_neg, inner_sub_left, real_inner_comm x η]
    congr 2
    rw [real_inner_comm x ξ]
    ring
  rw [shortTimeFourier_apply, shortTimeFourier_apply]
  have e1 : ∫ y, 𝐞 (-⟪y, ξ⟫) • (w (y - x) • f y) = ∫ y, 𝓕 h y • f y := by
    congr 1 with y
    rw [hh, Circle.smul_def, Circle.smul_def, smul_eq_mul, mul_smul]
  rw [e1, SchwartzMap.integral_fourier_smul_eq, Circle.smul_def, ← integral_smul]
  congr 1 with η
  rw [hh']
  simp only [Circle.smul_def, smul_smul, smul_eq_mul]

/-! ### The reproducing formula -/

/-- The kernel `ψ(y) = w(y - x) φ(y) conj(w(y - x'))` of multiplication by `φ` in phase space:
`‖w‖₂² V_w(φ f)(x, ξ) = ∫∫ 𝓕⁻ψ(ξ' - ξ) V_w f(x', ξ') dξ' dx'`. -/
def stftKernel (w : 𝓢(E, ℂ)) (φ : E → ℂ) (x x' : E) (y : E) : ℂ :=
  w (y - x) * φ y * conj (w (y - x'))

/-- `∫ 𝓕⁻Ψ • g = ∫ Ψ • 𝓕⁻g` for integrable `Ψ` and `g`. -/
theorem integral_fourierInv_smul_eq_integral_smul_fourierInv {Ψ : E → ℂ} {g : E → F}
    (hΨ : Integrable Ψ) (hg : Integrable g) : ∫ η, 𝓕⁻ Ψ η • g η = ∫ y, Ψ y • 𝓕⁻ g y := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := volume) (ν := volume) (L := -(innerₗ E)) Real.continuous_fourierChar
    (by simp only [LinearMap.neg_apply, innerₗ_apply_apply]; fun_prop) hΨ hg
  have hflip : (-(innerₗ E)).flip = -(innerₗ E) := by
    ext v w
    simp [real_inner_comm]
  rw [hflip] at h
  exact h

/-- `‖w‖₂² f(y) = ∫ conj(w(y - x')) w(y - x') f(y) dx'`. -/
theorem integral_conj_smul_windowMul (w : 𝓢(E, ℂ)) (f : 𝓢(E, F)) (y : E) :
    ∫ x', conj (w (y - x')) • windowMul w x' f y = ((∫ u, ‖w u‖ ^ 2 : ℝ) : ℂ) • f y := by
  have h : ∀ x', conj (w (y - x')) • windowMul w x' f y =
      ((‖w (y - x')‖ ^ 2 : ℝ) : ℂ) • f y := fun x' ↦ by
    rw [windowMul_apply, smul_smul, Complex.conj_mul']
    push_cast
    rfl
  simp_rw [h]
  rw [integral_smul_const, integral_complex_ofReal,
    integral_sub_left_eq_self (fun u ↦ ‖w u‖ ^ 2) volume y]

/-- **Reproducing formula**: for `φ` of temperate growth,
`‖w‖₂² V_w(φ f)(x, ξ) = ∫∫ 𝓕⁻ψ(ξ' - ξ) V_w f(x', ξ') dξ' dx'`,
`ψ(y) = w(y - x) φ(y) conj(w(y - x'))`. -/
theorem smul_shortTimeFourier_smulLeftCLM (w : 𝓢(E, ℂ)) {φ : E → ℂ}
    (hφ : φ.HasTemperateGrowth) (f : 𝓢(E, F)) (x ξ : E) :
    ((∫ u, ‖w u‖ ^ 2 : ℝ) : ℂ) • shortTimeFourier w (SchwartzMap.smulLeftCLM F φ f) (x, ξ) =
      ∫ x', ∫ ξ', 𝓕⁻ (stftKernel w φ x x') (ξ' - ξ) • shortTimeFourier w f (x', ξ') := by
  set c : ℂ := ((∫ u, ‖w u‖ ^ 2 : ℝ) : ℂ)
  set Ψ : E → E → ℂ := fun x' y ↦ (𝐞 (-⟪y, ξ⟫) : ℂ) * stftKernel w φ x x' y with hΨ
  have hφc : Continuous φ := hφ.1.continuous
  -- Step 1: insert the reproducing identity for `c • f`
  have e1 : c • shortTimeFourier w (SchwartzMap.smulLeftCLM F φ f) (x, ξ) =
      ∫ y, ∫ x', Ψ x' y • windowMul w x' f y := by
    rw [shortTimeFourier_apply, ← integral_smul]
    congr 1 with y
    rw [SchwartzMap.smulLeftCLM_apply_apply hφ]
    have : c • 𝐞 (-⟪y, ξ⟫) • w (y - x) • φ y • f y =
        𝐞 (-⟪y, ξ⟫) • w (y - x) • φ y • ∫ x', conj (w (y - x')) • windowMul w x' f y := by
      rw [integral_conj_smul_windowMul, smul_comm c, smul_comm c, smul_comm c]
    rw [this]
    simp only [Circle.smul_def]
    rw [← integral_smul, ← integral_smul, ← integral_smul]
    congr 1 with x'
    simp only [hΨ, stftKernel, smul_smul]
    ring_nf
  -- Step 2: Fubini
  have hint : Integrable (Function.uncurry fun y x' ↦ Ψ x' y • windowMul w x' f y)
      (volume.prod volume) := by
    set P : 𝓢(E, F) := windowMul w x (SchwartzMap.smulLeftCLM F φ f)
    refine Integrable.mono' (g := fun p : E × E ↦ ‖w (p.1 - p.2)‖ ^ 2 * ‖P p.1‖) ?_ ?_ ?_
    · refine (integrable_prod_iff ?_).2 ⟨Filter.Eventually.of_forall fun y ↦ ?_, ?_⟩
      · exact (Continuous.aestronglyMeasurable (by fun_prop))
      · simpa using (((w.memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero).comp_sub_left
          y).mul_const ‖P y‖
      · have : ∀ y, ∫ x', ‖‖w (y - x')‖ ^ 2 * ‖P y‖‖ = (∫ u, ‖w u‖ ^ 2) * ‖P y‖ := fun y ↦ by
          simp_rw [norm_mul, norm_pow, norm_norm]
          rw [integral_mul_const, integral_sub_left_eq_self (fun u ↦ ‖w u‖ ^ 2) volume y]
        simp_rw [this]
        exact P.integrable.norm.const_mul _
    · exact Continuous.aestronglyMeasurable
        (by simp only [Function.uncurry_def, hΨ, stftKernel, windowMul_apply]; fun_prop)
    · filter_upwards with p
      simp only [Function.uncurry, hΨ, stftKernel, P, windowMul_apply,
        SchwartzMap.smulLeftCLM_apply_apply hφ, norm_smul, norm_mul, Complex.norm_conj,
        Circle.norm_coe]
      ring_nf
      rfl
  rw [e1, integral_integral_swap hint]
  congr 1 with x'
  -- Step 3: the multiplication formula in `y`
  have hΨi : Integrable (Ψ x') := by
    set Q : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ φ (SchwartzMap.compSubConstCLM ℂ x w)
    refine Integrable.mono' (Q.integrable.norm.mul_const (SchwartzMap.seminorm ℂ 0 0 w))
      (Continuous.aestronglyMeasurable (by simp only [hΨ, stftKernel]; fun_prop))
      (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [hΨ, stftKernel, Q, SchwartzMap.smulLeftCLM_apply_apply hφ,
      SchwartzMap.compSubConstCLM_apply, norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul,
      smul_eq_mul]
    rw [mul_comm ‖φ y‖]
    exact mul_le_mul_of_nonneg_left (w.norm_le_seminorm ℂ _) (by positivity)
  have hFourier : 𝓕⁻ (𝓕 (windowMul w x' f : E → F)) = (windowMul w x' f : E → F) := by
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
      FourierTransform.fourierInv_fourier_eq]
  have hgi : Integrable (𝓕 (windowMul w x' f : E → F)) := (𝓕 (windowMul w x' f)).integrable
  rw [← hFourier, ← integral_fourierInv_smul_eq_integral_smul_fourierInv hΨi hgi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ' ↦ ?_)
  change 𝓕⁻ (Ψ x') ξ' • shortTimeFourier w f (x', ξ') =
    𝓕⁻ (stftKernel w φ x x') (ξ' - ξ) • shortTimeFourier w f (x', ξ')
  apply congrArg (fun z : ℂ ↦ z • shortTimeFourier w f (x', ξ'))
  simp only [hΨ, Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, ← mul_assoc,
    ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_add_right, inner_neg_right,
    sub_eq_add_neg]

end PDEResLib
