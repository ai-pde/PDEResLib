import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import PDE.FunctionSpaces.SobolevSpace.SchwartzHsNorm

/-!
# Multiplication operators on the Fourier–Sobolev scale `Hˢ`

Let `φ = 𝓕⁻ q` be the inverse Fourier transform of an integrable `q` with
`∫ (1 + |ζ|²)^{a/2} |q(ζ)| dζ < ∞` (i.e. `⟨ξ⟩^a φ̂ ∈ L¹`). For `|s| ≤ a` and every Schwartz
function `f`,

  `‖φ f‖_{Hˢ} ≤ 2^{|s|/2} (∫ ⟨ζ⟩^a |q(ζ)| dζ) ‖f‖_{Hˢ}`

(`HsMultiplication.hsENormFn_mul_le`). The proof is the classical one: the product–convolution
formula `𝓕(φ f) = q ⋆ 𝓕 f` (`HsMultiplication.fourier_mul_eq_convolution`), Peetre's inequality
`⟨ξ⟩ˢ ≤ 2^{|s|/2} ⟨ξ − η⟩^{|s|} ⟨η⟩ˢ`, and Young's inequality `L¹ ⋆ L² → L²` in `lintegral` form
(`HsMultiplication.lintegral_convolution_sq_le`).

`Hˢ` norms are the Fourier-side norms of `SchwartzHsNorm` (Mathlib's normalisation
`𝓕f(ξ) = ∫ e^{−2πi⟨x,ξ⟩} f(x) dx`), extended verbatim to arbitrary integrable functions through
their `L¹` Fourier integral (`HsMultiplication.hsENormSqFn`).

For a Schwartz `φ`, `q = 𝓕 φ` satisfies the weighted `L¹` hypothesis for every `a`
(`HsMultiplication.integrable_weight_mul_schwartz`), so multiplication by `φ` is bounded on
every `Hˢ` (`HsMultiplication.hsENormFn_mul_le_of_schwartz`).
-/

open MeasureTheory ENNReal SchwartzMap Filter Topology
open scoped RealInnerProductSpace FourierTransform

noncomputable section

namespace HsMultiplication

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### The `Hˢ` norm of an integrable function via its `L¹` Fourier integral -/

/-- `‖g‖²_{Hˢ} = ∫ (1 + |ξ|²)ˢ |𝓕g(ξ)|² dξ`, for a function `g : V → ℂ` (meaningful when `g ∈ L¹`,
where `𝓕 g` is the classical Fourier integral). -/
def hsENormSqFn (s : ℝ) (g : V → ℂ) : ℝ≥0∞ :=
  ∫⁻ ξ, SchwartzHs.weight s ξ * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ)

/-- `‖g‖_{Hˢ} = (∫ (1 + |ξ|²)ˢ |𝓕g(ξ)|² dξ)^{1/2}`. -/
def hsENormFn (s : ℝ) (g : V → ℂ) : ℝ≥0∞ := hsENormSqFn s g ^ (1 / 2 : ℝ)

theorem hsENormSqFn_schwartz (s : ℝ) (f : 𝓢(V, ℂ)) :
    hsENormSqFn s (f : V → ℂ) = SchwartzHs.hsENormSq s f := by
  unfold hsENormSqFn SchwartzHs.hsENormSq
  simp only [fourierTransformCLM_apply, fourier_coe]

theorem hsENormFn_schwartz (s : ℝ) (f : 𝓢(V, ℂ)) :
    hsENormFn s (f : V → ℂ) = SchwartzHs.hsENorm s f := by
  unfold hsENormFn SchwartzHs.hsENorm
  rw [hsENormSqFn_schwartz]

/-! ### Peetre's inequality (general inner product space) -/

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem one_add_norm_sq_le (ξ η : V) :
    1 + ‖ξ‖ ^ 2 ≤ 2 * (1 + ‖η‖ ^ 2) * (1 + ‖ξ - η‖ ^ 2) := by
  have h1 : ‖ξ‖ ≤ ‖η‖ + ‖ξ - η‖ := by
    calc ‖ξ‖ = ‖(ξ - η) + η‖ := by rw [sub_add_cancel]
    _ ≤ ‖ξ - η‖ + ‖η‖ := norm_add_le _ _
    _ = ‖η‖ + ‖ξ - η‖ := by ring
  have h2 : ‖ξ‖ * ‖ξ‖ ≤ (‖η‖ + ‖ξ - η‖) * (‖η‖ + ‖ξ - η‖) :=
    mul_self_le_mul_self (norm_nonneg ξ) h1
  simp only [sq] at *
  nlinarith [mul_self_nonneg (‖η‖ - ‖ξ - η‖), mul_self_nonneg (‖η‖ * ‖ξ - η‖),
    norm_nonneg η, norm_nonneg (ξ - η)]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- **Peetre's inequality**: `(1 + |ξ|²)^s (1 + |η|²)^{−s} ≤ 2^{|s|} (1 + |ξ − η|²)^{|s|}`. -/
theorem peetre (ξ η : V) (s : ℝ) :
    (1 + ‖ξ‖ ^ 2) ^ s * (1 + ‖η‖ ^ 2) ^ (-s) ≤ 2 ^ |s| * (1 + ‖ξ - η‖ ^ 2) ^ |s| := by
  have key : ∀ (ξ η : V) (t : ℝ), 0 ≤ t →
      (1 + ‖ξ‖ ^ 2) ^ t * (1 + ‖η‖ ^ 2) ^ (-t) ≤ 2 ^ t * (1 + ‖ξ - η‖ ^ 2) ^ t := by
    intro ξ η t ht
    have pos_eta : (0 : ℝ) < 1 + ‖η‖ ^ 2 := by positivity
    have div_le : (1 + ‖ξ‖ ^ 2) / (1 + ‖η‖ ^ 2) ≤ 2 * (1 + ‖ξ - η‖ ^ 2) := by
      rw [div_le_iff₀ pos_eta]
      calc 1 + ‖ξ‖ ^ 2 ≤ 2 * (1 + ‖η‖ ^ 2) * (1 + ‖ξ - η‖ ^ 2) := one_add_norm_sq_le ξ η
        _ = 2 * (1 + ‖ξ - η‖ ^ 2) * (1 + ‖η‖ ^ 2) := by ring
    have raised := Real.rpow_le_rpow (div_nonneg (by positivity) pos_eta.le) div_le ht
    rw [Real.div_rpow (by positivity) pos_eta.le, Real.mul_rpow (by norm_num) (by positivity),
      div_eq_mul_inv, ← Real.rpow_neg pos_eta.le] at raised
    exact raised
  by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hs]; exact key ξ η s hs
  · push Not at hs
    rw [abs_of_neg hs]
    have := key η ξ (-s) (by linarith)
    rw [neg_neg, norm_sub_rev] at this
    linarith [this]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Square-root form of Peetre's inequality:
`(1 + |ξ|²)^{s/2} ≤ 2^{|s|/2} (1 + |ξ − η|²)^{|s|/2} (1 + |η|²)^{s/2}`. -/
theorem peetre_half (ξ η : V) (s : ℝ) :
    (1 + ‖ξ‖ ^ 2) ^ (s / 2) ≤
      2 ^ (|s| / 2) * (1 + ‖ξ - η‖ ^ 2) ^ (|s| / 2) * (1 + ‖η‖ ^ 2) ^ (s / 2) := by
  have h := peetre ξ η (s / 2)
  have pos_eta : (0 : ℝ) < 1 + ‖η‖ ^ 2 := by positivity
  have hη : 0 < (1 + ‖η‖ ^ 2) ^ (s / 2) := Real.rpow_pos_of_pos pos_eta _
  rw [abs_div, abs_two] at h
  have hinv : (1 + ‖η‖ ^ 2) ^ (-(s / 2)) = ((1 + ‖η‖ ^ 2) ^ (s / 2))⁻¹ :=
    Real.rpow_neg pos_eta.le _
  rw [hinv] at h
  calc (1 + ‖ξ‖ ^ 2) ^ (s / 2)
      = (1 + ‖ξ‖ ^ 2) ^ (s / 2) * ((1 + ‖η‖ ^ 2) ^ (s / 2))⁻¹ * (1 + ‖η‖ ^ 2) ^ (s / 2) := by
        field_simp
    _ ≤ 2 ^ (|s| / 2) * (1 + ‖ξ - η‖ ^ 2) ^ (|s| / 2) * (1 + ‖η‖ ^ 2) ^ (s / 2) :=
        mul_le_mul_of_nonneg_right h hη.le

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `ℝ≥0∞` form of `peetre_half`, in terms of `SchwartzHs.weight`. -/
theorem weight_half_le (ξ η : V) (s : ℝ) :
    SchwartzHs.weight (s / 2) ξ ≤
      ENNReal.ofReal (2 ^ (|s| / 2)) * SchwartzHs.weight (|s| / 2) (ξ - η) *
        SchwartzHs.weight (s / 2) η := by
  unfold SchwartzHs.weight
  rw [ENNReal.ofReal_rpow_of_pos (by positivity : (0:ℝ) < 1 + ‖ξ‖ ^ 2),
    ENNReal.ofReal_rpow_of_pos (by positivity : (0:ℝ) < 1 + ‖ξ - η‖ ^ 2),
    ENNReal.ofReal_rpow_of_pos (by positivity : (0:ℝ) < 1 + ‖η‖ ^ 2),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (peetre_half ξ η s)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem weight_ne_top (s : ℝ) (ξ : V) : SchwartzHs.weight s ξ ≠ ⊤ := by
  unfold SchwartzHs.weight
  exact ENNReal.rpow_ne_top_of_nonneg' (by simp; positivity) ENNReal.ofReal_ne_top

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem weight_sq (s : ℝ) (ξ : V) :
    SchwartzHs.weight (s / 2) ξ ^ (2 : ℝ) = SchwartzHs.weight s ξ := by
  unfold SchwartzHs.weight
  rw [← ENNReal.rpow_mul]; congr 1; ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem measurable_weight (s : ℝ) : Measurable (SchwartzHs.weight s : V → ℝ≥0∞) := by
  unfold SchwartzHs.weight
  exact (ENNReal.measurable_ofReal.comp (by fun_prop)).pow_const s

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Monotonicity of the weight in the exponent (the base is `≥ 1`). -/
theorem weight_mono {s t : ℝ} (hst : s ≤ t) (ξ : V) :
    SchwartzHs.weight s ξ ≤ SchwartzHs.weight t ξ := by
  unfold SchwartzHs.weight
  apply ENNReal.rpow_le_rpow_of_exponent_le _ hst
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ‖ξ‖])

/-! ### Young's inequality `L¹ ⋆ L² → L²` in `lintegral` form -/

/-- Pointwise Cauchy–Schwarz: `(∫ K(ζ) F(ξ−ζ) dζ)² ≤ (∫ K) ∫ K(ζ) F(ξ−ζ)² dζ`. -/
theorem lintegral_mul_sq_le {K G : V → ℝ≥0∞} (hK : Measurable K) (hG : Measurable G) :
    (∫⁻ ζ, K ζ * G ζ) ^ (2 : ℝ) ≤ (∫⁻ ζ, K ζ) * ∫⁻ ζ, K ζ * G ζ ^ (2 : ℝ) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]; norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure V) hpq
    (f := fun ζ => K ζ ^ (1 / 2 : ℝ)) (g := fun ζ => K ζ ^ (1 / 2 : ℝ) * G ζ)
    (hK.pow_const _).aemeasurable ((hK.pow_const _).mul hG).aemeasurable
  have h1 : ∀ ζ, ((fun ζ => K ζ ^ (1 / 2 : ℝ)) * fun ζ => K ζ ^ (1 / 2 : ℝ) * G ζ) ζ =
      K ζ * G ζ := fun ζ => by
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)]
    norm_num
  have h2 : ∀ ζ, (K ζ ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = K ζ := fun ζ => by
    rw [← ENNReal.rpow_mul]; norm_num
  have h3 : ∀ ζ, (K ζ ^ (1 / 2 : ℝ) * G ζ) ^ (2 : ℝ) = K ζ * G ζ ^ (2 : ℝ) := fun ζ => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h2]
  simp only [h1, h2, h3] at h
  calc (∫⁻ ζ, K ζ * G ζ) ^ (2 : ℝ)
      ≤ ((∫⁻ ζ, K ζ) ^ (1 / 2 : ℝ) * (∫⁻ ζ, K ζ * G ζ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = (∫⁻ ζ, K ζ) * ∫⁻ ζ, K ζ * G ζ ^ (2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num

/-- **Young's inequality `L¹ ⋆ L² → L²`** (squared, `lintegral` form): for measurable
`K, F : V → ℝ≥0∞`, `∫ (∫ K(ζ) F(ξ−ζ) dζ)² dξ ≤ (∫ K)² ∫ F²`. -/
theorem lintegral_convolution_sq_le {K F : V → ℝ≥0∞} (hK : Measurable K) (hF : Measurable F) :
    ∫⁻ ξ, (∫⁻ ζ, K ζ * F (ξ - ζ)) ^ (2 : ℝ) ≤ (∫⁻ ζ, K ζ) ^ (2 : ℝ) * ∫⁻ η, F η ^ (2 : ℝ) := by
  have hG : Measurable fun p : V × V => K p.2 * F (p.1 - p.2) ^ (2 : ℝ) :=
    (hK.comp measurable_snd).mul ((hF.comp (measurable_fst.sub measurable_snd)).pow_const _)
  calc ∫⁻ ξ, (∫⁻ ζ, K ζ * F (ξ - ζ)) ^ (2 : ℝ)
      ≤ ∫⁻ ξ, (∫⁻ ζ, K ζ) * ∫⁻ ζ, K ζ * F (ξ - ζ) ^ (2 : ℝ) :=
        lintegral_mono fun ξ => lintegral_mul_sq_le hK (hF.comp (measurable_const.sub measurable_id))
    _ = (∫⁻ ζ, K ζ) * ∫⁻ ξ, ∫⁻ ζ, K ζ * F (ξ - ζ) ^ (2 : ℝ) :=
        lintegral_const_mul _ hG.lintegral_prod_right'
    _ = (∫⁻ ζ, K ζ) * ∫⁻ ζ, ∫⁻ ξ, K ζ * F (ξ - ζ) ^ (2 : ℝ) := by
        rw [lintegral_lintegral_swap hG.aemeasurable]
    _ = (∫⁻ ζ, K ζ) * ∫⁻ ζ, K ζ * ∫⁻ η, F η ^ (2 : ℝ) := by
        congr 1
        refine lintegral_congr fun ζ => ?_
        have hm : Measurable fun ξ => F (ξ - ζ) ^ (2 : ℝ) :=
          (hF.comp (measurable_id.sub measurable_const)).pow_const _
        rw [lintegral_const_mul _ hm]
        congr 1
        exact lintegral_sub_right_eq_self (fun η => F η ^ (2 : ℝ)) ζ
    _ = (∫⁻ ζ, K ζ) ^ (2 : ℝ) * ∫⁻ η, F η ^ (2 : ℝ) := by
        rw [lintegral_mul_const _ hK, ENNReal.rpow_two, sq, mul_assoc]

/-! ### The product–convolution formula `𝓕(φ f) = q ⋆ 𝓕 f` for `φ = 𝓕⁻ q` -/

/-- For `q ∈ L¹` and a Schwartz function `f`, `𝓕((𝓕⁻ q) · f)(ξ) = ∫ q(ζ) 𝓕f(ξ − ζ) dζ`. -/
theorem fourier_mul_eq_convolution {q : V → ℂ} (hq : Integrable q) (f : 𝓢(V, ℂ)) (ξ : V) :
    𝓕 (fun x => 𝓕⁻ q x * f x) ξ = ∫ ζ, q ζ * 𝓕 (f : V → ℂ) (ξ - ζ) := by
  -- the double integrand
  set F : V → V → ℂ := fun x ζ =>
    Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) *
      (Complex.exp (↑(2 * Real.pi * ⟪ζ, x⟫) * Complex.I) * q ζ * f x) with hF
  have hFint : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hmaj : Integrable (fun p : V × V => ‖(f : V → ℂ) p.1‖ * ‖q p.2‖) (volume.prod volume) :=
      Integrable.mul_prod (f.integrable (μ := volume)).norm hq.norm
    refine hmaj.mono' ?_ (Filter.Eventually.of_forall fun ⟨x, ζ⟩ => ?_)
    · apply AEStronglyMeasurable.mul
      · exact (Continuous.aestronglyMeasurable (by fun_prop))
      · apply AEStronglyMeasurable.mul
        · apply AEStronglyMeasurable.mul
          · exact (Continuous.aestronglyMeasurable (by fun_prop))
          · exact hq.aestronglyMeasurable.comp_snd
        · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · simp only [Function.uncurry_apply_pair, hF, norm_mul, Complex.norm_exp_ofReal_mul_I,
        one_mul]
      exact le_of_eq (mul_comm _ _)
  calc 𝓕 (fun x => 𝓕⁻ q x * f x) ξ
      = ∫ x, ∫ ζ, F x ζ := by
        rw [Real.fourier_eq']
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [hF, Real.fourierInv_eq', smul_eq_mul]
        rw [← integral_mul_const, ← integral_const_mul]
    _ = ∫ ζ, ∫ x, F x ζ := integral_integral_swap hFint
    _ = ∫ ζ, q ζ * 𝓕 (f : V → ℂ) (ξ - ζ) := by
        congr 1; funext ζ
        rw [Real.fourier_eq', ← integral_const_mul]
        congr 1; funext x
        simp only [hF, smul_eq_mul]
        have hexp : Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) *
            Complex.exp (↑(2 * Real.pi * ⟪ζ, x⟫) * Complex.I) =
            Complex.exp (↑(-2 * Real.pi * ⟪x, ξ - ζ⟫) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          rw [inner_sub_right, real_inner_comm ζ x]
          push_cast
          ring
        rw [← hexp]
        ring

/-- `lintegral_convolution_sq_le` for an a.e.-measurable kernel `K`. -/
theorem lintegral_convolution_sq_le' {K F : V → ℝ≥0∞} (hK : AEMeasurable K) (hF : Measurable F) :
    ∫⁻ ξ, (∫⁻ ζ, K ζ * F (ξ - ζ)) ^ (2 : ℝ) ≤ (∫⁻ ζ, K ζ) ^ (2 : ℝ) * ∫⁻ η, F η ^ (2 : ℝ) := by
  have h1 : ∀ ξ, ∫⁻ ζ, K ζ * F (ξ - ζ) = ∫⁻ ζ, hK.mk K ζ * F (ξ - ζ) := fun ξ =>
    lintegral_congr_ae (hK.ae_eq_mk.mono fun ζ h => by simp only [h])
  have h2 : ∫⁻ ζ, K ζ = ∫⁻ ζ, hK.mk K ζ := lintegral_congr_ae hK.ae_eq_mk
  simp_rw [h1, h2]
  exact lintegral_convolution_sq_le hK.measurable_mk hF

/-! ### Basic properties of `φ = 𝓕⁻ q`, `q ∈ L¹` -/

/-- The inverse Fourier transform of an integrable function is continuous. -/
theorem continuous_fourierInv {q : V → ℂ} (hq : Integrable q) : Continuous (𝓕⁻ q) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hq.comp_neg

/-- Riemann–Lebesgue: `𝓕⁻ q → 0` at infinity. -/
theorem tendsto_fourierInv_cocompact (q : V → ℂ) : Tendsto (𝓕⁻ q) (cocompact V) (𝓝 0) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact tendsto_integral_exp_inner_smul_cocompact _

/-! ### The multiplier estimate -/

/-- Pointwise bound: `⟨ξ⟩ˢ |𝓕(φ f)(ξ)| ≤ 2^{|s|/2} ∫ ⟨ζ⟩^{|s|} |q(ζ)| ⟨ξ−ζ⟩ˢ |𝓕f(ξ−ζ)| dζ`
for `φ = 𝓕⁻ q` (here `⟨ξ⟩ˢ = weight (s/2) ξ`). -/
theorem weight_mul_enorm_fourier_mul_le {q : V → ℂ} (hq : Integrable q) (f : 𝓢(V, ℂ)) (s : ℝ)
    (ξ : V) :
    SchwartzHs.weight (s / 2) ξ * ‖𝓕 (fun x => 𝓕⁻ q x * f x) ξ‖ₑ ≤
      ENNReal.ofReal (2 ^ (|s| / 2)) *
        ∫⁻ ζ, (SchwartzHs.weight (|s| / 2) ζ * ‖q ζ‖ₑ) *
          (SchwartzHs.weight (s / 2) (ξ - ζ) * ‖𝓕 (f : V → ℂ) (ξ - ζ)‖ₑ) := by
  rw [fourier_mul_eq_convolution hq f ξ]
  calc SchwartzHs.weight (s / 2) ξ * ‖∫ ζ, q ζ * 𝓕 (f : V → ℂ) (ξ - ζ)‖ₑ
      ≤ SchwartzHs.weight (s / 2) ξ * ∫⁻ ζ, ‖q ζ * 𝓕 (f : V → ℂ) (ξ - ζ)‖ₑ :=
        mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _
    _ = ∫⁻ ζ, SchwartzHs.weight (s / 2) ξ * (‖q ζ‖ₑ * ‖𝓕 (f : V → ℂ) (ξ - ζ)‖ₑ) := by
        rw [← lintegral_const_mul' _ _ (weight_ne_top _ _)]
        simp only [enorm_mul]
    _ ≤ ∫⁻ ζ, ENNReal.ofReal (2 ^ (|s| / 2)) *
          ((SchwartzHs.weight (|s| / 2) ζ * ‖q ζ‖ₑ) *
            (SchwartzHs.weight (s / 2) (ξ - ζ) * ‖𝓕 (f : V → ℂ) (ξ - ζ)‖ₑ)) := by
        refine lintegral_mono fun ζ => ?_
        have h := weight_half_le ξ (ξ - ζ) s
        rw [_root_.sub_sub_cancel] at h
        calc SchwartzHs.weight (s / 2) ξ * (‖q ζ‖ₑ * ‖𝓕 (f : V → ℂ) (ξ - ζ)‖ₑ)
            ≤ (ENNReal.ofReal (2 ^ (|s| / 2)) * SchwartzHs.weight (|s| / 2) ζ *
                SchwartzHs.weight (s / 2) (ξ - ζ)) * (‖q ζ‖ₑ * ‖𝓕 (f : V → ℂ) (ξ - ζ)‖ₑ) :=
              mul_le_mul_left h _
          _ = _ := by ring
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **Multiplier estimate, squared form.** If `φ = 𝓕⁻ q` with `q ∈ L¹` and
`∫ (1 + |ζ|²)^{a/2} |q(ζ)| dζ < ∞`, then for `|s| ≤ a` and every Schwartz `f`,
`‖φ f‖²_{Hˢ} ≤ (2^{|s|/2} ∫ ⟨ζ⟩^a |q(ζ)| dζ)² ‖f‖²_{Hˢ}`. -/
theorem hsENormSqFn_mul_le {a s : ℝ} (hs : |s| ≤ a) {q : V → ℂ} (hq : Integrable q)
    (hqa : Integrable fun ζ => (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖q ζ‖) (f : 𝓢(V, ℂ)) :
    hsENormSqFn s (fun x => 𝓕⁻ q x * f x) ≤
      ENNReal.ofReal (2 ^ (|s| / 2) * ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖q ζ‖) ^ (2 : ℝ) *
        SchwartzHs.hsENormSq s f := by
  set K : V → ℝ≥0∞ := fun ζ => SchwartzHs.weight (|s| / 2) ζ * ‖q ζ‖ₑ with hK
  set F : V → ℝ≥0∞ := fun η => SchwartzHs.weight (s / 2) η * ‖𝓕 (f : V → ℂ) η‖ₑ with hF
  have hKm : AEMeasurable K := (measurable_weight _).aemeasurable.mul hq.aemeasurable.enorm
  have hFm : Measurable F :=
    (measurable_weight _).mul ((𝓕 f).continuous.measurable.enorm)
  -- the `L¹` norm of the kernel
  have hKint : ∫⁻ ζ, K ζ ≤ ENNReal.ofReal (∫ ζ, (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖q ζ‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hqa
      (Filter.Eventually.of_forall fun ζ => by positivity)]
    refine lintegral_mono fun ζ => ?_
    rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
    apply mul_le_mul_left
    calc SchwartzHs.weight (|s| / 2) ζ ≤ SchwartzHs.weight (a / 2) ζ :=
          weight_mono (by linarith) ζ
      _ = ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (a / 2)) := by
          unfold SchwartzHs.weight
          rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
  -- pointwise squared bound
  have hpt : ∀ ξ, SchwartzHs.weight s ξ * ‖𝓕 (fun x => 𝓕⁻ q x * f x) ξ‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 ^ (|s| / 2)) ^ (2 : ℝ) * (∫⁻ ζ, K ζ * F (ξ - ζ)) ^ (2 : ℝ) := fun ξ => by
    rw [← weight_sq, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    exact ENNReal.rpow_le_rpow (weight_mul_enorm_fourier_mul_le hq f s ξ) (by norm_num)
  -- `∫ F² = ‖f‖²_{Hˢ}`
  have hF2 : ∫⁻ η, F η ^ (2 : ℝ) = SchwartzHs.hsENormSq s f := by
    unfold SchwartzHs.hsENormSq
    refine lintegral_congr fun η => ?_
    simp only [hF, fourierTransformCLM_apply, fourier_coe]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), weight_sq]
  calc hsENormSqFn s (fun x => 𝓕⁻ q x * f x)
      = ∫⁻ ξ, SchwartzHs.weight s ξ * ‖𝓕 (fun x => 𝓕⁻ q x * f x) ξ‖ₑ ^ (2 : ℝ) := rfl
    _ ≤ ∫⁻ ξ, ENNReal.ofReal (2 ^ (|s| / 2)) ^ (2 : ℝ) * (∫⁻ ζ, K ζ * F (ξ - ζ)) ^ (2 : ℝ) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (2 ^ (|s| / 2)) ^ (2 : ℝ) * ∫⁻ ξ, (∫⁻ ζ, K ζ * F (ξ - ζ)) ^ (2 : ℝ) :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal (2 ^ (|s| / 2)) ^ (2 : ℝ) *
          ((∫⁻ ζ, K ζ) ^ (2 : ℝ) * ∫⁻ η, F η ^ (2 : ℝ)) :=
        mul_le_mul_right (lintegral_convolution_sq_le' hKm hFm) _
    _ ≤ ENNReal.ofReal (2 ^ (|s| / 2)) ^ (2 : ℝ) *
          (ENNReal.ofReal (∫ ζ, (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖q ζ‖) ^ (2 : ℝ) *
            SchwartzHs.hsENormSq s f) := by
        rw [hF2]
        exact mul_le_mul_right (mul_le_mul_left (ENNReal.rpow_le_rpow hKint (by norm_num)) _) _
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          mul_assoc]

/-- **Multiplication by `φ = 𝓕⁻ q` is bounded on `Hˢ`, `|s| ≤ a`** (Schwartz level):
`‖φ f‖_{Hˢ} ≤ 2^{|s|/2} (∫ (1 + |ζ|²)^{a/2} |q(ζ)| dζ) ‖f‖_{Hˢ}` for every Schwartz `f`. -/
theorem hsENormFn_mul_le {a s : ℝ} (hs : |s| ≤ a) {q : V → ℂ} (hq : Integrable q)
    (hqa : Integrable fun ζ => (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖q ζ‖) (f : 𝓢(V, ℂ)) :
    hsENormFn s (fun x => 𝓕⁻ q x * f x) ≤
      ENNReal.ofReal (2 ^ (|s| / 2) * ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖q ζ‖) *
        SchwartzHs.hsENorm s f := by
  unfold hsENormFn SchwartzHs.hsENorm
  calc hsENormSqFn s (fun x => 𝓕⁻ q x * f x) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (2 ^ (|s| / 2) * ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖q ζ‖) ^ (2 : ℝ) *
          SchwartzHs.hsENormSq s f) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (hsENormSqFn_mul_le hs hq hqa f) (by norm_num)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num

/-! ### Schwartz multipliers -/

/-- A Schwartz function has finite weighted `L¹` norm `∫ (1 + |ζ|²)^{a/2} |g(ζ)| dζ` for every
`a ≥ 0`. -/
theorem integrable_weight_mul_schwartz {a : ℝ} (ha : 0 ≤ a) (g : 𝓢(V, ℂ)) :
    Integrable fun ζ => (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖g ζ‖ := by
  set n : ℕ := ⌈a / 2⌉₊ with hn
  have hmaj : Integrable fun ζ : V => (2 : ℝ) ^ n * (‖ζ‖ ^ 0 * ‖g ζ‖ + ‖ζ‖ ^ (2 * n) * ‖g ζ‖) :=
    ((g.integrable_pow_mul volume 0).add (g.integrable_pow_mul volume (2 * n))).const_mul _
  refine hmaj.mono' ?_ (Filter.Eventually.of_forall fun ζ => ?_)
  · exact ((((continuous_const.add (continuous_norm.pow 2)).rpow_const
      (fun ζ => Or.inr (by linarith))).mul g.continuous.norm)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    have ht : 0 ≤ ‖ζ‖ ^ 2 := by positivity
    have h1 : (1 + ‖ζ‖ ^ 2) ^ (a / 2) ≤ (1 + ‖ζ‖ ^ 2) ^ (n : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
    rw [Real.rpow_natCast] at h1
    have h2 : (1 + ‖ζ‖ ^ 2) ^ n ≤ 2 ^ n * (1 + (‖ζ‖ ^ 2) ^ n) := by
      rcases le_total (‖ζ‖ ^ 2) 1 with h | h
      · calc (1 + ‖ζ‖ ^ 2) ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
          _ ≤ 2 ^ n * (1 + (‖ζ‖ ^ 2) ^ n) :=
            le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ht n])
      · calc (1 + ‖ζ‖ ^ 2) ^ n ≤ (2 * ‖ζ‖ ^ 2) ^ n :=
            pow_le_pow_left₀ (by positivity) (by linarith) n
          _ = 2 ^ n * (‖ζ‖ ^ 2) ^ n := mul_pow _ _ _
          _ ≤ 2 ^ n * (1 + (‖ζ‖ ^ 2) ^ n) := by gcongr; linarith
    calc (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖g ζ‖
        ≤ (2 ^ n * (1 + (‖ζ‖ ^ 2) ^ n)) * ‖g ζ‖ :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _)
      _ = 2 ^ n * (‖ζ‖ ^ 0 * ‖g ζ‖ + ‖ζ‖ ^ (2 * n) * ‖g ζ‖) := by rw [pow_mul]; ring

/-- A Schwartz function is the inverse Fourier transform of its (Schwartz) Fourier transform. -/
theorem schwartz_eq_fourierInv_fourier (φ : 𝓢(V, ℂ)) :
    (φ : V → ℂ) = 𝓕⁻ (𝓕 (φ : V → ℂ)) := by
  rw [← fourier_coe, ← fourierInv_coe, FourierPair.fourierInv_fourier_eq]

/-- **Multiplication by a Schwartz function is bounded on every `Hˢ`** (Schwartz level): for
`φ ∈ 𝓢`, `s ∈ ℝ` and every Schwartz `f`,
`‖φ f‖_{Hˢ} ≤ 2^{|s|/2} (∫ (1 + |ζ|²)^{|s|/2} |𝓕φ(ζ)| dζ) ‖f‖_{Hˢ}`. -/
theorem hsENormFn_mul_le_of_schwartz (φ : 𝓢(V, ℂ)) (s : ℝ) (f : 𝓢(V, ℂ)) :
    hsENormFn s (fun x => φ x * f x) ≤
      ENNReal.ofReal (2 ^ (|s| / 2) * ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ (|s| / 2) * ‖𝓕 (φ : V → ℂ) ζ‖) *
        SchwartzHs.hsENorm s f := by
  have hφ : (fun x => φ x * f x) = fun x => 𝓕⁻ (𝓕 (φ : V → ℂ)) x * f x := by
    rw [← schwartz_eq_fourierInv_fourier]
  rw [hφ]
  exact hsENormFn_mul_le le_rfl (𝓕 φ).integrable (integrable_weight_mul_schwartz (abs_nonneg s) (𝓕 φ)) f

end HsMultiplication
