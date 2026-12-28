import PDE.Background.HarmonicAnalysis.FourierL2Integrable
import PDE.FunctionSpaces.SobolevSpace.SchwartzHsNorm
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Fourier-side Sobolev spaces `Hˢ(V)` of `L²` functions and the Sobolev embedding

For `f ∈ L²(V)` on a finite-dimensional real inner product space `V` (e.g. `ℝⁿ`) and `s : ℝ`,
the `Hˢ` norm is defined through the `L²` Fourier transform (Plancherel,
`MeasureTheory.Lp.fourierTransformₗᵢ`, Mathlib's normalisation `𝓕f(ξ) = ∫ e^{−2πi⟨x,ξ⟩} f(x) dx`):

* `hsENormSq s f = ∫ (1 + |ξ|²)ˢ |𝓕f(ξ)|² dξ`, `hsENorm s f = (hsENormSq s f)^{1/2}` (in `ℝ≥0∞`);
* `MemHs s f` (`f ∈ Hˢ`) means `hsENormSq s f < ∞`.

This is the definition `Hˢ(ℝⁿ) = {f ∈ L² : ‖f‖_{Hˢ} < ∞}` used in the PDE sources.

## Main results

* `hsENormSq_zero`: `‖f‖_{H⁰} = ‖f‖_{L²}` (Plancherel); `hsENormSq_toLp`: on Schwartz functions the
  norm agrees with `SchwartzHs.hsENormSq`.
* `hsENorm_interpolate`: `‖f‖_{H^{θs₁+(1−θ)s₂}} ≤ ‖f‖_{H^{s₁}}^θ ‖f‖_{H^{s₂}}^{1−θ}`.
* **Sobolev embedding** for `s > n/2` (`(finrank ℝ V : ℝ) < 2 * s`):
  `lintegral_enorm_fourierFn_le` (`‖𝓕f‖_{L¹} ≤ C_{n,s} ‖f‖_{Hˢ}` by Cauchy–Schwarz with
  `C_{n,s} = (∫ (1+|ξ|²)^{−s} dξ)^{1/2} < ∞`, `embeddingConst_lt_top`),
  `integrable_fourierFn`, and `exists_continuous_rep`: `f` has a representative `g` which is
  continuous, tends to `0` at infinity, and satisfies `‖g(x)‖ ≤ C_{n,s} ‖f‖_{Hˢ}` for all `x`
  (`Hˢ ⊂ C₀ ∩ L^∞`, `‖f‖_{L^∞} ≤ C ‖f‖_{Hˢ}`).
* `exists_smooth_rep`: if `f ∈ Hˢ` for every `s`, then `f` has a `C^∞` representative.

The pointwise information is obtained from the Fourier-side information through
`FourierL2.ae_eq_fourierInv_fourier` (the `L²` inverse transform of an integrable function is the
Fourier integral), the Riemann–Lebesgue lemma and `Real.contDiff_fourier`.
-/

open MeasureTheory ENNReal FourierTransform Filter Topology SchwartzMap
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace FourierSobolevL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The `L²` Fourier transform of `f ∈ L²(V)`, as a function `V → ℂ`. -/
abbrev fourierFn (f : Lp ℂ 2 (volume : Measure V)) : V → ℂ :=
  (𝓕 f : Lp ℂ 2 (volume : Measure V))

/-- `‖f‖²_{Hˢ} = ∫ (1 + |ξ|²)ˢ |𝓕f(ξ)|² dξ` for `f ∈ L²(V)`. -/
def hsENormSq (s : ℝ) (f : Lp ℂ 2 (volume : Measure V)) : ℝ≥0∞ :=
  ∫⁻ ξ, SchwartzHs.weight s ξ * ‖fourierFn f ξ‖ₑ ^ (2 : ℝ)

/-- `‖f‖_{Hˢ} = (∫ (1 + |ξ|²)ˢ |𝓕f(ξ)|² dξ)^{1/2}` for `f ∈ L²(V)`. -/
def hsENorm (s : ℝ) (f : Lp ℂ 2 (volume : Measure V)) : ℝ≥0∞ := hsENormSq s f ^ (1 / 2 : ℝ)

/-- `f ∈ Hˢ(V)`: `f ∈ L²` with `‖f‖_{Hˢ} < ∞`. -/
def MemHs (s : ℝ) (f : Lp ℂ 2 (volume : Measure V)) : Prop := hsENormSq s f < ⊤

theorem hsENorm_lt_top {s : ℝ} {f : Lp ℂ 2 (volume : Measure V)} (hf : MemHs s f) :
    hsENorm s f < ⊤ :=
  ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf.ne

/-! ### Measurability -/

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem measurable_weight [OpensMeasurableSpace V] (s : ℝ) :
    Measurable (fun ξ : V ↦ SchwartzHs.weight s ξ) := by
  unfold SchwartzHs.weight
  exact (ENNReal.measurable_ofReal.comp (by fun_prop)).pow_const s

theorem aemeasurable_fourierFn (f : Lp ℂ 2 (volume : Measure V)) :
    AEMeasurable (fourierFn f) :=
  (Lp.memLp _).aestronglyMeasurable.aemeasurable

theorem aemeasurable_integrand (s : ℝ) (f : Lp ℂ 2 (volume : Measure V)) :
    AEMeasurable (fun ξ ↦ SchwartzHs.weight s ξ * ‖fourierFn f ξ‖ₑ ^ (2 : ℝ)) :=
  (measurable_weight s).aemeasurable.mul ((aemeasurable_fourierFn f).eNorm.pow_const _)

/-! ### `H⁰ = L²` and the Schwartz case -/

/-- `‖f‖²_{H⁰} = ‖f‖²_{L²}` (Plancherel). -/
theorem hsENormSq_zero (f : Lp ℂ 2 (volume : Measure V)) : hsENormSq 0 f = ‖f‖ₑ ^ (2 : ℝ) := by
  have h1 : hsENormSq 0 f = ∫⁻ ξ, ‖fourierFn f ξ‖ₑ ^ (2 : ℝ) := by
    unfold hsENormSq SchwartzHs.weight
    simp only [ENNReal.rpow_zero, one_mul]
  have h2 : ‖(𝓕 f : Lp ℂ 2 (volume : Measure V))‖ₑ =
      (∫⁻ ξ, ‖fourierFn f ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (by fun_prop)]
    simp only [ENNReal.toReal_ofNat, fourierFn]
  have h3 : ‖(𝓕 f : Lp ℂ 2 (volume : Measure V))‖ₑ = ‖f‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]
  rw [h1, ← h3, h2, ← ENNReal.rpow_mul]
  norm_num

/-- `‖f‖_{H⁰} = ‖f‖_{L²}`. -/
theorem hsENorm_zero (f : Lp ℂ 2 (volume : Measure V)) : hsENorm 0 f = ‖f‖ₑ := by
  rw [hsENorm, hsENormSq_zero, ← ENNReal.rpow_mul]
  norm_num

/-- Every `L²` function is in `H⁰`. -/
theorem memHs_zero (f : Lp ℂ 2 (volume : Measure V)) : MemHs 0 f := by
  rw [MemHs, hsENormSq_zero]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (eNorm_ne_top)

/-- On Schwartz functions the `L²`-based `Hˢ` norm is the Schwartz `Hˢ` norm. -/
theorem hsENormSq_toLp (s : ℝ) (u : 𝓢(V, ℂ)) :
    hsENormSq s (u.toLp 2) = SchwartzHs.hsENormSq s u := by
  unfold hsENormSq SchwartzHs.hsENormSq
  refine lintegral_congr_ae ?_
  have h : fourierFn (u.toLp 2) =ᵐ[volume] fun ξ ↦ fourierTransformCLM ℂ u ξ := by
    have h1 : (𝓕 (u.toLp 2) : Lp ℂ 2 (volume : Measure V)) = (𝓕 u).toLp 2 :=
      SchwartzMap.toLp_fourier_eq u
    have h2 := ((𝓕 u : 𝓢(V, ℂ)).coeFn_toLp two_ne_zero (volume : Measure V))
    rw [fourierFn, h1]
    exact h2
  filter_upwards [h] with ξ hξ
  rw [hξ]

/-- Schwartz functions belong to every `Hˢ`. -/
theorem memHs_toLp (s : ℝ) (u : 𝓢(V, ℂ)) : MemHs s (u.toLp 2) := by
  rw [MemHs, hsENormSq_toLp]
  unfold SchwartzHs.hsENormSq
  set g : 𝓢(V, ℂ) := fourierTransformCLM ℂ u with hg
  have hw : Function.HasTemperateGrowth (fun ξ : V ↦ (1 + ‖ξ‖ ^ 2) ^ s) :=
    Function.hasTemperateGrowth_one_add_norm_sq_rpow V s
  set C : ℝ := (SchwartzMap.seminorm ℂ 0 0) g with hC
  have hS : Integrable (fun ξ : V ↦ ‖(smulLeftCLM ℂ (fun ξ : V ↦ (1 + ‖ξ‖ ^ 2) ^ s) g) ξ‖) :=
    (smulLeftCLM ℂ (fun ξ : V ↦ (1 + ‖ξ‖ ^ 2) ^ s) g).integrable.norm
  have hint : Integrable (fun ξ : V ↦ (1 + ‖ξ‖ ^ 2) ^ s * ‖g ξ‖ ^ 2) := by
    refine (hS.const_mul C).mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
    · exact (hw.1.continuous.mul (g.continuous.norm.pow 2)).aestronglyMeasurable
    · have h1 : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ s := by positivity
      have h2 : ‖g ξ‖ ≤ C := g.norm_le_seminorm ℂ ξ
      rw [smulLeftCLM_apply_apply hw, norm_smul]
      simp only [Real.norm_eq_abs]
      rw [abs_of_nonneg h1, abs_of_nonneg (mul_nonneg h1 (by positivity))]
      calc (1 + ‖ξ‖ ^ 2) ^ s * ‖g ξ‖ ^ 2 = ((1 + ‖ξ‖ ^ 2) ^ s * ‖g ξ‖) * ‖g ξ‖ := by ring
        _ ≤ ((1 + ‖ξ‖ ^ 2) ^ s * ‖g ξ‖) * C := by gcongr
        _ = C * ((1 + ‖ξ‖ ^ 2) ^ s * ‖g ξ‖) := by ring
  have hae : (fun ξ : V ↦ SchwartzHs.weight s ξ * ‖g ξ‖ₑ ^ (2 : ℝ)) =
      fun ξ ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * ‖g ξ‖ ^ 2) := by
    funext ξ
    unfold SchwartzHs.weight
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
      ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  rw [hae, ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ξ ↦ by positivity)]
  exact ENNReal.ofReal_lt_top

/-! ### Interpolation -/

/-- **Interpolation of `Hˢ` norms**: for `0 < θ < 1`,
`‖f‖_{H^{θ s₁ + (1−θ) s₂}} ≤ ‖f‖_{H^{s₁}}^θ ‖f‖_{H^{s₂}}^{1−θ}`. -/
theorem hsENorm_interpolate (f : Lp ℂ 2 (volume : Measure V)) {θ s₁ s₂ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) :
    hsENorm (θ * s₁ + (1 - θ) * s₂) f ≤ hsENorm s₁ f ^ θ * hsENorm s₂ f ^ (1 - θ) := by
  have hsq : hsENormSq (θ * s₁ + (1 - θ) * s₂) f ≤
      hsENormSq s₁ f ^ θ * hsENormSq s₂ f ^ (1 - θ) := by
    unfold hsENormSq
    simp_rw [SchwartzHs.weight_mul_interpolate s₁ s₂ θ hθ0.le hθ1.le]
    exact Inequalities.lintegral_rpow_mul_rpow_le (aemeasurable_integrand s₁ f)
      (aemeasurable_integrand s₂ f) hθ0 hθ1
  unfold hsENorm
  calc hsENormSq (θ * s₁ + (1 - θ) * s₂) f ^ (1 / 2 : ℝ)
      ≤ (hsENormSq s₁ f ^ θ * hsENormSq s₂ f ^ (1 - θ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq (by norm_num)
    _ = (hsENormSq s₁ f ^ (1 / 2 : ℝ)) ^ θ * (hsENormSq s₂ f ^ (1 / 2 : ℝ)) ^ (1 - θ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          mul_comm θ, mul_comm (1 - θ), ENNReal.rpow_mul, ENNReal.rpow_mul]

/-! ### The Sobolev embedding `Hˢ ⊂ C₀ ∩ L^∞`, `s > n/2` -/

/-- The Sobolev embedding constant `C_{n,s} = (∫ (1 + |ξ|²)^{−s} dξ)^{1/2}`. -/
def embeddingConst (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (s : ℝ) : ℝ≥0∞ :=
  (∫⁻ ξ : V, SchwartzHs.weight (-s) ξ) ^ (1 / 2 : ℝ)

/-- `∫ (1 + |ξ|²)^{−s} dξ < ∞` for `s > n/2`. -/
theorem lintegral_weight_neg_lt_top {s : ℝ} (hs : (Module.finrank ℝ V : ℝ) < 2 * s) :
    ∫⁻ ξ : V, SchwartzHs.weight (-s) ξ < ⊤ := by
  have hint := integrable_rpow_neg_one_add_norm_sq (E := V) (μ := volume) hs
  have heq : (fun ξ : V ↦ SchwartzHs.weight (-s) ξ) =
      fun ξ ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (-(2 * s) / 2)) := by
    funext ξ
    unfold SchwartzHs.weight
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), show -(2 * s) / 2 = -s by ring]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ξ ↦ by positivity)]
  exact ENNReal.ofReal_lt_top

theorem embeddingConst_lt_top {s : ℝ} (hs : (Module.finrank ℝ V : ℝ) < 2 * s) :
    embeddingConst V s < ⊤ :=
  ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lintegral_weight_neg_lt_top hs).ne

lemma two_holderConjugate_two : (2 : ℝ).HolderConjugate 2 := by
  rw [Real.holderConjugate_iff]
  norm_num

/-- **Cauchy–Schwarz on the Fourier side**:
`∫ |F| ≤ (∫ (1+|ξ|²)^{−s})^{1/2} (∫ (1+|ξ|²)^s |F|²)^{1/2}` for measurable `F`. -/
theorem lintegral_enorm_le (s : ℝ) {F : V → ℂ} (hF : AEMeasurable F) :
    ∫⁻ ξ, ‖F ξ‖ₑ ≤
      embeddingConst V s * (∫⁻ ξ, SchwartzHs.weight s ξ * ‖F ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  set a : V → ℝ≥0∞ := fun ξ ↦ SchwartzHs.weight (-s) ξ ^ (1 / 2 : ℝ) with ha
  set b : V → ℝ≥0∞ := fun ξ ↦ SchwartzHs.weight s ξ ^ (1 / 2 : ℝ) * ‖F ξ‖ₑ with hb
  have hab : ∀ ξ, ‖F ξ‖ₑ = (a * b) ξ := by
    intro ξ
    have hb0 : ENNReal.ofReal (1 + ‖ξ‖ ^ 2) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hbT : ENNReal.ofReal (1 + ‖ξ‖ ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    simp only [Pi.mul_apply, ha, hb]
    rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    unfold SchwartzHs.weight
    rw [← ENNReal.rpow_add _ _ hb0 hbT, neg_add_cancel, ENNReal.rpow_zero, ENNReal.one_rpow,
      one_mul]
  have haM : AEMeasurable a := ((measurable_weight (-s)).pow_const _).aemeasurable
  have hbM : AEMeasurable b :=
    ((measurable_weight s).pow_const _).aemeasurable.mul hF.eNorm
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume two_holderConjugate_two haM hbM
  have ha2 : ∀ ξ, a ξ ^ (2 : ℝ) = SchwartzHs.weight (-s) ξ := by
    intro ξ
    simp only [ha]
    rw [← ENNReal.rpow_mul]
    norm_num
  have hb2 : ∀ ξ, b ξ ^ (2 : ℝ) = SchwartzHs.weight s ξ * ‖F ξ‖ₑ ^ (2 : ℝ) := by
    intro ξ
    simp only [hb]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  have h' : ∫⁻ ξ, (a * b) ξ ≤ (∫⁻ ξ : V, SchwartzHs.weight (-s) ξ) ^ (1 / 2 : ℝ) *
      (∫⁻ ξ, SchwartzHs.weight s ξ * ‖F ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    simp_rw [ha2, hb2] at h
    exact h
  rw [lintegral_congr hab]
  exact h'

/-- `‖𝓕⁻ F x‖ₑ ≤ ∫ ‖F‖` for integrable `F`. -/
theorem enorm_fourierInv_le {F : V → ℂ} (hF : Integrable F) (x : V) :
    ‖𝓕⁻ F x‖ₑ ≤ ∫⁻ ξ, ‖F ξ‖ₑ := by
  rw [← ofReal_norm, ← ofReal_integral_norm_eq_lintegral_eNorm hF]
  exact ENNReal.ofReal_le_ofReal (FourierL2.norm_fourierInv_le F x)

/-- `‖𝓕f‖_{L¹} ≤ C_{n,s} ‖f‖_{Hˢ}`. -/
theorem lintegral_enorm_fourierFn_le (s : ℝ) (f : Lp ℂ 2 (volume : Measure V)) :
    ∫⁻ ξ, ‖fourierFn f ξ‖ₑ ≤ embeddingConst V s * hsENorm s f :=
  lintegral_enorm_le s (aemeasurable_fourierFn f)

/-- For `f ∈ Hˢ`, `s > n/2`, the Fourier transform `𝓕f` is integrable. -/
theorem integrable_fourierFn {s : ℝ} (hs : (Module.finrank ℝ V : ℝ) < 2 * s)
    {f : Lp ℂ 2 (volume : Measure V)} (hf : MemHs s f) : Integrable (fourierFn f) := by
  refine ⟨(Lp.memLp _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  exact (lintegral_enorm_fourierFn_le s f).trans_lt
    (ENNReal.mul_lt_top (embeddingConst_lt_top hs) (hsENorm_lt_top hf))

/-- **Sobolev embedding `Hˢ(V) ⊂ C₀(V) ∩ L^∞(V)` for `s > n/2`**: an `f ∈ Hˢ` has a representative
`g` which is continuous, tends to `0` at infinity, and is bounded by `C_{n,s} ‖f‖_{Hˢ}`. The
representative is the Fourier integral `𝓕⁻(𝓕f)`. -/
theorem exists_continuous_rep {s : ℝ} (hs : (Module.finrank ℝ V : ℝ) < 2 * s)
    {f : Lp ℂ 2 (volume : Measure V)} (hf : MemHs s f) :
    ∃ g : V → ℂ, Continuous g ∧ Tendsto g (cocompact V) (𝓝 0) ∧
      (∀ x, ‖g x‖ₑ ≤ embeddingConst V s * hsENorm s f) ∧ (f : V → ℂ) =ᵐ[volume] g := by
  have hF := integrable_fourierFn hs hf
  refine ⟨𝓕⁻ (fourierFn f), FourierL2.continuous_fourierInv_of_integrable hF, ?_,
    fun x ↦ (enorm_fourierInv_le hF x).trans (lintegral_enorm_fourierFn_le s f),
    FourierL2.ae_eq_fourierInv_fourier f hF⟩
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact tendsto_integral_exp_inner_smul_cocompact _

/-- The bound of `exists_continuous_rep` in real numbers: `‖g x‖ ≤ C_{n,s} ‖f‖_{Hˢ}`. -/
theorem norm_le_of_enorm_le {s : ℝ} (hs : (Module.finrank ℝ V : ℝ) < 2 * s)
    {f : Lp ℂ 2 (volume : Measure V)} (hf : MemHs s f) {z : ℂ}
    (hz : ‖z‖ₑ ≤ embeddingConst V s * hsENorm s f) :
    ‖z‖ ≤ (embeddingConst V s).toReal * (hsENorm s f).toReal := by
  rw [← ENNReal.toReal_mul, ← toReal_eNorm]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (embeddingConst_lt_top hs).ne
    (hsENorm_lt_top hf).ne) hz

/-! ### `⋂ₛ Hˢ ⊂ C^∞` -/

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `‖ξ‖^k ≤ (1 + ‖ξ‖²)^{k/2}` in `ℝ≥0∞`. -/
theorem enorm_pow_le_weight (k : ℕ) (ξ : V) :
    ‖ξ‖ₑ ^ (k : ℝ) ≤ SchwartzHs.weight ((k : ℝ) / 2) ξ := by
  have h1 : ‖ξ‖ₑ ≤ SchwartzHs.weight (1 / 2 : ℝ) ξ := by
    unfold SchwartzHs.weight
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (by positivity),
      ← Real.sqrt_eq_rpow]
    exact ENNReal.ofReal_le_ofReal ((Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by nlinarith))
  calc ‖ξ‖ₑ ^ (k : ℝ) ≤ SchwartzHs.weight (1 / 2 : ℝ) ξ ^ (k : ℝ) :=
        ENNReal.rpow_le_rpow h1 (by positivity)
    _ = SchwartzHs.weight ((k : ℝ) / 2) ξ := by
        unfold SchwartzHs.weight
        rw [← ENNReal.rpow_mul]
        congr 1
        ring

/-- If `f ∈ Hˢ` for all `s`, every moment `‖ξ‖^k |𝓕f(ξ)|` is integrable. -/
theorem integrable_pow_mul_fourierFn {f : Lp ℂ 2 (volume : Measure V)} (hf : ∀ s, MemHs s f)
    (k : ℕ) : Integrable (fun ξ ↦ ‖ξ‖ ^ k * ‖fourierFn f ξ‖) := by
  set s : ℝ := (k : ℝ) + Module.finrank ℝ V + 1 with hs_def
  have hs : (Module.finrank ℝ V : ℝ) < 2 * (s - k) := by rw [hs_def]; linarith
  set F := fourierFn f with hFdef
  set a : V → ℝ≥0∞ := fun ξ ↦ ‖ξ‖ₑ ^ (k : ℝ) * SchwartzHs.weight (-s) ξ ^ (1 / 2 : ℝ) with ha
  set b : V → ℝ≥0∞ := fun ξ ↦ SchwartzHs.weight s ξ ^ (1 / 2 : ℝ) * ‖F ξ‖ₑ with hb
  have hab : ∀ ξ, ‖ξ‖ₑ ^ (k : ℝ) * ‖F ξ‖ₑ = (a * b) ξ := by
    intro ξ
    have hb0 : ENNReal.ofReal (1 + ‖ξ‖ ^ 2) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hbT : ENNReal.ofReal (1 + ‖ξ‖ ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    simp only [Pi.mul_apply, ha, hb]
    have : SchwartzHs.weight (-s) ξ ^ (1 / 2 : ℝ) * SchwartzHs.weight s ξ ^ (1 / 2 : ℝ) = 1 := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      unfold SchwartzHs.weight
      rw [← ENNReal.rpow_add _ _ hb0 hbT, neg_add_cancel, ENNReal.rpow_zero, ENNReal.one_rpow]
    calc ‖ξ‖ₑ ^ (k : ℝ) * ‖F ξ‖ₑ
        = ‖ξ‖ₑ ^ (k : ℝ) * (SchwartzHs.weight (-s) ξ ^ (1 / 2 : ℝ) *
            SchwartzHs.weight s ξ ^ (1 / 2 : ℝ)) * ‖F ξ‖ₑ := by rw [this, mul_one]
      _ = _ := by ring
  have haM : AEMeasurable a :=
    ((measurable_eNorm.comp measurable_id).pow_const _).aemeasurable.mul
      ((measurable_weight (-s)).pow_const _).aemeasurable
  have hbM : AEMeasurable b :=
    ((measurable_weight s).pow_const _).aemeasurable.mul (aemeasurable_fourierFn f).eNorm
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume two_holderConjugate_two haM hbM
  have ha2 : ∀ ξ, a ξ ^ (2 : ℝ) ≤ SchwartzHs.weight ((k : ℝ) - s) ξ := by
    intro ξ
    have hb0 : ENNReal.ofReal (1 + ‖ξ‖ ^ 2) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hbT : ENNReal.ofReal (1 + ‖ξ‖ ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    simp only [ha]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    calc (‖ξ‖ₑ ^ ((k : ℝ) * 2)) * SchwartzHs.weight (-s) ξ
        ≤ SchwartzHs.weight (k : ℝ) ξ * SchwartzHs.weight (-s) ξ := by
          gcongr
          have := enorm_pow_le_weight (2 * k) ξ
          rw [show ((2 * k : ℕ) : ℝ) = (k : ℝ) * 2 by push_cast; ring,
            show (k : ℝ) * 2 / 2 = k by ring] at this
          exact this
      _ = SchwartzHs.weight ((k : ℝ) - s) ξ := by
          unfold SchwartzHs.weight
          rw [← ENNReal.rpow_add _ _ hb0 hbT, sub_eq_add_neg]
  have hb2 : ∀ ξ, b ξ ^ (2 : ℝ) = SchwartzHs.weight s ξ * ‖F ξ‖ₑ ^ (2 : ℝ) := by
    intro ξ
    simp only [hb]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  have hfin : ∫⁻ ξ, ‖ξ‖ₑ ^ (k : ℝ) * ‖F ξ‖ₑ < ⊤ := by
    rw [lintegral_congr hab]
    refine h.trans_lt (ENNReal.mul_lt_top ?_ ?_)
    · refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
      refine ((lintegral_mono ha2).trans_lt ?_).ne
      have := lintegral_weight_neg_lt_top (V := V) (s := s - k) hs
      rw [show -(s - (k : ℝ)) = (k : ℝ) - s by ring] at this
      exact this
    · simp_rw [hb2]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hf s).ne
  refine ⟨?_, ?_⟩
  · exact ((continuous_norm.pow k).aestronglyMeasurable).mul (aemeasurable_fourierFn f).norm.aestronglyMeasurable
  · rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_eq_of_lt ?_ hfin
    refine lintegral_congr fun ξ ↦ ?_
    rw [eNorm_mul, eNorm_pow, eNorm_norm, eNorm_norm, ← ENNReal.rpow_natCast]

/-- **`⋂ₛ Hˢ(V) ⊂ C^∞(V)`**: if `f ∈ Hˢ` for every `s ∈ ℝ`, then `f` has a `C^∞` representative
(the Fourier integral `𝓕⁻(𝓕f)`). -/
theorem exists_smooth_rep {f : Lp ℂ 2 (volume : Measure V)} (hf : ∀ s, MemHs s f) :
    ∃ g : V → ℂ, ContDiff ℝ ∞ g ∧ (f : V → ℂ) =ᵐ[volume] g := by
  have hF : Integrable (fourierFn f) := by
    have h0 := integrable_pow_mul_fourierFn hf 0
    simp only [pow_zero, one_mul] at h0
    exact (integrable_norm_iff (aemeasurable_fourierFn f).aestronglyMeasurable).mp h0
  refine ⟨𝓕⁻ (fourierFn f), ?_, FourierL2.ae_eq_fourierInv_fourier f hF⟩
  rw [Real.fourierInv_eq_fourier_comp_neg]
  refine Real.contDiff_fourier (N := ⊤) fun k _ ↦ ?_
  have := (integrable_pow_mul_fourierFn hf k).comp_neg
  simpa only [norm_neg] using this

/-- `‖f‖_{L^∞} ≤ C_{n,s} ‖f‖_{Hˢ}` for `f ∈ Hˢ`, `s > n/2` (essential supremum norm). -/
theorem eLpNorm_top_le {s : ℝ} (hs : (Module.finrank ℝ V : ℝ) < 2 * s)
    {f : Lp ℂ 2 (volume : Measure V)} (hf : MemHs s f) :
    eLpNorm (f : V → ℂ) ∞ volume ≤ embeddingConst V s * hsENorm s f := by
  obtain ⟨g, -, -, hg, hfg⟩ := exists_continuous_rep hs hf
  rw [eLpNorm_exponent_top (by fun_prop)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [hfg] with x hx
  rw [hx]
  exact hg x

/-- The Schwartz case of the embedding: `‖u(x)‖ ≤ C_{n,s} ‖u‖_{Hˢ}` for every `x`, with the
Schwartz `Hˢ` norm `SchwartzHs.hsENorm`. -/
theorem schwartz_enorm_le {s : ℝ} (hs : (Module.finrank ℝ V : ℝ) < 2 * s) (u : 𝓢(V, ℂ))
    (x : V) : ‖u x‖ₑ ≤ embeddingConst V s * SchwartzHs.hsENorm s u := by
  obtain ⟨g, hgc, -, hg, hfg⟩ := exists_continuous_rep hs (memHs_toLp s u)
  have h1 : (u : V → ℂ) =ᵐ[volume] g := (u.coeFn_toLp two_ne_zero volume).symm.trans hfg
  have h2 : (u : V → ℂ) = g := (u.continuous.ae_eq_iff_eq volume hgc).mp h1
  rw [h2]
  have := hg x
  rwa [hsENorm, hsENormSq_toLp] at this

end FourierSobolevL2

end
