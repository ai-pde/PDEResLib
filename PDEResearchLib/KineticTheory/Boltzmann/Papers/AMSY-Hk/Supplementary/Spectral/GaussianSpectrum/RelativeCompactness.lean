import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.Viscosity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.GaussianSpectrum.Dissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.CutoffIdentity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.Dissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.GrazingDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedMacroProjection

/-!
# Relative compactness of `K_{δ,ε}`: velocity compactness and AMSY Lemma 4.1

AMSY §4.1 twice concludes compactness from Theorem 4.1. For Corollary 4.1: if `hₙ` and `Λ hₙ`
are bounded in `L²_v`, then `‖⟨v⟩^{γ/2} hₙ‖_{H^s}` is bounded, "thus `{hₙ}` is compact in `L²_v`";
for Lemma 4.1 the same on `L²_{x,v}` together with Bouchut's averaging lemma for the `x`-regularity.

**Velocity compactness** (`tendsto_of_tendsto_inner_of_lintegral_le`). The premise `HΛ` of part
PA controls `‖g‖² + ∫ |ξ|^{2s} |ĝ|²` but not the weight `⟨v⟩^{γ/2}` of Theorem 4.1; the weight comes
from the weighted spectral gap of `L(µ)` on its form domain, `∫ ⟨v⟩^{γ+2s} |g|² ≤ C (‖T g‖² + ‖g‖²)`
(`exists_lintegral_bracket_rpow_le`, `Spectral/DMS/CutoffStability`), which needs `γ + 2s > 0`
(AMSY: `γ > 0`). With both bounds, a weakly convergent sequence converges in norm: the tails
`|v| > ρ` are small by the weight, the high frequencies `|ξ| > R` by `∫ |ξ|^{2s} |ĝ|²`, and the
low-pass part `(P_R g)(v) = ⟪k_v, ĝ⟫` converges pointwise and boundedly (dominated convergence on
the ball). No Rellich theorem on bounded domains is needed.

**The form version of Theorem 4.1** (`formCoercive_of_dissipative`): from `HΛ` on `D(L(µ))` to the
form domain `D(T)`, by the core property of `D(T†T)` and Fatou's lemma; Lemma 4.1 needs it on the
weak mode realizations, whose domains lie in `D(T)` only.

## Main results

* `lowPass`, `lowPass_ae_eq`, `enorm_sub_lowPass_sq_le`: the low-pass filter;
* `tendsto_of_tendsto_inner_of_lintegral_le`: compactness in velocity;
* `formCoercive_of_dissipative`: `HΛ` on the form domain.

The form identity `-re ⟪-Λ g, g⟫ = ‖T g‖² + re ⟪K g, g⟫` is PA's
`neg_re_inner_gaussianDissipativePart` (`Dissipation`).
-/

open Filter Topology MeasureTheory Set PDEResLib Metric C0Semigroup
open scoped InnerProductSpace ENNReal NNReal FourierTransform ComplexConjugate
  PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open KineticTheory.AveragingLemma

section LowPass

variable {d : ℕ}

/-- The indicator of the closed ball of radius `R`, as a complex function. -/
def ballIndicator (R : ℝ) (v : Vel d) : ℂ := (closedBall (0 : Vel d) R).indicator 1 v

/-- `ballIndicator (d := d) R` is measurable. -/
theorem measurable_ballIndicator (R : ℝ) : Measurable (ballIndicator (d := d) R) :=
  measurable_one.indicator measurableSet_closedBall

/-- The norm of `ballIndicator R v` is bounded above by `1`. -/
theorem norm_ballIndicator_le (R : ℝ) (v : Vel d) : ‖ballIndicator R v‖ ≤ 1 := by
  unfold ballIndicator
  by_cases h : v ∈ closedBall (0 : Vel d) R <;> simp [Set.indicator, h]

/-- Multiplication by the indicator of `closedBall 0 R`. -/
def ballCutoff (R : ℝ) : GaussianVelocitySpace d →L[ℂ] GaussianVelocitySpace d :=
  C0Semigroup.mulL2 (ballIndicator R) (measurable_ballIndicator R).aestronglyMeasurable 1
    (norm_ballIndicator_le R)

/-- `‖ballCutoff R x‖ₑ ^ 2` is the integral `∫⁻ v, (closedBall (0 : Vel d) R).indicator (fun v =>
‖x v‖ₑ ^ 2) v`. -/
theorem enorm_ballCutoff_sq (R : ℝ) (x : GaussianVelocitySpace d) :
    ‖ballCutoff R x‖ₑ ^ 2 = ∫⁻ v, (closedBall (0 : Vel d) R).indicator (fun v => ‖x v‖ₑ ^ 2) v := by
  rw [← lintegral_enorm_sq_eq_enorm_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [C0Semigroup.coeFn_mulL2 (ballIndicator (d := d) R)
    (measurable_ballIndicator R).aestronglyMeasurable 1 (norm_ballIndicator_le R) x] with v hv
  change ‖(ballCutoff R x : Vel d → ℂ) v‖ₑ ^ 2 = _
  rw [show (ballCutoff R x : Vel d → ℂ) v = ballIndicator R v * x v from hv]
  unfold ballIndicator
  by_cases h : v ∈ closedBall (0 : Vel d) R <;> simp [Set.indicator, h]

/-- `‖x - ballCutoff R x‖ₑ ^ 2` is the integral `∫⁻ v, (closedBall (0 : Vel d) R)ᶜ.indicator (fun
v => ‖x v‖ₑ ^ 2) v`. -/
theorem enorm_sub_ballCutoff_sq (R : ℝ) (x : GaussianVelocitySpace d) :
    ‖x - ballCutoff R x‖ₑ ^ 2 =
      ∫⁻ v, (closedBall (0 : Vel d) R)ᶜ.indicator (fun v => ‖x v‖ₑ ^ 2) v := by
  rw [← lintegral_enorm_sq_eq_enorm_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [C0Semigroup.coeFn_mulL2 (ballIndicator (d := d) R)
    (measurable_ballIndicator R).aestronglyMeasurable 1 (norm_ballIndicator_le R) x,
    Lp.coeFn_sub x (ballCutoff R x)] with v hv hs
  rw [hs, Pi.sub_apply, show (ballCutoff R x : Vel d → ℂ) v = ballIndicator R v * x v from hv]
  unfold ballIndicator
  by_cases h : v ∈ closedBall (0 : Vel d) R <;> simp [Set.indicator, h]

/-- The tails `∫_{|v| > R} |x|²` of an `L²` function tend to `0`. -/
theorem tendsto_lintegral_compl_closedBall (x : GaussianVelocitySpace d) :
    Tendsto (fun R : ℕ => ∫⁻ v, (closedBall (0 : Vel d) R)ᶜ.indicator
      (fun v => ‖x v‖ₑ ^ 2) v) atTop (𝓝 0) := by
  have h0 : (0 : ℝ≥0∞) = ∫⁻ _ : Vel d, 0 := lintegral_zero.symm
  rw [h0]
  refine tendsto_lintegral_of_dominated_convergence (fun v => ‖x v‖ₑ ^ 2)
    (fun R => ((Lp.stronglyMeasurable x).measurable.enorm.pow_const 2).indicator
      measurableSet_closedBall.compl)
    (fun R => Eventually.of_forall fun v => indicator_le_self _ _ _)
    (lintegral_enorm_sq_lt_top_of_memLp (Lp.memLp x)).ne
    (Eventually.of_forall fun v => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈‖v‖⌉₊] with R hR
  have hv : v ∈ closedBall (0 : Vel d) R := by
    rw [mem_closedBall_zero_iff]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hR)
  simp [hv]

/-- The low-pass filter `𝓕⁻ 1_{|ξ| ≤ R} 𝓕` on `L²(ℝᵈ)`. -/
def lowPass (R : ℝ) : GaussianVelocitySpace d →L[ℂ] GaussianVelocitySpace d :=
  ((Lp.fourierTransformₗᵢ (Vel d) ℂ).symm.toContinuousLinearEquiv :
      GaussianVelocitySpace d →L[ℂ] GaussianVelocitySpace d).comp
    ((ballCutoff R).comp ((Lp.fourierTransformₗᵢ (Vel d) ℂ).toContinuousLinearEquiv :
      GaussianVelocitySpace d →L[ℂ] GaussianVelocitySpace d))

/-- `lowPass R g` equals the inverse Fourier transform of `ballCutoff R (𝓕 g :
GaussianVelocitySpace d)`. -/
theorem lowPass_apply (R : ℝ) (g : GaussianVelocitySpace d) :
    lowPass R g = 𝓕⁻ (ballCutoff R (𝓕 g : GaussianVelocitySpace d)) := rfl

/-- `‖g - P_R g‖² = ∫_{|ξ| > R} |ĝ|²`. -/
theorem enorm_sub_lowPass_sq (R : ℝ) (g : GaussianVelocitySpace d) :
    ‖g - lowPass R g‖ₑ ^ 2 = ∫⁻ ξ, (closedBall (0 : Vel d) R)ᶜ.indicator
      (fun ξ => ‖(𝓕 g : GaussianVelocitySpace d) ξ‖ₑ ^ 2) ξ := by
  set x : GaussianVelocitySpace d := 𝓕 g
  have he : g - lowPass R g = 𝓕⁻ (x - ballCutoff R x) := by
    rw [lowPass_apply]
    change g - 𝓕⁻ (ballCutoff R x) = (Lp.fourierTransformₗᵢ (Vel d) ℂ).symm (x - ballCutoff R x)
    rw [map_sub]
    congr 1
    change g = 𝓕⁻ (𝓕 g : GaussianVelocitySpace d)
    exact (FourierTransform.fourierInv_fourier_eq g).symm
  have hn : ‖g - lowPass R g‖ₑ = ‖x - ballCutoff R x‖ₑ := by
    rw [he]
    exact (Lp.fourierTransformₗᵢ (Vel d) ℂ).symm.enorm_map _
  rw [hn, enorm_sub_ballCutoff_sq]

/-- **High frequencies**: `‖g - P_R g‖² = ∫_{|ξ| > R} |ĝ|² ≤ R^{-2s} ∫ |ξ|^{2s} |ĝ|²`. -/
theorem enorm_sub_lowPass_sq_le {s : ℝ} (hs : 0 ≤ s) {R : ℝ≥0} (hR : R ≠ 0)
    (g : GaussianVelocitySpace d) :
    ‖g - lowPass R g‖ₑ ^ 2 ≤ ((R : ℝ≥0∞) ^ (2 * s))⁻¹ *
      velocityFrequencyEnergy s ⇑(𝓕 g : GaussianVelocitySpace d) := by
  set x : GaussianVelocitySpace d := 𝓕 g
  rw [enorm_sub_lowPass_sq, velocityFrequencyEnergy, ← lintegral_const_mul' _ _
    (ENNReal.inv_ne_top.2 (ENNReal.rpow_pos (by exact_mod_cast pos_iff_ne_zero.2 hR)
      ENNReal.coe_ne_top).ne')]
  refine lintegral_mono fun v => ?_
  by_cases hv : v ∈ closedBall (0 : Vel d) R
  · simp [hv]
  · simp only [Set.indicator_of_mem (Set.mem_compl hv)]
    have hRv : (R : ℝ≥0∞) ≤ ‖v‖ₑ := by
      rw [mem_closedBall_zero_iff, not_le] at hv
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hv.le
    have hpow : (R : ℝ≥0∞) ^ (2 * s) ≤ ‖v‖ₑ ^ (2 * s) :=
      ENNReal.rpow_le_rpow hRv (by positivity)
    have hne : (R : ℝ≥0∞) ^ (2 * s) ≠ 0 :=
      (ENNReal.rpow_pos (by exact_mod_cast pos_iff_ne_zero.2 hR) ENNReal.coe_ne_top).ne'
    have hnt : (R : ℝ≥0∞) ^ (2 * s) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
      ENNReal.coe_ne_top
    calc ‖x v‖ₑ ^ 2 = ((R : ℝ≥0∞) ^ (2 * s))⁻¹ * ((R : ℝ≥0∞) ^ (2 * s) * ‖x v‖ₑ ^ 2) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne hnt, one_mul]
      _ ≤ _ := by
          rw [← mul_assoc, ← mul_assoc]
          gcongr

/-- The kernel of `P_R` at the point `v`: `ξ ↦ 1_{|ξ| ≤ R} e^{-2πi⟪ξ, v⟫}`. -/
def lowPassKernelFun (R : ℝ) (v : Vel d) (ξ : Vel d) : ℂ :=
  (closedBall (0 : Vel d) R).indicator (fun ξ => conj ((Real.fourierChar ⟪ξ, v⟫_ℝ : ℂ))) ξ

/-- The norm of `lowPassKernelFun R v ξ` is bounded above by `(closedBall (0 : Vel d) R).indicator
1 ξ`. -/
theorem norm_lowPassKernelFun_le (R : ℝ) (v ξ : Vel d) :
    ‖lowPassKernelFun R v ξ‖ ≤ (closedBall (0 : Vel d) R).indicator 1 ξ := by
  unfold lowPassKernelFun
  by_cases h : ξ ∈ closedBall (0 : Vel d) R <;> simp [Set.indicator, h, Circle.norm_coe]

/-- `lowPassKernelFun R v` belongs to $L^2$ with respect to `(volume : Measure (Vel d))`. -/
theorem memLp_lowPassKernelFun (R : ℝ) (v : Vel d) :
    MemLp (lowPassKernelFun R v) 2 (volume : Measure (Vel d)) := by
  have hm : Measurable (lowPassKernelFun (d := d) R v) := by
    unfold lowPassKernelFun
    refine Measurable.indicator ?_ measurableSet_closedBall
    exact (Complex.continuous_conj.comp (continuous_induced_dom.comp
      (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)))).measurable
  have hi : MemLp ((closedBall (0 : Vel d) R).indicator (1 : Vel d → ℝ)) 2 volume :=
    memLp_indicator_const 2 measurableSet_closedBall 1 (Or.inr measure_closedBall_lt_top.ne)
  exact hi.mono hm.aestronglyMeasurable (Eventually.of_forall fun ξ => by
    refine (norm_lowPassKernelFun_le R v ξ).trans ?_
    by_cases h : ξ ∈ closedBall (0 : Vel d) R <;> simp [Set.indicator, h, Circle.norm_coe])

/-- The kernel of `P_R` at `v`, in `L²`. -/
def lowPassKernel (R : ℝ) (v : Vel d) : GaussianVelocitySpace d :=
  (memLp_lowPassKernelFun R v).toLp _

/-- `‖lowPassKernel R v‖ₑ ^ 2` is bounded above by the volume of `closedBall (0 : Vel d) R`. -/
theorem enorm_lowPassKernel_sq_le (R : ℝ) (v : Vel d) :
    ‖lowPassKernel R v‖ₑ ^ 2 ≤ volume (closedBall (0 : Vel d) R) := by
  rw [← lintegral_enorm_sq_eq_enorm_sq, ← lintegral_indicator_one measurableSet_closedBall]
  refine lintegral_mono_ae ?_
  filter_upwards [(memLp_lowPassKernelFun (d := d) R v).coeFn_toLp] with ξ hξ
  change ‖(lowPassKernel R v : Vel d → ℂ) ξ‖ₑ ^ 2 ≤ _
  rw [show (lowPassKernel R v : Vel d → ℂ) ξ = lowPassKernelFun R v ξ from hξ]
  unfold lowPassKernelFun
  by_cases h : ξ ∈ closedBall (0 : Vel d) R <;>
    simp [Set.indicator, h, ← ofReal_norm, Circle.norm_coe]

/-- **The low-pass filter pointwise**: `(P_R g)(v) = ⟪k_v, ĝ⟫` for almost every `v`, with
`k_v(ξ) = 1_{|ξ| ≤ R} e^{-2πi⟪ξ, v⟫}` (the inverse Fourier integral of `1_{|ξ| ≤ R} ĝ`). -/
theorem lowPass_ae_eq (R : ℝ) (g : GaussianVelocitySpace d) :
    (lowPass R g : Vel d → ℂ) =ᵐ[volume]
      fun v => ⟪lowPassKernel R v, (𝓕 g : GaussianVelocitySpace d)⟫_ℂ := by
  set x : GaussianVelocitySpace d := 𝓕 g
  have hx := C0Semigroup.coeFn_mulL2 (ballIndicator (d := d) R)
    (measurable_ballIndicator R).aestronglyMeasurable 1 (norm_ballIndicator_le R) x
  have hint : Integrable (ballCutoff R x : Vel d → ℂ) := by
    haveI : IsFiniteMeasure ((volume : Measure (Vel d)).restrict (closedBall 0 R)) :=
      isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
    have h1 : IntegrableOn (x : Vel d → ℂ) (closedBall 0 R) :=
      ((Lp.memLp x).restrict _).integrable one_le_two
    refine (h1.integrable_indicator measurableSet_closedBall).congr ?_
    filter_upwards [hx] with v hv
    rw [show (ballCutoff R x : Vel d → ℂ) v = ballIndicator R v * x v from hv]
    unfold ballIndicator
    by_cases h : v ∈ closedBall (0 : Vel d) R <;> simp [Set.indicator, h]
  refine (FourierL2.coeFn_fourierInv_ae_eq _ hint).trans (Eventually.of_forall fun v => ?_)
  rw [Real.fourierInv_eq (ballCutoff R x : Vel d → ℂ) v]
  change _ = ⟪lowPassKernel R v, x⟫_ℂ
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hx, (memLp_lowPassKernelFun (d := d) R v).coeFn_toLp] with ξ h1 h2
  change Real.fourierChar ⟪ξ, v⟫_ℝ • (ballCutoff R x : Vel d → ℂ) ξ =
    ⟪(lowPassKernel R v : Vel d → ℂ) ξ, (x : Vel d → ℂ) ξ⟫_ℂ
  rw [show (ballCutoff R x : Vel d → ℂ) ξ = ballIndicator R ξ * x ξ from h1,
    show (lowPassKernel R v : Vel d → ℂ) ξ = lowPassKernelFun R v ξ from h2]
  unfold ballIndicator lowPassKernelFun
  by_cases h : ξ ∈ closedBall (0 : Vel d) R <;> simp [Set.indicator, h, Circle.smul_def, mul_comm]

end LowPass

end KineticTheory.Boltzmann.AMSY

namespace KineticTheory.Boltzmann.AMSY

open KineticTheory.AveragingLemma

section VelocityCompactness

variable {d : ℕ}

/-- If `0 < η` and `‖x‖ₑ ^ 2 < ENNReal.ofReal (η ^ 2)`, then the norm of `x` is strictly less than
`η`. -/
private theorem norm_lt_of_enorm_sq_lt {E : Type*} [NormedAddCommGroup E] {x : E} {η : ℝ}
    (hη : 0 < η) (h : ‖x‖ₑ ^ 2 < ENNReal.ofReal (η ^ 2)) : ‖x‖ < η := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hη.le two_ne_zero).1 h

/-- Weak convergence passes to the Fourier transform: `⟪w, 𝓕 g⟫ = ⟪𝓕⁻ w, g⟫`. -/
theorem inner_fourier_right (w g : GaussianVelocitySpace d) :
    ⟪w, (𝓕 g : GaussianVelocitySpace d)⟫_ℂ = ⟪(𝓕⁻ w : GaussianVelocitySpace d), g⟫_ℂ := by
  have h := Lp.inner_fourier_eq (𝓕⁻ w : GaussianVelocitySpace d) g
  rwa [FourierTransform.fourier_fourierInv_eq] at h

/-- The weighted moment controls the `L²` norm: `‖g‖² ≤ ∫ ⟨v⟩^a |g|²` for `a ≥ 0`. -/
theorem enorm_sq_le_lintegral_bracket {a : ℝ} (ha : 0 ≤ a) (g : GaussianVelocitySpace d) :
    ‖g‖ₑ ^ 2 ≤ ∫⁻ v, ENNReal.ofReal (bracket v ^ a) * ‖g v‖ₑ ^ 2 := by
  rw [← lintegral_enorm_sq_eq_enorm_sq]
  refine lintegral_mono fun v => le_mul_of_one_le_left bot_le ?_
  rw [ENNReal.one_le_ofReal]
  exact Real.one_le_rpow (one_le_bracket v) ha

/-- The weighted moment controls the tails: `∫_{|v| > ρ} |g|² ≤ ρ^{-a} ∫ ⟨v⟩^a |g|²`. -/
theorem lintegral_compl_closedBall_le {a : ℝ} (ha : 0 ≤ a) {ρ : ℝ} (hρ : 0 < ρ)
    (g : GaussianVelocitySpace d) :
    ∫⁻ v, (closedBall (0 : Vel d) ρ)ᶜ.indicator (fun v => ‖g v‖ₑ ^ 2) v ≤
      (ENNReal.ofReal (ρ ^ a))⁻¹ * ∫⁻ v, ENNReal.ofReal (bracket v ^ a) * ‖g v‖ₑ ^ 2 := by
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (by positivity))]
  refine lintegral_mono fun v => ?_
  by_cases hv : v ∈ closedBall (0 : Vel d) ρ
  · simp [hv]
  · simp only [Set.indicator_of_mem (Set.mem_compl hv)]
    rw [mem_closedBall_zero_iff, not_le] at hv
    have hle : ρ ^ a ≤ bracket v ^ a :=
      Real.rpow_le_rpow hρ.le (hv.le.trans (norm_le_bracket v)) ha
    have hne : ENNReal.ofReal (ρ ^ a) ≠ 0 := by
      rw [ENNReal.ofReal_ne_zero_iff]; positivity
    calc ‖g v‖ₑ ^ 2 = (ENNReal.ofReal (ρ ^ a))⁻¹ * (ENNReal.ofReal (ρ ^ a) * ‖g v‖ₑ ^ 2) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top, one_mul]
      _ ≤ _ := by gcongr

/-- **Compactness in velocity** (the step "`{hₙ}` is compact in `L²_v`" of AMSY Cor. 4.1 and
Lemma 4.1): a weakly convergent sequence with bounded `s` velocity derivatives
(`∫ |ξ|^{2s} |ĝ|²`) and bounded moments of order `a > 0` converges in norm. The proof splits
`g = 1_{|v| > ρ} g + 1_{|v| ≤ ρ} (1 - P_R) g + 1_{|v| ≤ ρ} P_R g`: the first two pieces are small
uniformly by the two bounds, and `(P_R gₖ)(v) = ⟪k_v, ĝₖ⟫` converges pointwise and boundedly. -/
theorem tendsto_of_tendsto_inner_of_lintegral_le {g : ℕ → GaussianVelocitySpace d}
    {g₀ : GaussianVelocitySpace d}
    (hw : ∀ w, Tendsto (fun k => ⟪w, g k⟫_ℂ) atTop (𝓝 ⟪w, g₀⟫_ℂ)) {s a : ℝ} (hs : 0 < s)
    (ha : 0 < a) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hE : ∀ k, velocityFrequencyEnergy s ⇑(𝓕 (g k) : GaussianVelocitySpace d) ≤ M)
    (hW : ∀ k, ∫⁻ v, ENNReal.ofReal (bracket v ^ a) * ‖(g k) v‖ₑ ^ 2 ≤ M) :
    Tendsto g atTop (𝓝 g₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  set η := ε / 5
  have hη : 0 < η := by positivity
  have hη2 : (0 : ℝ≥0∞) < ENNReal.ofReal (η ^ 2) := by rw [ENNReal.ofReal_pos]; positivity
  -- the spatial cutoff
  have hρ1 : ∀ᶠ ρ : ℕ in atTop, (ENNReal.ofReal ((ρ : ℝ) ^ a))⁻¹ * M < ENNReal.ofReal (η ^ 2) := by
    have h1 : Tendsto (fun ρ : ℕ => ENNReal.ofReal ((ρ : ℝ) ^ a)) atTop (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_atTop.comp ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)
    have h2 := ENNReal.Tendsto.mul_const (tendsto_inv_iff.2 h1)
      (Or.inr hM)
    rw [ENNReal.inv_top, zero_mul] at h2
    exact (tendsto_order.1 h2).2 _ hη2
  have hρ2 := (tendsto_order.1 (tendsto_lintegral_compl_closedBall g₀)).2 _ hη2
  obtain ⟨ρ, hρ, hρa, hρb⟩ := ((eventually_gt_atTop 0).and (hρ1.and hρ2)).exists
  -- the frequency cutoff
  have hR1 : ∀ᶠ R : ℕ in atTop,
      (((R : ℝ≥0) : ℝ≥0∞) ^ (2 * s))⁻¹ * M < ENNReal.ofReal (η ^ 2) := by
    have h1 : Tendsto (fun R : ℕ => (((R : ℝ≥0) : ℝ≥0∞) ^ (2 * s))) atTop (𝓝 ⊤) := by
      have : Tendsto (fun R : ℕ => ((R : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 ⊤) := by
        simpa using ENNReal.tendsto_nat_nhds_top
      exact (ENNReal.tendsto_rpow_at_top (by positivity)).comp this
    have h2 := ENNReal.Tendsto.mul_const (tendsto_inv_iff.2 h1)
      (Or.inr hM)
    rw [ENNReal.inv_top, zero_mul] at h2
    exact (tendsto_order.1 h2).2 _ hη2
  have hR2 := (tendsto_order.1 (tendsto_lintegral_compl_closedBall
    (𝓕 g₀ : GaussianVelocitySpace d))).2 _ hη2
  obtain ⟨R, hR, hRa, hRb⟩ := ((eventually_gt_atTop 0).and (hR1.and hR2)).exists
  -- the low-frequency, bounded-velocity part converges
  have hgk (k : ℕ) : ‖g k‖ₑ ≤ max 1 M := by
    have h2 : ‖g k‖ₑ ^ 2 ≤ M := (enorm_sq_le_lintegral_bracket ha.le (g k)).trans (hW k)
    by_cases h1 : ‖g k‖ₑ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · refine le_trans ?_ (h2.trans (le_max_right _ _))
      calc ‖g k‖ₑ = ‖g k‖ₑ * 1 := (mul_one _).symm
        _ ≤ ‖g k‖ₑ * ‖g k‖ₑ := by gcongr; exact (not_le.1 h1).le
        _ = ‖g k‖ₑ ^ 2 := (sq _).symm
  have hlow : Tendsto (fun k => ‖ballCutoff ρ (lowPass R (g k - g₀))‖ₑ ^ 2) atTop (𝓝 0) := by
    set C : ℝ≥0∞ := volume (closedBall (0 : Vel d) R) * (max 1 M + ‖g₀‖ₑ) ^ 2
    have hC : C ≠ ⊤ := ENNReal.mul_ne_top measure_closedBall_lt_top.ne
      (ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨max_ne_top ENNReal.one_ne_top hM, enorm_ne_top⟩))
    have hae : ∀ᵐ v ∂(volume : Measure (Vel d)), ∀ k,
        (lowPass R (g k - g₀) : Vel d → ℂ) v =
          ⟪lowPassKernel R v, (𝓕 (g k - g₀) : GaussianVelocitySpace d)⟫_ℂ :=
      ae_all_iff.2 fun k => lowPass_ae_eq R (g k - g₀)
    have hbd (k : ℕ) (v : Vel d) : ‖⟪lowPassKernel R v,
        (𝓕 (g k - g₀) : GaussianVelocitySpace d)⟫_ℂ‖ₑ ^ 2 ≤ C := by
      have h1 : ‖⟪lowPassKernel R v, (𝓕 (g k - g₀) : GaussianVelocitySpace d)⟫_ℂ‖ₑ ≤
          ‖lowPassKernel R v‖ₑ * ‖g k - g₀‖ₑ := by
        rw [← (Lp.fourierTransformₗᵢ (Vel d) ℂ).enorm_map (g k - g₀)]
        simp only [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
      have h2 : ‖g k - g₀‖ₑ ≤ max 1 M + ‖g₀‖ₑ :=
        (enorm_sub_le).trans (add_le_add (hgk k) le_rfl)
      calc _ ≤ (‖lowPassKernel R v‖ₑ * ‖g k - g₀‖ₑ) ^ 2 := by gcongr
        _ = ‖lowPassKernel R v‖ₑ ^ 2 * ‖g k - g₀‖ₑ ^ 2 := mul_pow _ _ _
        _ ≤ C := mul_le_mul' (enorm_lowPassKernel_sq_le R v) (by gcongr)
    have hconv : ∀ v, Tendsto (fun k => ⟪lowPassKernel R v,
        (𝓕 (g k - g₀) : GaussianVelocitySpace d)⟫_ℂ) atTop (𝓝 0) := by
      intro v
      have h1 : ∀ k, ⟪lowPassKernel R v, (𝓕 (g k - g₀) : GaussianVelocitySpace d)⟫_ℂ =
          ⟪(𝓕⁻ (lowPassKernel R v) : GaussianVelocitySpace d), g k⟫_ℂ -
            ⟪(𝓕⁻ (lowPassKernel R v) : GaussianVelocitySpace d), g₀⟫_ℂ := by
        intro k
        rw [inner_fourier_right, inner_sub_right]
      simp only [h1]
      have := (hw (𝓕⁻ (lowPassKernel R v) : GaussianVelocitySpace d)).sub_const
        ⟪(𝓕⁻ (lowPassKernel R v) : GaussianVelocitySpace d), g₀⟫_ℂ
      rwa [sub_self] at this
    have h0 : (0 : ℝ≥0∞) = ∫⁻ _ : Vel d, 0 := lintegral_zero.symm
    simp only [enorm_ballCutoff_sq]
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence
      (fun v => (closedBall (0 : Vel d) ρ).indicator (fun _ => C) v)
      (fun k => ((Lp.stronglyMeasurable _).measurable.enorm.pow_const 2).indicator
        measurableSet_closedBall) (fun k => ?_) ?_ ?_
    · filter_upwards [hae] with v hv
      by_cases hvρ : v ∈ closedBall (0 : Vel d) ρ
      · simp only [Set.indicator_of_mem hvρ]
        rw [hv k]
        exact hbd k v
      · simp [hvρ]
    · rw [lintegral_indicator_const measurableSet_closedBall]
      exact ENNReal.mul_ne_top hC measure_closedBall_lt_top.ne
    · filter_upwards [hae] with v hv
      by_cases hvρ : v ∈ closedBall (0 : Vel d) ρ
      · simp only [Set.indicator_of_mem hvρ, hv]
        have := ENNReal.Tendsto.pow (n := 2) ((continuous_enorm.tendsto 0).comp (hconv v))
        simpa using this
      · simp [hvρ]
  have hlow' := (tendsto_order.1 hlow).2 _ hη2
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlow'
  refine ⟨N, fun k hk => ?_⟩
  rw [dist_zero_right, norm_norm]
  set h := g k - g₀
  have hRR : ((R : ℝ≥0) : ℝ) = (R : ℝ) := NNReal.coe_natCast R
  have hR0 : (R : ℝ≥0) ≠ 0 := by exact_mod_cast hR.ne'
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  -- the five pieces
  have t1 : ‖g k - ballCutoff ρ (g k)‖ < η := by
    refine norm_lt_of_enorm_sq_lt hη (lt_of_le_of_lt ?_ hρa)
    rw [enorm_sub_ballCutoff_sq]
    exact (lintegral_compl_closedBall_le ha.le hρ0 (g k)).trans (by gcongr; exact hW k)
  have t2 : ‖g₀ - ballCutoff ρ g₀‖ < η := by
    refine norm_lt_of_enorm_sq_lt hη (lt_of_le_of_lt ?_ hρb)
    rw [enorm_sub_ballCutoff_sq]
  have t3 : ‖ballCutoff ρ (lowPass R h)‖ < η := norm_lt_of_enorm_sq_lt hη (hN k hk)
  have t4 : ‖g k - lowPass R (g k)‖ < η := by
    refine norm_lt_of_enorm_sq_lt hη (lt_of_le_of_lt ?_ hRa)
    have := enorm_sub_lowPass_sq_le hs.le hR0 (g k)
    rw [hRR] at this
    exact this.trans (by gcongr; exact hE k)
  have t5 : ‖g₀ - lowPass R g₀‖ < η := by
    refine norm_lt_of_enorm_sq_lt hη (lt_of_le_of_lt ?_ hRb)
    rw [enorm_sub_lowPass_sq]
  have hMρ : ‖ballCutoff (d := d) ρ‖ ≤ 1 :=
    C0Semigroup.norm_mulL2_le _ _ (norm_ballIndicator_le _) zero_le_one
  have e1 : h = (h - ballCutoff ρ h) + ballCutoff ρ (lowPass R h) +
      ballCutoff ρ (h - lowPass R h) := by
    have : ballCutoff ρ (h - lowPass R h) = ballCutoff ρ h - ballCutoff ρ (lowPass R h) :=
      map_sub _ _ _
    rw [this]; abel
  have e2 : h - ballCutoff ρ h = (g k - ballCutoff ρ (g k)) - (g₀ - ballCutoff ρ g₀) := by
    simp only [h, map_sub]; abel
  have e3 : h - lowPass R h = (g k - lowPass R (g k)) - (g₀ - lowPass R g₀) := by
    simp only [h, map_sub]; abel
  have b1 : ‖h - ballCutoff ρ h‖ < 2 * η := by
    rw [e2]; linarith [norm_sub_le (g k - ballCutoff ρ (g k)) (g₀ - ballCutoff ρ g₀)]
  have b2 : ‖ballCutoff ρ (h - lowPass R h)‖ < 2 * η := by
    refine lt_of_le_of_lt ((ballCutoff ρ).le_opNorm _) ?_
    rw [e3]
    have := norm_sub_le (g k - lowPass R (g k)) (g₀ - lowPass R g₀)
    nlinarith [norm_nonneg (ballCutoff (d := d) ρ),
      norm_nonneg ((g k - lowPass R (g k)) - (g₀ - lowPass R g₀))]
  calc ‖h‖ ≤ ‖h - ballCutoff ρ h‖ + ‖ballCutoff ρ (lowPass R h)‖ +
        ‖ballCutoff ρ (h - lowPass R h)‖ := by
        conv_lhs => rw [e1]
        exact norm_add₃_le
    _ < 2 * η + η + 2 * η := by linarith
    _ = ε := by simp only [η]; ring

end VelocityCompactness

end KineticTheory.Boltzmann.AMSY

namespace KineticTheory.Boltzmann.AMSY

open KineticTheory.AveragingLemma

section FormCoercive

variable {K : CollisionKernel 3} {χ : SpeedCutoff} {ε : ℝ} {γ s : ℝ} {C : ℝ≥0}

/-- **Theorem 4.1 on the form domain.** If `HΛ` holds on `D(L(µ))` with constant `c₀`, then for
every `g` in the form domain `D(T)`, with `Q(g) = ‖T g‖² + re ⟪K g, g⟫`:
`c₀ ‖g‖² ≤ Q(g)` and `∫ |ξ|^{2s} |ĝ|² ≤ Q(g) / c₀` (in particular finite). `D(T†T) = D(L(µ))` is a
core of `T` (`LinearPMap.exists_seq_adjointCompSelf_tendsto`); the second bound passes to the limit
by Fatou's lemma along an a.e. convergent subsequence of the Fourier transforms. -/
theorem formCoercive_of_dissipative (h : NonCutoff.HasAngularTailBound K s C) (hs : 0 < s)
    (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s) (hk : ∀ r > 0, K.kin r = r ^ γ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hΛ : ∀ g : (gaussianDissipativePart K χ ε).domain,
      velocityFrequencyEnergy s ⇑(𝓕 (g : GaussianVelocitySpace 3) : GaussianVelocitySpace 3) ≠ ⊤ ∧
      c₀ * (‖(g : GaussianVelocitySpace 3)‖ ^ 2 +
        (velocityFrequencyEnergy s
          ⇑(𝓕 (g : GaussianVelocitySpace 3) : GaussianVelocitySpace 3)).toReal) ≤
        -RCLike.re ⟪gaussianDissipativePart K χ ε g, (g : GaussianVelocitySpace 3)⟫_ℂ)
    (g : (coreCollisionDifferenceOp K).domain) :
    c₀ * ‖(g : GaussianVelocitySpace 3)‖ ^ 2 ≤ ‖coreCollisionDifferenceOp K g‖ ^ 2 +
        RCLike.re ⟪gaussianBoundedPart K χ ε g, (g : GaussianVelocitySpace 3)⟫_ℂ ∧
      velocityFrequencyEnergy s ⇑(𝓕 (g : GaussianVelocitySpace 3) : GaussianVelocitySpace 3) ≤
        ENNReal.ofReal ((‖coreCollisionDifferenceOp K g‖ ^ 2 +
          RCLike.re ⟪gaussianBoundedPart K χ ε g, (g : GaussianVelocitySpace 3)⟫_ℂ) / c₀) := by
  obtain ⟨x, hx1, hx2⟩ := LinearPMap.exists_seq_adjointCompSelf_tendsto
    (dense_coreCollisionDifferenceOp_domain h (by norm_num) hs' hγ hk)
    (isClosed_coreCollisionDifferenceOp K) g
  have hy (k : ℕ) : (x k : GaussianVelocitySpace 3) ∈ (gaussianDissipativePart K χ ε).domain := by
    change _ ∈ (linearizedOperator K).domain
    rw [linearizedOperator_domain]
    exact (x k).2
  obtain ⟨q, hq_def⟩ : ∃ q : ℕ → ℝ, q = fun k => ‖coreCollisionDifferenceOp K
      ⟨x k, linearizedOperator_domain_le K (hy k)⟩‖ ^ 2 +
        RCLike.re ⟪gaussianBoundedPart K χ ε (x k), ((x k : _) : GaussianVelocitySpace 3)⟫_ℂ :=
    ⟨_, rfl⟩
  obtain ⟨q₀, hq₀_def⟩ : ∃ q₀ : ℝ, q₀ = ‖coreCollisionDifferenceOp K g‖ ^ 2 +
      RCLike.re ⟪gaussianBoundedPart K χ ε g, (g : GaussianVelocitySpace 3)⟫_ℂ := ⟨_, rfl⟩
  have hq : Tendsto q atTop (𝓝 q₀) := by
    have hT : Tendsto (fun k => coreCollisionDifferenceOp K
        ⟨x k, linearizedOperator_domain_le K (hy k)⟩) atTop (𝓝 (coreCollisionDifferenceOp K g)) :=
      hx2
    have hK := ((gaussianBoundedPart K χ ε).continuous.tendsto _).comp hx1
    rw [hq_def, hq₀_def]
    exact ((hT.norm.pow 2).add ((RCLike.continuous_re.tendsto _).comp (hK.inner hx1)))
  have hk1 (k : ℕ) := hΛ ⟨x k, hy k⟩
  have hk2 (k : ℕ) := neg_re_inner_gaussianDissipativePart (χ := χ) (ε := ε) h hs' hγ hk
    ⟨x k, hy k⟩
  have hb (k : ℕ) : c₀ * (‖(x k : GaussianVelocitySpace 3)‖ ^ 2 +
      (velocityFrequencyEnergy s ⇑(𝓕 ((x k : _) : GaussianVelocitySpace 3) :
        GaussianVelocitySpace 3)).toReal) ≤ q k := by
    rw [hq_def]; exact (hk1 k).2.trans_eq (hk2 k)
  refine ⟨?_, ?_⟩
  · rw [← hq₀_def]
    refine le_of_tendsto_of_tendsto (((hx1.norm.pow 2).const_mul c₀)) hq
      (Eventually.of_forall fun k => ?_)
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ENNReal.toReal_nonneg)
      hc₀.le) (hb k)
  · rw [← hq₀_def]
    -- Fatou along an a.e. convergent subsequence of the Fourier transforms
    have hF : Tendsto (fun k => (𝓕 ((x k : _) : GaussianVelocitySpace 3) :
        GaussianVelocitySpace 3)) atTop (𝓝 (𝓕 (g : GaussianVelocitySpace 3))) :=
      ((Lp.fourierTransformₗᵢ (Vel 3) ℂ).continuous.tendsto _).comp hx1
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
    have hEk (k : ℕ) : velocityFrequencyEnergy s ⇑(𝓕 ((x k : _) : GaussianVelocitySpace 3) :
        GaussianVelocitySpace 3) ≤ ENNReal.ofReal (q k / c₀) := by
      rw [← ENNReal.ofReal_toReal (hk1 k).1]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ hc₀]
      have := hb k
      nlinarith [sq_nonneg ‖(x k : GaussianVelocitySpace 3)‖]
    have hmeas (k : ℕ) : AEMeasurable (fun ξ : Vel 3 => ‖ξ‖ₑ ^ (2 * s) *
        ‖(𝓕 ((x k : _) : GaussianVelocitySpace 3) : GaussianVelocitySpace 3) ξ‖ₑ ^ 2) volume :=
      (measurable_enorm.pow_const _).aemeasurable.mul
        ((Lp.aestronglyMeasurable _).enorm.pow_const 2)
    calc velocityFrequencyEnergy s ⇑(𝓕 (g : GaussianVelocitySpace 3) : GaussianVelocitySpace 3)
        = ∫⁻ ξ, liminf (fun j => ‖ξ‖ₑ ^ (2 * s) *
            ‖(𝓕 ((x (ns j) : _) : GaussianVelocitySpace 3) : GaussianVelocitySpace 3) ξ‖ₑ ^ 2)
              atTop := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with ξ hξ
          refine (Tendsto.liminf_eq ?_).symm
          exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow
            ((continuous_enorm.tendsto _).comp hξ)) (Or.inr (by
              exact ENNReal.rpow_ne_top_of_nonneg (by positivity) enorm_ne_top))
      _ ≤ liminf (fun j => velocityFrequencyEnergy s
            ⇑(𝓕 ((x (ns j) : _) : GaussianVelocitySpace 3) : GaussianVelocitySpace 3)) atTop :=
          lintegral_liminf_le' fun j => hmeas (ns j)
      _ ≤ liminf (fun j => ENNReal.ofReal (q (ns j) / c₀)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun j => hEk (ns j))
      _ = ENNReal.ofReal (q₀ / c₀) :=
          (ENNReal.tendsto_ofReal ((hq.comp hns.tendsto_atTop).div_const c₀)).liminf_eq

end FormCoercive

end KineticTheory.Boltzmann.AMSY

namespace KineticTheory.Boltzmann.AMSY

open KineticTheory.AveragingLemma

section FormDomainCompactness

/-- `(2 : ℝ≥0∞)` is finite. -/
local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {K : CollisionKernel 3} {γ s a c : ℝ} {C : ℝ≥0}

/-- **Compactness on the form domain**: a sequence `xₖ ∈ D(T)` with `xₖ`, `T xₖ` and
`∫ |ξ|^{2s} |x̂ₖ|²` bounded has a convergent subsequence in `L²_v`. The weight comes from the
weighted spectral gap (`exists_lintegral_bracket_rpow_le`), which needs `γ + 2s > 0`. -/
theorem exists_subseq_tendsto_of_formDomain (hs : 0 < s) (hs' : s < 1) (hγ0 : 0 < γ + 2 * s)
    (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    {x : ℕ → (coreCollisionDifferenceOp K).domain} {M : ℝ}
    (hx : ∀ k, ‖((x k : _) : GaussianVelocitySpace 3)‖ ≤ M)
    (hT : ∀ k, ‖coreCollisionDifferenceOp K (x k)‖ ≤ M)
    (hE : ∀ k, velocityFrequencyEnergy s ⇑(𝓕 ((x k : _) : GaussianVelocitySpace 3) :
      GaussianVelocitySpace 3) ≤ ENNReal.ofReal M) :
    ∃ (ns : ℕ → ℕ) (g : GaussianVelocitySpace 3), StrictMono ns ∧
      Tendsto (fun j => ((x (ns j) : _) : GaussianVelocitySpace 3)) atTop (𝓝 g) := by
  obtain ⟨CW, hCW, hW⟩ := exists_lintegral_bracket_rpow_le hs hs' hγ0.le ha haπ hc hk hlow
  obtain ⟨ns, g, hns, hw⟩ := exists_subseq_tendsto_inner hx
  refine ⟨ns, g, hns, ?_⟩
  set M' : ℝ≥0∞ := max (ENNReal.ofReal M) (CW * (ENNReal.ofReal M ^ 2 + ENNReal.ofReal M ^ 2))
  have hM' : M' ≠ ⊤ := max_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hCW
    (ENNReal.add_ne_top.2 ⟨ENNReal.pow_ne_top ENNReal.ofReal_ne_top,
      ENNReal.pow_ne_top ENNReal.ofReal_ne_top⟩))
  have hle (y : GaussianVelocitySpace 3) (hy : ‖y‖ ≤ M) : ‖y‖ₑ ≤ ENNReal.ofReal M := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hy
  have hleT (y : Lp ℂ 2 K.collisionMeasure) (hy : ‖y‖ ≤ M) : ‖y‖ₑ ≤ ENNReal.ofReal M := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hy
  exact tendsto_of_tendsto_inner_of_lintegral_le hw hs hγ0 hM'
    (fun j => (hE (ns j)).trans (le_max_left _ _))
    (fun j => (hW (x (ns j))).trans (le_trans (by gcongr; exacts [hleT _ (hT _), hle _ (hx _)])
      (le_max_right _ _)))

end FormDomainCompactness

end KineticTheory.Boltzmann.AMSY
