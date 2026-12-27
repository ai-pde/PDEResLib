import Mathlib.Analysis.Distribution.FourierMultiplier
import PDEResLib.Toolkit.HarmonicAnalysis.Schwartz.ScaledSchwartzKernel
import PDEResLib.Toolkit.MeasureTheory.Convolution.YoungInterpolation
import PDEResLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.LpNorm

/-!
# Fourier multipliers with Schwartz symbols on `L^p` functions

Let `σ ∈ 𝓢(V, ℂ)` be a Schwartz symbol and `K = 𝓕⁻ σ` its (Schwartz) kernel. For an `L^p`
function `f` (`1 ≤ p ≤ ∞`), viewed as a tempered distribution, the Fourier multiplier
`T_σ f = 𝓕⁻(σ · 𝓕 f)` of Mathlib (`TemperedDistribution.fourierMultiplierCLM`) is the
convolution `K ⋆ f`:

* `fourier_smulLeft_fourierInv_apply` — on Schwartz functions,
  `𝓕(σ · 𝓕⁻ g)(y) = ∫ g(x) K(x − y) dx`;
* `fourierMultiplierCLM_coe_Lp_apply` — the pairing identity
  `⟨T_σ f, g⟩ = ∫ g · (K ⋆ f)` for every Schwartz `g`, obtained from the previous formula by
  Fubini. Integrability on `V × V` comes from Hölder: `∫ |K(x − y)| |f(y)| dy ≤ ‖K‖_{p'} ‖f‖_p`;
* `fourierMultiplierCLM_coe_Lp` — hence `T_σ f` is the `L^q` function `K ⋆ f` whenever the latter
  is in `L^q`;
* `distLpNorm_fourierMultiplierCLM_le` — **Young's bound for multipliers**: for `p ≤ q` and
  `1/s = 1 + 1/q − 1/p`, `‖T_σ u‖_{L^q} ≤ ‖𝓕⁻ σ‖_{L^s} ‖u‖_{L^p}` for every tempered distribution
  `u`, in terms of `distLpNorm`.

This is the analytic bridge between Mathlib's multiplier calculus on `𝓢'` and the `L^p`
estimates of Littlewood–Paley theory (Bernstein inequalities, comparison of partitions).
-/

open MeasureTheory SchwartzMap Real
open scoped FourierTransform ENNReal Convolution RealInnerProductSpace

noncomputable section

namespace Besov

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `𝓕(σ · 𝓕⁻ g)(y) = ∫ g(x) (𝓕⁻ σ)(x − y) dx` for Schwartz `σ, g`. -/
theorem fourier_smulLeft_fourierInv_apply (σ g : 𝓢(V, ℂ)) (y : V) :
    𝓕 (SchwartzMap.smulLeftCLM ℂ (σ : V → ℂ) (𝓕⁻ g)) y =
      ∫ x, g x * (𝓕⁻ σ : 𝓢(V, ℂ)) (x - y) := by
  set K : 𝓢(V, ℂ) := 𝓕⁻ σ with hK
  -- the integrand on `V × V` and its integrability
  set G : V × V → ℂ := fun z => Complex.exp (↑(2 * π * ⟪z.1, z.2 - y⟫) * Complex.I) * σ z.1 * g z.2
    with hG
  have hGint : Integrable G (volume.prod volume) := by
    refine (σ.integrable.mul_prod g.integrable).mono ?_ (Filter.Eventually.of_forall fun z => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      simp only [hG]
      fun_prop
    · simp only [hG, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  -- unfold the Fourier transforms
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  have hinner : ∀ ξ, (SchwartzMap.smulLeftCLM ℂ (σ : V → ℂ) (𝓕⁻ g)) ξ =
      σ ξ * ∫ x, Complex.exp (↑(2 * π * ⟪x, ξ⟫) * Complex.I) * g x := by
    intro ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply σ.hasTemperateGrowth, SchwartzMap.fourierInv_coe,
      Real.fourierInv_eq', smul_eq_mul]
    simp only [smul_eq_mul]
  simp_rw [hinner, smul_eq_mul]
  have hstep : ∀ ξ, Complex.exp (↑(-2 * π * ⟪ξ, y⟫) * Complex.I) *
      (σ ξ * ∫ x, Complex.exp (↑(2 * π * ⟪x, ξ⟫) * Complex.I) * g x) = ∫ x, G (ξ, x) := by
    intro ξ
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hG]
    have : Complex.exp (↑(-2 * π * ⟪ξ, y⟫) * Complex.I) *
        Complex.exp (↑(2 * π * ⟪x, ξ⟫) * Complex.I) =
          Complex.exp (↑(2 * π * ⟪ξ, x - y⟫) * Complex.I) := by
      rw [← Complex.exp_add, inner_sub_right, real_inner_comm x ξ]
      congr 1
      push_cast
      ring
    rw [← this]
    ring
  simp_rw [hstep]
  rw [integral_integral_swap (f := fun ξ x => G (ξ, x)) hGint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [hG]
  rw [hK, SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [smul_eq_mul]
  ring

variable {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]

/-- **Pairing identity**: the Fourier multiplier with a Schwartz symbol `σ` acts on an `L^p`
function `f` as convolution with `K = 𝓕⁻ σ`: `⟨T_σ f, g⟩ = ∫ g · (K ⋆ f)`. -/
theorem fourierMultiplierCLM_coe_Lp_apply (σ : 𝓢(V, ℂ)) (f : Lp ℂ p (volume : Measure V))
    (g : 𝓢(V, ℂ)) :
    TemperedDistribution.fourierMultiplierCLM ℂ (σ : V → ℂ) (f : 𝓢'(V, ℂ)) g =
      ∫ x, g x • (((𝓕⁻ σ : 𝓢(V, ℂ)) : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        (f : V → ℂ)) x := by
  set K : 𝓢(V, ℂ) := 𝓕⁻ σ with hK
  haveI hpq : ENNReal.HolderConjugate p (1 - p⁻¹)⁻¹ :=
    ENNReal.HolderConjugate.inv_one_sub_inv' hp.out
  set p' : ℝ≥0∞ := (1 - p⁻¹)⁻¹ with hp'
  -- the integrand on `V × V`
  set F : V × V → ℂ := fun z => g z.2 * K (z.2 - z.1) * f z.1 with hF
  have hfm : AEStronglyMeasurable (f : V → ℂ) volume := (Lp.memLp f).aestronglyMeasurable
  have hFm : AEStronglyMeasurable F (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun z : V × V => g z.2 * K (z.2 - z.1))
        (volume.prod volume) := by
      refine Continuous.aestronglyMeasurable ?_
      fun_prop
    exact h1.mul hfm.comp_fst
  -- Hölder bound for the inner integral
  set C : ℝ≥0∞ := eLpNorm (K : V → ℂ) p' volume * eLpNorm (f : V → ℂ) p volume with hC
  have hCfin : C < ∞ :=
    ENNReal.mul_lt_top (K.eLpNorm_lt_top p' volume) (Lp.memLp f).eLpNorm_lt_top
  have hinner : ∀ x, ∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ ≤ C := by
    intro x
    have htrans : eLpNorm (fun y => K (x - y)) p' volume = eLpNorm (K : V → ℂ) p' volume :=
      eLpNorm_comp_measurePreserving (g := (K : V → ℂ)) (f := fun y => x - y)
        K.continuous.aestronglyMeasurable (volume.measurePreserving_sub_left x)
    haveI : ENNReal.HolderTriple p' p 1 := ENNReal.HolderTriple.symm
    have hKm : AEStronglyMeasurable (fun y => K (x - y)) volume :=
      (K.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    have hHolder := eLpNorm_smul_le_mul_eLpNorm (μ := volume) (p := p') (q := p) (r := 1) hKm hfm
    rw [eLpNorm_one_eq_lintegral_enorm (hKm.smul hfm), htrans] at hHolder
    simpa [enorm_mul] using hHolder
  have hFint : Integrable F (volume.prod volume) := by
    refine ⟨hFm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hFm.enorm]
    calc ∫⁻ x, ∫⁻ y, ‖F (y, x)‖ₑ ≤ ∫⁻ x, ‖g x‖ₑ * C := by
          refine lintegral_mono fun x => ?_
          simp only [hF, enorm_mul]
          calc ∫⁻ y, ‖g x‖ₑ * ‖K (x - y)‖ₑ * ‖f y‖ₑ
              = ‖g x‖ₑ * ∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ := by
                rw [← lintegral_const_mul' _ _ enorm_ne_top]
                simp only [mul_assoc]
            _ ≤ ‖g x‖ₑ * C := mul_le_mul_right (hinner x) _
      _ = (∫⁻ x, ‖g x‖ₑ) * C := lintegral_mul_const' _ _ hCfin.ne
      _ < ∞ := ENNReal.mul_lt_top g.integrable.2 hCfin
  -- the computation
  rw [TemperedDistribution.fourierMultiplierCLM_apply_apply,
    MeasureTheory.Lp.toTemperedDistribution_apply]
  simp_rw [fourier_smulLeft_fourierInv_apply σ g, smul_eq_mul, ← integral_mul_const]
  rw [integral_integral_swap (f := fun y x => F (y, x)) hFint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [YoungConvolution.convolution_mulC_apply, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [hF]
  ring

/-- If `K ⋆ f ∈ L^q`, the multiplier `T_σ f` is that `L^q` function. -/
theorem fourierMultiplierCLM_coe_Lp (σ : 𝓢(V, ℂ)) (f : Lp ℂ p (volume : Measure V))
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : MemLp (((𝓕⁻ σ : 𝓢(V, ℂ)) : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      (f : V → ℂ)) q volume) :
    TemperedDistribution.fourierMultiplierCLM ℂ (σ : V → ℂ) (f : 𝓢'(V, ℂ)) =
      ((hq.toLp _ : Lp ℂ q volume) : 𝓢'(V, ℂ)) := by
  ext g
  rw [fourierMultiplierCLM_coe_Lp_apply, MeasureTheory.Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [hq.coeFn_toLp] with x hx
  rw [hx]

/-- **Young's bound for multipliers.** For `1 ≤ p ≤ q ≤ ∞`, `1/s = 1 + 1/q − 1/p` and a Schwartz
symbol `σ`: `‖T_σ u‖_{L^q} ≤ ‖𝓕⁻ σ‖_{L^s} ‖u‖_{L^p}`. -/
theorem distLpNorm_fourierMultiplierCLM_le (σ : 𝓢(V, ℂ)) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hpq : p ≤ q) (u : 𝓢'(V, ℂ)) :
    distLpNorm q (TemperedDistribution.fourierMultiplierCLM ℂ (σ : V → ℂ) u) ≤
      eLpNorm ((𝓕⁻ σ : 𝓢(V, ℂ)) : V → ℂ) (1 + q⁻¹ - p⁻¹)⁻¹ volume * distLpNorm p u := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne'
  have hs0 : (1 + q⁻¹ - p⁻¹)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr hq0⟩) tsub_le_self)
  by_cases hK0 : eLpNorm ((𝓕⁻ σ : 𝓢(V, ℂ)) : V → ℂ) (1 + q⁻¹ - p⁻¹)⁻¹ volume = 0
  · -- a kernel of zero norm vanishes, hence so do the symbol and the multiplier
    have hK : (𝓕⁻ σ : 𝓢(V, ℂ)) = 0 := by
      have hae := (eLpNorm_eq_zero_iff hs0).mp hK0
      ext x
      exact congrFun ((Continuous.ae_eq_iff_eq (μ := volume) (𝓕⁻ σ : 𝓢(V, ℂ)).continuous
        continuous_zero).mp hae) x
    have hσ : σ = 0 := by
      have h := congrArg (𝓕 : 𝓢(V, ℂ) → 𝓢(V, ℂ)) hK
      rwa [FourierTransform.fourier_fourierInv_eq, FourierTransform.fourier_zero] at h
    have hM : TemperedDistribution.fourierMultiplierCLM ℂ (σ : V → ℂ) u = 0 := by
      ext g
      rw [TemperedDistribution.fourierMultiplierCLM_apply_apply]
      have h0 : SchwartzMap.smulLeftCLM ℂ (σ : V → ℂ) (𝓕⁻ g) = 0 := by
        ext x
        rw [SchwartzMap.smulLeftCLM_apply_apply σ.hasTemperateGrowth, hσ]
        simp
      rw [h0, FourierTransform.fourier_zero, map_zero]
      rfl
    rw [hM, distLpNorm_zero]
    exact bot_le
  by_cases hu : distLpNorm p u = ∞
  · rw [hu, ENNReal.mul_top hK0]
    exact le_top
  obtain ⟨f, rfl, hf⟩ := exists_eq_of_distLpNorm_ne_top hu
  set K : 𝓢(V, ℂ) := 𝓕⁻ σ with hK
  set s : ℝ≥0∞ := (1 + q⁻¹ - p⁻¹)⁻¹ with hs
  have hp1 : 1 ≤ p := hp.out
  have hq1 : 1 ≤ q := Fact.out
  -- exponent bookkeeping: `1/p + 1/s = 1 + 1/q`
  have hqp : q⁻¹ ≤ p⁻¹ := ENNReal.inv_le_inv.mpr hpq
  have hpinv : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp1
  have hs1 : 1 ≤ s := by
    rw [hs, ENNReal.one_le_inv]
    calc 1 + q⁻¹ - p⁻¹ ≤ 1 + q⁻¹ - q⁻¹ := tsub_le_tsub_left hqp _
      _ = 1 := ENNReal.add_sub_cancel_right (ENNReal.inv_ne_top.mpr hq0)
  have hrel : p⁻¹ + s⁻¹ = 1 + q⁻¹ := by
    rw [hs, inv_inv]
    have hle : p⁻¹ ≤ 1 + q⁻¹ := hpinv.trans le_self_add
    rw [add_comm, tsub_add_cancel_of_le hle]
  have hconv := YoungConvolution.eLpNorm_convolution_mulC_le (μ := volume)
    K.continuous.aestronglyMeasurable (Lp.memLp f).aestronglyMeasurable hp1 hs1 hrel
  have hmem : MemLp ((K : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (f : V → ℂ)) q volume :=
    YoungConvolution.memLp_convolution_mulC (μ := volume) hs1 hp1
      (by rw [add_comm, hrel, add_comm]) (K.memLp s (zero_lt_one.trans_le hs1).ne' volume) (Lp.memLp f)
  have hconv := YoungConvolution.eLpNorm_convolution_mulC_le (μ := volume)
    K.continuous.aestronglyMeasurable (Lp.memLp f).aestronglyMeasurable hp1 hs1 hrel
  rw [fourierMultiplierCLM_coe_Lp σ f hmem, distLpNorm_coe, ← hf, Lp.enorm_def, Lp.enorm_def,
    eLpNorm_congr_ae hmem.coeFn_toLp]
  exact hconv

end Besov
