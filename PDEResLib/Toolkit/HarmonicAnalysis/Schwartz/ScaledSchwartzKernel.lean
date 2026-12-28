import PDEResLib.Toolkit.HarmonicAnalysis.Schwartz.FourierTransformSchwartz
import PDEResLib.Toolkit.MeasureTheory.Convolution.YoungBilinear
import Mathlib.Analysis.Fourier.Convolution

/-!
# Scaled Schwartz convolution kernels `K_N(x) = N^d (𝓕⁻ m)(N x)`

For a Schwartz symbol `m : 𝓢(V, ℂ)` on a finite-dimensional real inner product space `V`
(`d = dim V`) and `N > 0`, the kernel `K_N(x) = N^d (𝓕⁻ m)(N x)` (`FourierSchwartz.scaledKernel`)
is the Schwartz function with `𝓕 K_N(ξ) = m(ξ/N)`: convolution with `K_N` is the Fourier
multiplier with symbol `m(·/N)` (frequency localisation at scale `N`). We prove

* `fourier_scaledKernel` — the **Fourier scaling law** `𝓕 K_N (ξ) = m(ξ/N)`;
* `eLpNorm_scaledKernel` — the **exact scaling law** `‖K_N‖_{L^s} = N^{d(1 − 1/s)} ‖𝓕⁻ m‖_{L^s}`;
* `eLpNorm_convolution_scaledKernel_le` — for `1 ≤ p ≤ q ≤ ∞` and `1/s = 1 + 1/q − 1/p`,
  `‖K_N ⋆ f‖_{L^q} ≤ N^{d(1/p − 1/q)} ‖𝓕⁻ m‖_{L^s} ‖f‖_{L^p}` (Young's inequality and scaling);
* `convolution_scaledKernel_eq_of_mul_eq` — the **reproducing identity** `K̃_N ⋆ K_N = K_N`
  whenever `m̃ · m = m` (e.g. `m̃ = 1` on `supp m`), via `𝓕(K̃_N ⋆ K_N) = m̃(ξ/N) m(ξ/N)` and
  Fourier inversion.

Exponents are elements of `ℝ≥0∞` (`1/∞ = 0`); `1/p − 1/q` is `(p⁻¹).toReal − (q⁻¹).toReal`.
-/

open MeasureTheory SchwartzMap
open scoped FourierTransform ENNReal Convolution

noncomputable section

namespace FourierSchwartz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The scaled kernel `K_N(x) = N^d (𝓕⁻ m)(N x)` of the symbol `m(·/N)`, as a Schwartz function. -/
def scaledKernel (m : 𝓢(V, ℂ)) {N : ℝ} (hN : 0 < N) : 𝓢(V, ℂ) :=
  ((N ^ Module.finrank ℝ V : ℝ) : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleEquiv N hN.ne') (𝓕⁻ m)

/-- If `0 < N`, then `scaledKernel m hN x` equals `((N ^ Module.finrank ℝ V : ℝ) : ℂ) * (𝓕⁻ m :
𝓢(V, ℂ)) (N • x)`. -/
theorem scaledKernel_apply (m : 𝓢(V, ℂ)) {N : ℝ} (hN : 0 < N) (x : V) :
    scaledKernel m hN x = ((N ^ Module.finrank ℝ V : ℝ) : ℂ) * (𝓕⁻ m : 𝓢(V, ℂ)) (N • x) := by
  simp [scaledKernel]

/-- `𝓕 ((𝓕⁻ m : 𝓢(V, ℂ)) : V → ℂ) ξ` equals `m ξ`. -/
theorem fourier_fourierInv_apply (m : 𝓢(V, ℂ)) (ξ : V) :
    𝓕 ((𝓕⁻ m : 𝓢(V, ℂ)) : V → ℂ) ξ = m ξ := by
  rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]

/-- **Fourier scaling law**: `𝓕 K_N (ξ) = m(ξ/N)`. -/
theorem fourier_scaledKernel (m : 𝓢(V, ℂ)) {N : ℝ} (hN : 0 < N) (ξ : V) :
    𝓕 (scaledKernel m hN : V → ℂ) ξ = m (N⁻¹ • ξ) := by
  have hfun : (scaledKernel m hN : V → ℂ) =
      fun x ↦ ((N ^ Module.finrank ℝ V : ℝ) : ℂ) • (fun y ↦ (𝓕⁻ m : 𝓢(V, ℂ)) (N • y)) x := by
    funext x
    rw [scaledKernel_apply, smul_eq_mul]
  rw [hfun, fourier_const_smul_apply,
    fourier_comp_smul_apply ((𝓕⁻ m : 𝓢(V, ℂ)) : V → ℂ) hN.ne', fourier_fourierInv_apply,
    smul_eq_mul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    abs_of_pos (inv_pos.mpr (pow_pos hN _)), mul_inv_cancel₀ (pow_pos hN _).ne',
    Complex.ofReal_one, one_mul]

/-- `‖𝓕⁻ m‖_{L^s} < ∞` for every `s` (`𝓕⁻ m` is a Schwartz function). -/
theorem eLpNorm_fourierInv_ne_top (m : 𝓢(V, ℂ)) (s : ℝ≥0∞) :
    eLpNorm ((𝓕⁻ m : 𝓢(V, ℂ)) : V → ℂ) s volume ≠ ∞ :=
  ((𝓕⁻ m : 𝓢(V, ℂ)).eLpNorm_lt_top s volume).ne

/-- **Scaling law**: `‖K_N‖_{L^s} = N^{d(1 − 1/s)} ‖𝓕⁻ m‖_{L^s}` (`K_N(x) = N^d (𝓕⁻ m)(Nx)`). -/
theorem eLpNorm_scaledKernel (m : 𝓢(V, ℂ)) {N : ℝ} (hN : 0 < N) (s : ℝ≥0∞) :
    eLpNorm (scaledKernel m hN : V → ℂ) s volume =
      ENNReal.ofReal (N ^ ((Module.finrank ℝ V : ℝ) * (1 - (1 / s).toReal))) *
        eLpNorm ((𝓕⁻ m : 𝓢(V, ℂ)) : V → ℂ) s volume := by
  set K : V → ℂ := ((𝓕⁻ m : 𝓢(V, ℂ)) : V → ℂ) with hK
  set d := Module.finrank ℝ V with hd
  set t := (1 / s).toReal with ht
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have hNd : 0 < N ^ d := pow_pos hN d
  have hfun : (scaledKernel m hN : V → ℂ) = ((N ^ d : ℝ) : ℂ) • fun x ↦ K (N • x) := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, scaledKernel_apply]
  have hKc : Continuous K := (𝓕⁻ m : 𝓢(V, ℂ)).continuous
  have hdil : eLpNorm (fun x ↦ K (N • x)) s volume =
      ENNReal.ofReal ((N ^ d)⁻¹) ^ t * eLpNorm K s volume := by
    have h1 : eLpNorm (fun x ↦ K (N • x)) s volume =
        eLpNorm (YoungConvolution.dilate N fun x ↦ ‖K x‖) s volume := by
      rw [← eLpNorm_norm _ (show AEStronglyMeasurable (fun x ↦ K (N • x)) volume from
        (hKc.comp (continuous_const.smul continuous_id)).aestronglyMeasurable)]
      rfl
    rw [h1, YoungConvolution.eLpNorm_dilate volume hN (g := fun x ↦ ‖K x‖)
      (by fun_prop : Continuous fun x ↦ ‖K x‖).aestronglyMeasurable, eLpNorm_norm _ hKc.aestronglyMeasurable]
  rw [hfun, eLpNorm_const_smul, hdil, ← mul_assoc]
  congr 1
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNd,
    ENNReal.ofReal_rpow_of_nonneg (inv_pos.mpr hNd).le ht0, ← ENNReal.ofReal_mul hNd.le]
  congr 1
  rw [← Real.rpow_natCast N d, ← Real.rpow_neg hN.le, ← Real.rpow_mul hN.le, ← Real.rpow_add hN]
  congr 1
  ring_nf

/-- Nonnegative power moments of a Schwartz function belong to every `L^s`, `s ≠ 0`. -/
theorem memLp_norm_rpow_mul_norm_schwartz (f : 𝓢(V, ℂ)) {s : ℝ≥0∞} (hs : s ≠ 0) {a : ℝ}
    (ha : 0 ≤ a) : MemLp (fun x ↦ ‖x‖ ^ a * ‖f x‖) s volume := by
  let b : V → ℂ := fun x ↦ (((1 + ‖x‖ ^ 2) ^ (a / 2) : ℝ) : ℂ)
  have hb : b.HasTemperateGrowth :=
    Function.HasTemperateGrowth.comp Complex.ofRealCLM.hasTemperateGrowth
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow V (a / 2))
  let g : 𝓢(V, ℂ) := SchwartzMap.smulLeftCLM ℂ b f
  refine (g.memLp s hs volume).norm.mono'
    (AEStronglyMeasurable.congr (g := fun x ↦ ‖x‖ ^ a * ‖f x‖) (((measurable_norm.pow_const a).mul f.continuous.norm.measurable).aestronglyMeasurable) (Filter.Eventually.of_forall fun _ ↦ rfl)) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)),
    show g x = b x • f x from SchwartzMap.smulLeftCLM_apply_apply hb f x,
    norm_smul, show ‖b x‖ = (1 + ‖x‖ ^ 2) ^ (a / 2) by
      simp [b, abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + ‖x‖ ^ 2) _)]]
  gcongr
  calc
    ‖x‖ ^ a = (‖x‖ ^ 2) ^ (a / 2) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg x)]
      congr 1
      ring
    _ ≤ (1 + ‖x‖ ^ 2) ^ (a / 2) :=
      Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) (by positivity)

/-- Exact scaling of the `L^s` norm of `‖x‖^a K_N(x)`. -/
theorem eLpNorm_norm_rpow_mul_norm_scaledKernel (m : 𝓢(V, ℂ)) {N : ℝ}
    (hN : 0 < N) (s : ℝ≥0∞) (a : ℝ) :
    eLpNorm (fun x ↦ ‖x‖ ^ a * ‖scaledKernel m hN x‖) s volume =
      ENNReal.ofReal (N ^ ((Module.finrank ℝ V : ℝ) * (1 - (1 / s).toReal) - a)) *
        eLpNorm (fun x ↦ ‖x‖ ^ a * ‖(𝓕⁻ m : 𝓢(V, ℂ)) x‖) s volume := by
  let d := Module.finrank ℝ V
  let g : V → ℝ := fun x ↦ ‖x‖ ^ a * ‖(𝓕⁻ m : 𝓢(V, ℂ)) x‖
  have hg : Measurable g :=
    (measurable_norm.pow_const a).mul (𝓕⁻ m : 𝓢(V, ℂ)).continuous.norm.measurable
  have hfun : (fun x ↦ ‖x‖ ^ a * ‖scaledKernel m hN x‖) =
      N ^ ((d : ℝ) - a) • YoungConvolution.dilate N g := by
    funext x
    simp only [g, d, Pi.smul_apply, smul_eq_mul, YoungConvolution.dilate, scaledKernel_apply,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hN _),
      norm_smul, abs_of_pos hN, Real.mul_rpow hN.le (norm_nonneg x),
      Real.rpow_sub hN, Real.rpow_natCast]
    field_simp [Real.rpow_pos_of_pos hN a |>.ne']
  rw [hfun, eLpNorm_const_smul, YoungConvolution.eLpNorm_dilate volume hN hg.aestronglyMeasurable,
    ← mul_assoc, Real.enorm_eq_ofReal (Real.rpow_nonneg hN.le _)]
  congr 1
  rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (pow_nonneg hN.le _))
      ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (Real.rpow_nonneg hN.le _)]
  congr 1
  rw [← Real.rpow_natCast N d, ← Real.rpow_neg hN.le, ← Real.rpow_mul hN.le,
    ← Real.rpow_add hN]
  congr 1
  ring

/-- **`L^p → L^q` bound for convolution with `K_N`**: for `1 ≤ p ≤ q ≤ ∞` and
`1/s = 1 + 1/q − 1/p`, `‖K_N ⋆ f‖_{L^q} ≤ N^{d(1/p − 1/q)} ‖𝓕⁻ m‖_{L^s} ‖f‖_{L^p}`. -/
theorem eLpNorm_convolution_scaledKernel_le (m : 𝓢(V, ℂ)) {N : ℝ} (hN : 0 < N) {f : V → ℂ}
    (hf : AEStronglyMeasurable f volume) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    eLpNorm ((scaledKernel m hN : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) q volume ≤
      ENNReal.ofReal (N ^ ((Module.finrank ℝ V : ℝ) * ((p⁻¹).toReal - (q⁻¹).toReal))) *
        eLpNorm ((𝓕⁻ m : 𝓢(V, ℂ)) : V → ℂ) (1 + q⁻¹ - p⁻¹)⁻¹ volume * eLpNorm f p volume := by
  set s : ℝ≥0∞ := (1 + q⁻¹ - p⁻¹)⁻¹ with hs
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one (hp.trans hpq)).ne'
  have hpinv : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
  have hqp : q⁻¹ ≤ p⁻¹ := ENNReal.inv_le_inv.mpr hpq
  have hpinv_top : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hp0
  have hqinv_top : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hq0
  have hsinv : s⁻¹ = 1 + q⁻¹ - p⁻¹ := by rw [hs, inv_inv]
  have hs1 : 1 ≤ s := by
    rw [← ENNReal.inv_le_one, hsinv, tsub_le_iff_right]
    gcongr
  have hrel : p⁻¹ + s⁻¹ = 1 + q⁻¹ := by
    rw [hsinv]
    exact add_tsub_cancel_of_le (hpinv.trans le_self_add)
  have hst : (1 / s).toReal = 1 + (q⁻¹).toReal - (p⁻¹).toReal := by
    rw [one_div, hsinv, ENNReal.toReal_sub_of_le (hpinv.trans le_self_add)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hqinv_top⟩),
      ENNReal.toReal_add ENNReal.one_ne_top hqinv_top, ENNReal.toReal_one]
  have hyoung := YoungConvolution.eLpNorm_convolution_mulC_le volume
    (scaledKernel m hN).continuous.aestronglyMeasurable hf hp hs1 hrel
  rw [eLpNorm_scaledKernel m hN s, hst] at hyoung
  refine hyoung.trans (le_of_eq ?_)
  congr 3
  ring_nf

/-- **Reproducing identity**: if `m̃ · m = m` pointwise (e.g. `m̃ = 1` on the support of `m`), the
scaled kernels satisfy `K̃_N ⋆ K_N = K_N`. -/
theorem convolution_scaledKernel_eq_of_mul_eq {m₁ m₂ : 𝓢(V, ℂ)} (h : ∀ ξ, m₁ ξ * m₂ ξ = m₂ ξ)
    {N : ℝ} (hN : 0 < N) :
    (scaledKernel m₁ hN : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        (scaledKernel m₂ hN : V → ℂ) = (scaledKernel m₂ hN : V → ℂ) := by
  set K₁ := scaledKernel m₁ hN with hK₁
  set K₂ := scaledKernel m₂ hN with hK₂
  set g : V → ℂ := (K₁ : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (K₂ : V → ℂ) with hg
  have hg_cont : Continuous g := by
    refine BddAbove.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℂ ℂ) ?_
      K₁.integrable K₂.continuous
    exact ⟨SchwartzMap.seminorm ℝ 0 0 K₂, fun x ⟨y, hy⟩ ↦ hy ▸ norm_le_seminorm ℝ K₂ y⟩
  have hg_int : Integrable g := K₁.integrable.integrable_convolution _ K₂.integrable
  have hFg : 𝓕 g = 𝓕 (K₂ : V → ℂ) := by
    funext ξ
    rw [hg, Real.fourier_mul_convolution_eq K₁.integrable K₂.integrable, fourier_scaledKernel,
      fourier_scaledKernel, h]
  have hFK₂ : Integrable (𝓕 (K₂ : V → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 K₂).integrable
  calc g = 𝓕⁻ (𝓕 g) := (hg_cont.fourierInv_fourier_eq hg_int (hFg ▸ hFK₂)).symm
    _ = 𝓕⁻ (𝓕 (K₂ : V → ℂ)) := by rw [hFg]
    _ = (K₂ : V → ℂ) := K₂.continuous.fourierInv_fourier_eq K₂.integrable hFK₂

end FourierSchwartz

end
