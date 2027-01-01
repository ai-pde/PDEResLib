import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.FourierL2Integrable
import PDEResLib.Toolkit.MeasureTheory.Integrals.Fatou

/-!
# Bounded `L²` functions with nonnegative Fourier transform have integrable Fourier transform

Let `V` be a finite-dimensional real inner product space (e.g. `ℝᵈ`) and `f ∈ L²(V)` with `L²`
(Plancherel) Fourier transform `𝓕f` (Mathlib's normalisation `𝓕f(ξ) = ∫ e^{−2πi⟪x,ξ⟫} f(x) dx`).
If `𝓕f ≥ 0` a.e. and `f` has a representative `g` with `‖g‖ ≤ M` everywhere, then
  `∫ 𝓕f(ξ) dξ = ‖𝓕f‖_{L¹} ≤ M`     (`FourierPositiveBounded.lintegral_enorm_fourier_le_of_bounded`).
In particular `𝓕f ∈ L¹` (a Bochner-type statement: a bounded function of positive type has an
integrable Fourier transform).

The proof pairs `𝓕f` with the Gaussians `G_b(ξ) = e^{−b‖ξ‖²}`, `b > 0`. Plancherel gives
`∫ 𝓕f · G_b = ∫ f · 𝓕⁻G_b` (`integral_fourier_mul_gaussianFn`), `𝓕⁻G_b` is a positive Gaussian
with `∫ 𝓕⁻G_b = G_b(0) = 1` (`integral_norm_fourierInv_gaussianFn`), so
`∫ 𝓕f · G_b ≤ M` for every `b > 0` (`lintegral_enorm_fourier_mul_gaussian_le`); letting `b ↓ 0`
and using Fatou's lemma gives the claim.

This is the tool used to show that Sobolev embeddings `Hˢ ⊂ L^∞ ∩ C₀` fail for `s ≤ d/2`: it
suffices to produce `f ∈ Hˢ` with `𝓕f ≥ 0` and `𝓕f ∉ L¹`.
-/

open MeasureTheory FourierTransform Complex Filter Topology
open scoped ENNReal

noncomputable section

namespace FourierPositiveBounded

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable (V) in
/-- The Gaussian `ξ ↦ exp(−b‖ξ‖²)`, as a complex-valued function on `V`. -/
def gaussianFn (b : ℝ) : V → ℂ := fun ξ ↦ cexp (-(b : ℂ) * ‖ξ‖ ^ 2)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The complex Gaussian is the real Gaussian, cast to `ℂ`. -/
theorem gaussianFn_eq_ofReal (b : ℝ) (ξ : V) :
    gaussianFn V b ξ = ((Real.exp (-b * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  unfold gaussianFn
  simp

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The norm of `gaussianFn V b ξ` equals the exponential of `-b * ‖ξ‖ ^ 2`. -/
theorem norm_gaussianFn (b : ℝ) (ξ : V) : ‖gaussianFn V b ξ‖ = Real.exp (-b * ‖ξ‖ ^ 2) := by
  rw [gaussianFn_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The Gaussian is continuous. -/
theorem continuous_gaussianFn (b : ℝ) : Continuous (gaussianFn V b) := by
  unfold gaussianFn
  fun_prop

/-- If `0 < b`, then `gaussianFn V b` is integrable. -/
theorem integrable_gaussianFn {b : ℝ} (hb : 0 < b) : Integrable (gaussianFn V b) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := (b : ℂ))
    (by simpa using hb) 0 0
  refine h.congr (Eventually.of_forall fun v ↦ ?_)
  simp [gaussianFn]

/-- The Gaussian is square integrable. -/
theorem memLp_two_gaussianFn {b : ℝ} (hb : 0 < b) : MemLp (gaussianFn V b) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_gaussianFn b).aestronglyMeasurable]
  have h : (fun ξ : V ↦ ‖gaussianFn V b ξ‖ ^ 2) = fun ξ : V ↦ ‖gaussianFn V (2 * b) ξ‖ := by
    funext ξ
    rw [norm_gaussianFn, norm_gaussianFn, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [h]
  exact (integrable_gaussianFn (by positivity)).norm

/-- The Gaussian `G_b` as an element of `L²(V)`. -/
def gaussianLp {b : ℝ} (hb : 0 < b) : Lp ℂ 2 (volume : Measure V) :=
  (memLp_two_gaussianFn hb).toLp _

/-- The Gaussian in `L²` is represented by the Gaussian function. -/
theorem coeFn_gaussianLp {b : ℝ} (hb : 0 < b) :
    ((gaussianLp hb : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume] gaussianFn V b :=
  MemLp.coeFn_toLp _

/-- `𝓕⁻G_b(x) = (π/b)^{d/2} e^{−π²‖x‖²/b}`. -/
theorem fourierInv_gaussianFn {b : ℝ} (hb : 0 < b) (x : V) :
    𝓕⁻ (gaussianFn V b) x =
      ((Real.pi / b) ^ (Module.finrank ℝ V / 2 : ℝ) : ℝ) * gaussianFn V (Real.pi ^ 2 / b) x := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  have h : (fun ξ : V ↦ gaussianFn V b (-ξ)) = fun ξ : V ↦ cexp (-(b : ℂ) * ‖ξ‖ ^ 2) := by
    funext ξ
    simp [gaussianFn]
  rw [h, fourier_gaussian_innerProductSpace (by simpa using hb) x,
    Complex.ofReal_cpow (by positivity)]
  unfold gaussianFn
  push_cast
  congr 2
  ring

/-- The modulus of the inverse Fourier transform of a Gaussian. -/
theorem norm_fourierInv_gaussianFn {b : ℝ} (hb : 0 < b) (x : V) :
    ‖𝓕⁻ (gaussianFn V b) x‖ =
      (Real.pi / b) ^ (Module.finrank ℝ V / 2 : ℝ) * Real.exp (-(Real.pi ^ 2 / b) * ‖x‖ ^ 2) := by
  rw [fourierInv_gaussianFn hb, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), norm_gaussianFn]

/-- The inverse Fourier transform of a Gaussian is integrable. -/
theorem integrable_fourierInv_gaussianFn {b : ℝ} (hb : 0 < b) :
    Integrable (𝓕⁻ (gaussianFn V b)) := by
  rw [funext (fourierInv_gaussianFn hb)]
  exact (integrable_gaussianFn (by positivity)).const_mul _

/-- `∫ |𝓕⁻G_b| = 1` (`= G_b(0)`). -/
theorem integral_norm_fourierInv_gaussianFn {b : ℝ} (hb : 0 < b) :
    ∫ x : V, ‖𝓕⁻ (gaussianFn V b) x‖ = 1 := by
  have hπ : 0 < Real.pi := Real.pi_pos
  simp_rw [norm_fourierInv_gaussianFn hb]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity),
    show Real.pi / b * (Real.pi / (Real.pi ^ 2 / b)) = 1 by field_simp, Real.one_rpow]

/-- **Plancherel pairing with a Gaussian**: for `f ∈ L²(V)` and `b > 0`,
`∫ conj(𝓕f) G_b = ∫ conj(f) 𝓕⁻G_b`. -/
theorem integral_fourier_mul_gaussianFn (f : Lp ℂ 2 (volume : Measure V)) {b : ℝ} (hb : 0 < b) :
    ∫ ξ, (starRingEnd ℂ) (((𝓕 f : Lp ℂ 2 (volume : Measure V)) : V → ℂ) ξ) * gaussianFn V b ξ =
      ∫ x, (starRingEnd ℂ) ((f : V → ℂ) x) * 𝓕⁻ (gaussianFn V b) x := by
  have h1 := Lp.inner_fourier_eq f (𝓕⁻ (gaussianLp hb))
  rw [fourier_fourierInv_eq, L2.inner_def, L2.inner_def] at h1
  refine (integral_congr_ae ?_).trans (h1.trans (integral_congr_ae ?_))
  · filter_upwards [coeFn_gaussianLp hb] with ξ hξ
    rw [hξ]
    simp [RCLike.inner_apply, mul_comm]
  · filter_upwards [FourierL2.coeFn_fourierInv_ae_eq (gaussianLp hb)
      ((integrable_gaussianFn hb).congr (coeFn_gaussianLp hb).symm)] with x hx
    rw [hx, Real.fourierInv_congr_ae (coeFn_gaussianLp hb) x]
    simp [RCLike.inner_apply, mul_comm]

/-- **Gaussian-damped bound**: if `𝓕f = φ ≥ 0` a.e. and `f` has a representative bounded by `M`,
then `∫ 𝓕f(ξ) e^{−b‖ξ‖²} dξ ≤ M` for every `b > 0`. -/
theorem lintegral_enorm_fourier_mul_gaussian_le {f : Lp ℂ 2 (volume : Measure V)} {φ : V → ℝ}
    (hφ : ∀ ξ, 0 ≤ φ ξ)
    (hf : ((𝓕 f : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume] fun ξ ↦ (φ ξ : ℂ))
    {g : V → ℂ} (hg : (f : V → ℂ) =ᵐ[volume] g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) {b : ℝ}
    (hb : 0 < b) :
    ∫⁻ ξ, ‖((𝓕 f : Lp ℂ 2 (volume : Measure V)) : V → ℂ) ξ‖ₑ *
      ENNReal.ofReal (Real.exp (-b * ‖ξ‖ ^ 2)) ≤ ENNReal.ofReal M := by
  have hFm := Lp.memLp (𝓕 f)
  have hpair := integral_fourier_mul_gaussianFn f hb
  generalize ((𝓕 f : Lp ℂ 2 (volume : Measure V)) : V → ℂ) = F at hf hFm hpair ⊢
  have hint : Integrable fun ξ ↦ F ξ * gaussianFn V b ξ :=
    hFm.integrable_mul (memLp_two_gaussianFn hb)
  -- `∫ |F G_b| = ∫ conj(f) 𝓕⁻G_b`, since `F ≥ 0`
  have h1 : ((∫ ξ, ‖F ξ * gaussianFn V b ξ‖ : ℝ) : ℂ) =
      ∫ x, (starRingEnd ℂ) ((f : V → ℂ) x) * 𝓕⁻ (gaussianFn V b) x := by
    rw [← hpair, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hf] with ξ hξ
    rw [hξ, norm_mul, norm_gaussianFn, gaussianFn_eq_ofReal, Complex.conj_ofReal,
      Complex.norm_of_nonneg (hφ ξ), Complex.ofReal_mul]
  have h2 : ‖∫ x, (starRingEnd ℂ) ((f : V → ℂ) x) * 𝓕⁻ (gaussianFn V b) x‖ ≤
      ∫ x, M * ‖𝓕⁻ (gaussianFn V b) x‖ := by
    refine norm_integral_le_of_norm_le ((integrable_fourierInv_gaussianFn hb).norm.const_mul M) ?_
    filter_upwards [hg] with x hx
    rw [norm_mul, RCLike.norm_conj, hx]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  rw [integral_const_mul, integral_norm_fourierInv_gaussianFn hb, mul_one, ← h1,
    Complex.norm_real] at h2
  simp_rw [← norm_gaussianFn, ofReal_norm, ← eNorm_mul]
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hint]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans h2)

/-- **Bounded functions of positive type have integrable Fourier transform**: if `f ∈ L²(V)`,
`𝓕f = φ ≥ 0` a.e., and `f` has a representative `g` with `‖g‖ ≤ M` everywhere, then
`∫ |𝓕f| dξ ≤ M`; in particular `𝓕f ∈ L¹`. -/
theorem lintegral_enorm_fourier_le_of_bounded {f : Lp ℂ 2 (volume : Measure V)} {φ : V → ℝ}
    (hφ : ∀ ξ, 0 ≤ φ ξ)
    (hf : ((𝓕 f : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume] fun ξ ↦ (φ ξ : ℂ))
    {g : V → ℂ} (hg : (f : V → ℂ) =ᵐ[volume] g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) :
    ∫⁻ ξ, ‖((𝓕 f : Lp ℂ 2 (volume : Measure V)) : V → ℂ) ξ‖ₑ ≤ ENNReal.ofReal M := by
  refine PDEResLib.lintegral_le_of_tendsto (l := atTop) (f := fun (n : ℕ) ξ ↦
      ‖((𝓕 f : Lp ℂ 2 (volume : Measure V)) : V → ℂ) ξ‖ₑ *
        ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1)) * ‖ξ‖ ^ 2)))
    (fun n ↦ (Lp.aestronglyMeasurable _).eNorm.mul (by fun_prop)) (.of_forall fun ξ ↦ ?_)
    (.of_forall fun n ↦ lintegral_enorm_fourier_mul_gaussian_le hφ hf hg hM (by positivity))
  have h1 : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1)) * ‖ξ‖ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg.mul_const (‖ξ‖ ^ 2)
  have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1)) * ‖ξ‖ ^ 2)))
      atTop (𝓝 1) := by
    simpa using ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto 0).comp h1)
  simpa only [mul_one] using ENNReal.Tendsto.const_mul h2 (.inl one_ne_zero)

end FourierPositiveBounded

end
