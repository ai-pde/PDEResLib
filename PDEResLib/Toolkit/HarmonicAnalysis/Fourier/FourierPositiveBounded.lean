import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.FourierL2Integrable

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
and using monotone convergence gives the claim.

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
  rw [Complex.ofReal_exp]
  push_cast
  ring_nf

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
  have h : 𝓕⁻ (gaussianFn V b) = fun x ↦
      ((Real.pi / b) ^ (Module.finrank ℝ V / 2 : ℝ) : ℝ) * gaussianFn V (Real.pi ^ 2 / b) x := by
    funext x
    exact fourierInv_gaussianFn hb x
  rw [h]
  exact (integrable_gaussianFn (by positivity)).const_mul _

/-- `∫ |𝓕⁻G_b| = 1` (`= G_b(0)`). -/
theorem integral_norm_fourierInv_gaussianFn {b : ℝ} (hb : 0 < b) :
    ∫ x : V, ‖𝓕⁻ (gaussianFn V b) x‖ = 1 := by
  have h : (fun x : V ↦ ‖𝓕⁻ (gaussianFn V b) x‖) = fun x ↦
      (Real.pi / b) ^ (Module.finrank ℝ V / 2 : ℝ) * Real.exp (-(Real.pi ^ 2 / b) * ‖x‖ ^ 2) := by
    funext x
    exact norm_fourierInv_gaussianFn hb x
  rw [h, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  have hπ : 0 < Real.pi := Real.pi_pos
  have : Real.pi / b * (Real.pi / (Real.pi ^ 2 / b)) = 1 := by
    field_simp
  rw [this, Real.one_rpow]

/-- The inverse Fourier integral only depends on the a.e.-class of the function. -/
theorem fourierInv_congr_ae {F G : V → ℂ} (h : F =ᵐ[volume] G) (x : V) : 𝓕⁻ F x = 𝓕⁻ G x := by
  rw [Real.fourierInv_eq_fourier_comp_neg, Real.fourierInv_eq_fourier_comp_neg]
  refine Real.fourier_congr_ae ?_ x
  exact (Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving.ae_eq_comp h

/-- **Plancherel pairing with a Gaussian**: for `f ∈ L²(V)` and `b > 0`,
`∫ conj(𝓕f) G_b = ∫ conj(f) 𝓕⁻G_b`. -/
theorem integral_fourier_mul_gaussianFn (f : Lp ℂ 2 (volume : Measure V)) {b : ℝ} (hb : 0 < b) :
    ∫ ξ, (starRingEnd ℂ) (((𝓕 f : Lp ℂ 2 (volume : Measure V)) : V → ℂ) ξ) * gaussianFn V b ξ =
      ∫ x, (starRingEnd ℂ) ((f : V → ℂ) x) * 𝓕⁻ (gaussianFn V b) x := by
  have h1 : inner ℂ (𝓕 f) (gaussianLp hb) = inner ℂ f (𝓕⁻ (gaussianLp hb)) := by
    have h := Lp.inner_fourier_eq f (𝓕⁻ (gaussianLp hb))
    rw [fourier_fourierInv_eq] at h
    exact h
  rw [L2.inner_def, L2.inner_def] at h1
  have h2 : ∫ ξ, inner ℂ (((𝓕 f : Lp ℂ 2 (volume : Measure V)) : V → ℂ) ξ)
      ((gaussianLp hb : Lp ℂ 2 (volume : Measure V)) ξ) =
      ∫ ξ, (starRingEnd ℂ) (((𝓕 f : Lp ℂ 2 (volume : Measure V)) : V → ℂ) ξ) *
        gaussianFn V b ξ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_gaussianLp hb] with ξ hξ
    rw [hξ]
    simp [RCLike.inner_apply, mul_comm]
  have h3 : ∫ x, inner ℂ ((f : V → ℂ) x)
      (((𝓕⁻ (gaussianLp hb) : Lp ℂ 2 (volume : Measure V)) : V → ℂ) x) =
      ∫ x, (starRingEnd ℂ) ((f : V → ℂ) x) * 𝓕⁻ (gaussianFn V b) x := by
    refine integral_congr_ae ?_
    have hint : Integrable ((gaussianLp hb : Lp ℂ 2 (volume : Measure V)) : V → ℂ) :=
      (integrable_gaussianFn hb).congr (coeFn_gaussianLp hb).symm
    have hae := FourierL2.coeFn_fourierInv_ae_eq (gaussianLp hb) hint
    filter_upwards [hae] with x hx
    rw [hx, fourierInv_congr_ae (coeFn_gaussianLp hb) x]
    simp [RCLike.inner_apply, mul_comm]
  rw [← h2, ← h3]
  exact h1

/-- **Gaussian-damped bound**: if `𝓕f = φ ≥ 0` a.e. and `f` has a representative bounded by `M`,
then `∫ 𝓕f(ξ) e^{−b‖ξ‖²} dξ ≤ M` for every `b > 0`. -/
theorem lintegral_enorm_fourier_mul_gaussian_le {f : Lp ℂ 2 (volume : Measure V)} {φ : V → ℝ}
    (hφ : ∀ ξ, 0 ≤ φ ξ)
    (hf : ((𝓕 f : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume] fun ξ ↦ (φ ξ : ℂ))
    {g : V → ℂ} (hg : (f : V → ℂ) =ᵐ[volume] g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) {b : ℝ}
    (hb : 0 < b) :
    ∫⁻ ξ, ‖((𝓕 f : Lp ℂ 2 (volume : Measure V)) : V → ℂ) ξ‖ₑ *
      ENNReal.ofReal (Real.exp (-b * ‖ξ‖ ^ 2)) ≤ ENNReal.ofReal M := by
  set F : V → ℂ := ((𝓕 f : Lp ℂ 2 (volume : Measure V)) : V → ℂ) with hF
  set ψ : V → ℝ := fun ξ ↦ φ ξ * Real.exp (-b * ‖ξ‖ ^ 2) with hψ
  have hψ0 : ∀ ξ, 0 ≤ ψ ξ := fun ξ ↦ mul_nonneg (hφ ξ) (Real.exp_pos _).le
  -- the complex integrand `conj(F) G_b` equals `ψ` a.e.
  have hae : (fun ξ ↦ (starRingEnd ℂ) (F ξ) * gaussianFn V b ξ) =ᵐ[volume]
      fun ξ ↦ ((ψ ξ : ℝ) : ℂ) := by
    filter_upwards [hf] with ξ hξ
    rw [hξ, gaussianFn_eq_ofReal, Complex.conj_ofReal]
    simp only [hψ]
    push_cast
    ring
  -- integrability of `ψ`
  have hint : Integrable ψ := by
    have h := L2.integrable_inner (𝕜 := ℂ) (𝓕 f) (gaussianLp hb)
    have h' : Integrable fun ξ ↦ ((ψ ξ : ℝ) : ℂ) := by
      refine h.congr ?_
      filter_upwards [hae, coeFn_gaussianLp hb] with ξ h1 h2
      rw [← h1, h2]
      simp only [hF, RCLike.inner_apply]
      ring
    have h'' := h'.re
    refine h''.congr (Eventually.of_forall fun ξ ↦ ?_)
    simp
  -- LHS as `ofReal (∫ ψ)`
  have hL : ∫⁻ ξ, ‖F ξ‖ₑ * ENNReal.ofReal (Real.exp (-b * ‖ξ‖ ^ 2)) =
      ENNReal.ofReal (∫ ξ, ψ ξ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hψ0)]
    refine lintegral_congr_ae ?_
    filter_upwards [hf] with ξ hξ
    rw [hξ, hψ]
    simp only
    rw [ENNReal.ofReal_mul (hφ ξ), ← Real.eNorm_eq_ofReal (hφ ξ), ← ofReal_norm, ← ofReal_norm,
      Complex.norm_real]
  -- `∫ ψ = Re ∫ conj(f) 𝓕⁻G_b ≤ M`
  have hR : ∫ ξ, ψ ξ ≤ M := by
    have h1 : ((∫ ξ, ψ ξ : ℝ) : ℂ) =
        ∫ x, (starRingEnd ℂ) ((f : V → ℂ) x) * 𝓕⁻ (gaussianFn V b) x := by
      rw [← integral_fourier_mul_gaussianFn f hb, ← integral_complex_ofReal]
      exact (integral_congr_ae hae).symm
    have h2 : ‖∫ x, (starRingEnd ℂ) ((f : V → ℂ) x) * 𝓕⁻ (gaussianFn V b) x‖ ≤
        ∫ x, M * ‖𝓕⁻ (gaussianFn V b) x‖ := by
      refine norm_integral_le_of_norm_le ((integrable_fourierInv_gaussianFn hb).norm.const_mul M) ?_
      filter_upwards [hg] with x hx
      rw [norm_mul, RCLike.norm_conj, hx]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
    rw [integral_const_mul, integral_norm_fourierInv_gaussianFn hb, mul_one] at h2
    have h3 : ∫ ξ, ψ ξ ≤ ‖((∫ ξ, ψ ξ : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real]
      exact le_abs_self _
    rw [h1] at h3
    exact h3.trans h2
  rw [hL]
  exact ENNReal.ofReal_le_ofReal hR

/-- **Bounded functions of positive type have integrable Fourier transform**: if `f ∈ L²(V)`,
`𝓕f = φ ≥ 0` a.e., and `f` has a representative `g` with `‖g‖ ≤ M` everywhere, then
`∫ |𝓕f| dξ ≤ M`; in particular `𝓕f ∈ L¹`. -/
theorem lintegral_enorm_fourier_le_of_bounded {f : Lp ℂ 2 (volume : Measure V)} {φ : V → ℝ}
    (hφ : ∀ ξ, 0 ≤ φ ξ)
    (hf : ((𝓕 f : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume] fun ξ ↦ (φ ξ : ℂ))
    {g : V → ℂ} (hg : (f : V → ℂ) =ᵐ[volume] g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) :
    ∫⁻ ξ, ‖((𝓕 f : Lp ℂ 2 (volume : Measure V)) : V → ℂ) ξ‖ₑ ≤ ENNReal.ofReal M := by
  set F : V → ℂ := ((𝓕 f : Lp ℂ 2 (volume : Measure V)) : V → ℂ) with hF
  set G : ℕ → V → ℝ≥0∞ := fun n ξ ↦
    ‖F ξ‖ₑ * ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1)) * ‖ξ‖ ^ 2)) with hG
  have hmeas : ∀ n, AEMeasurable (G n) volume := fun n ↦
    (Lp.aestronglyMeasurable _).eNorm.mul
      (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable
  have hmono : ∀ ξ, Monotone fun n ↦ G n ξ := by
    intro ξ n m hnm
    simp only [hG]
    refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) zero_le
    have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
    nlinarith [sq_nonneg ‖ξ‖]
  have htend : ∀ ξ, Tendsto (fun n ↦ G n ξ) atTop (𝓝 (‖F ξ‖ₑ)) := by
    intro ξ
    have h1 : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1)) * ‖ξ‖ ^ 2) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg.mul_const (‖ξ‖ ^ 2)
      simpa using this
    have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1)) * ‖ξ‖ ^ 2)))
        atTop (𝓝 1) := by
      have := ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto 0).comp h1)
      simpa using this
    have h3 := ENNReal.Tendsto.const_mul (a := ‖F ξ‖ₑ) h2 (Or.inl one_ne_zero)
    rw [mul_one] at h3
    exact h3
  have hlim := lintegral_tendsto_of_tendsto_of_monotone hmeas (Eventually.of_forall hmono)
    (Eventually.of_forall htend)
  refine le_of_tendsto' hlim fun n ↦ ?_
  exact lintegral_enorm_fourier_mul_gaussian_le hφ hf hg hM (by positivity)

end FourierPositiveBounded

end
