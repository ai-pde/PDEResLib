import PDEResLib.Toolkit.HarmonicAnalysis.Schwartz.SchwartzComplexGaussian
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.FourierL2Integrable
import PDEResLib.Toolkit.HarmonicAnalysis.Schwartz.FourierTransformSchwartz
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The Fourier transform of `|x|^{−α}` (`0 < α < d`) as a tempered distribution

On a finite-dimensional real inner product space `V` of dimension `d`, for `0 < α < d`, the
locally integrable function `|x|^{−α}` (polynomially bounded at infinity) defines a tempered
distribution, and so does `|ξ|^{α−d}`. The distributional Fourier transform of `|x|^{−α}` is,
by definition, the functional `φ ↦ ∫ |x|^{−α} 𝓕φ(x) dx` on Schwartz functions. We prove
(`RieszPotentialFT.integral_norm_rpow_neg_mul_fourier`) that for every `φ ∈ 𝓢(V, ℂ)`

`∫ |x|^{−α} 𝓕φ(x) dx = π^{α − d/2} Γ((d−α)/2)/Γ(α/2) ∫ |ξ|^{α−d} φ(ξ) dξ`,

i.e. `𝓕(|x|^{−α}) = π^{α−d/2} Γ((d−α)/2)/Γ(α/2) |ξ|^{α−d}` in `𝓢'(V)`, for Mathlib's convention
`𝓕f(ξ) = ∫ e^{−2πi⟨x,ξ⟩} f(x) dx`. In the convention `f̂(ξ) = ∫ e^{−i x·ξ} f(x) dx`
(`FourierSchwartz.unnormalizedFT`) the constant becomes `2^{d−α} π^{d/2} Γ((d−α)/2)/Γ(α/2)`
(`integral_norm_rpow_neg_mul_unnormalizedFT`).

The proof is the classical Gamma-function subordination
`|x|^{−α} = Γ(α/2)⁻¹ ∫_0^∞ t^{α/2−1} e^{−t|x|²} dt`, Fubini, the Gaussian Fourier transform
`𝓕(e^{−t|x|²}) = (π/t)^{d/2} e^{−π²|ξ|²/t}`, Fubini again, and the Gamma integral
`∫_0^∞ t^{γ−1} e^{−c/t} dt = c^{γ} Γ(−γ)` (`γ = (α−d)/2 < 0`).
-/

open Real MeasureTheory Set SchwartzMap Metric
open scoped FourierTransform ENNReal

noncomputable section

namespace RieszPotentialFT

/-! ### Gamma-function integrals on `(0, ∞)` -/

/-- `∫_0^∞ t^{β−1} e^{−tu} dt = Γ(β) u^{−β}` for `β, u > 0`. -/
theorem integral_rpow_mul_exp_neg_mul {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * Real.exp (-(t * u)) = Real.Gamma β * u ^ (-β) := by
  simp_rw [mul_comm _ u]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hβ hu, one_div, Real.inv_rpow hu.le,
    ← Real.rpow_neg hu.le, mul_comm]

/-- Integrability of `t^{β−1} e^{−tu}` on `(0, ∞)`. -/
theorem integrableOn_rpow_mul_exp_neg_mul {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    IntegrableOn (fun t : ℝ ↦ t ^ (β - 1) * Real.exp (-(t * u))) (Ioi 0) := by
  simpa [mul_comm u] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (s := β - 1) (by linarith) one_pos hu

/-- The integrand of `∫_0^∞ t^{γ−1} e^{−c/t} dt` after the substitution `t = 1/x`. -/
theorem rpow_mul_exp_neg_div_comp_inv {γ c : ℝ} {x : ℝ} (hx : 0 < x) :
    (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) •
    ((x ^ (-1 : ℝ)) ^ (γ - 1) * Real.exp (-(c / x ^ (-1 : ℝ)))) =
      x ^ (-γ - 1) * Real.exp (-(x * c)) := by
  rw [smul_eq_mul, abs_neg, abs_one, one_mul, ← Real.rpow_mul hx.le, Real.rpow_neg_one,
    div_inv_eq_mul, ← mul_assoc, ← Real.rpow_add hx, mul_comm c x]
  congr 2
  ring

/-- `∫_0^∞ t^{γ−1} e^{−c/t} dt = Γ(−γ) c^{γ}` for `γ < 0`, `c > 0`. -/
theorem integral_rpow_mul_exp_neg_div {γ c : ℝ} (hγ : γ < 0) (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), t ^ (γ - 1) * Real.exp (-(c / t)) = Real.Gamma (-γ) * c ^ γ := by
  rw [← integral_comp_rpow_Ioi (fun t : ℝ ↦ t ^ (γ - 1) * Real.exp (-(c / t))) (p := -1)
    (by norm_num), setIntegral_congr_fun measurableSet_Ioi
      (fun x hx ↦ rpow_mul_exp_neg_div_comp_inv hx)]
  simpa using integral_rpow_mul_exp_neg_mul (neg_pos.2 hγ) hc

/-- Integrability of `t^{γ−1} e^{−c/t}` on `(0, ∞)` for `γ < 0`, `c > 0`. -/
theorem integrableOn_rpow_mul_exp_neg_div {γ c : ℝ} (hγ : γ < 0) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) * Real.exp (-(c / t))) (Ioi 0) := by
  rw [← integrableOn_Ioi_comp_rpow_iff _ (p := -1) (by norm_num)]
  exact (integrableOn_rpow_mul_exp_neg_mul (neg_pos.2 hγ) hc).congr_fun
    (fun x hx ↦ (rpow_mul_exp_neg_div_comp_inv hx).symm) measurableSet_Ioi

/-! ### `|x|^{−a}` against Schwartz functions -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `|x|^{−a}` is integrable on every ball `B(0,R)` when `a < d`. -/
theorem integrableOn_norm_rpow_neg_ball [Nontrivial V] {a : ℝ} (ha : a < Module.finrank ℝ V)
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : V ↦ ‖x‖ ^ (-a)) (ball (0 : V) R) := by
  rw [integrableOn_fun_norm_addHaar (μ := volume) (f := fun y : ℝ ↦ y ^ (-a))]
  refine ((intervalIntegral.integrableOn_Ioo_rpow_iff hR).2
    (by linarith : -1 < (Module.finrank ℝ V : ℝ) - 1 + -a)).congr_fun (fun y hy ↦ ?_)
    measurableSet_Ioo
  rw [smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_add hy.1, Nat.cast_pred Module.finrank_pos]

/-- `|x|^{−a}` is locally integrable for `a < d` (so it defines a tempered distribution when
moreover `a ≥ 0`). -/
theorem locallyIntegrable_norm_rpow_neg [Nontrivial V] {a : ℝ} (had : a < Module.finrank ℝ V) :
    LocallyIntegrable (fun x : V ↦ ‖x‖ ^ (-a)) volume := by
  refine locallyIntegrable_iff.2 fun K hK ↦ ?_
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.subset_ball_lt 0 (0 : V)
  exact (integrableOn_norm_rpow_neg_ball had hR0).mono_set hR

/-- `|x|^{−a} |ψ(x)|` is integrable for `0 ≤ a < d` and Schwartz `ψ`. -/
theorem integrable_norm_rpow_neg_mul_schwartz [Nontrivial V] {a : ℝ} (ha0 : 0 ≤ a)
    (had : a < Module.finrank ℝ V) (ψ : 𝓢(V, ℂ)) :
    Integrable (fun x : V ↦ ‖x‖ ^ (-a) * ‖ψ x‖) := by
  have hint1 : Integrable ((ball (0 : V) 1).indicator fun x ↦
      ‖x‖ ^ (-a) * SchwartzMap.seminorm ℂ 0 0 ψ) :=
    IntegrableOn.integrable_indicator ((integrableOn_norm_rpow_neg_ball had one_pos).mul_const _)
      measurableSet_ball
  refine (hint1.add ψ.integrable.norm).mono'
    ((measurable_norm.pow_const _).mul ψ.continuous.measurable.norm).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  by_cases hx : x ∈ ball (0 : V) 1
  · rw [Set.indicator_of_mem hx]
    exact le_add_of_le_of_nonneg (by gcongr; exact ψ.norm_le_seminorm ℂ x) (norm_nonneg _)
  · rw [Set.indicator_of_notMem hx, zero_add]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by simpa using hx) (by linarith))

/-- Complex form: `|x|^{−a} ψ(x)` is integrable for `0 ≤ a < d` and Schwartz `ψ`. -/
theorem integrable_norm_rpow_neg_smul_schwartz [Nontrivial V] {a : ℝ} (ha0 : 0 ≤ a)
    (had : a < Module.finrank ℝ V) (ψ : 𝓢(V, ℂ)) :
    Integrable (fun x : V ↦ ((‖x‖ ^ (-a) : ℝ) : ℂ) * ψ x) := by
  refine (integrable_norm_rpow_neg_mul_schwartz ha0 had ψ).mono' ?_
    (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact ((Complex.measurable_ofReal.comp (measurable_norm.pow_const _)).mul
      ψ.continuous.measurable).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-! ### Fubini on `(0, ∞) × V` -/

/-- Fubini–Tonelli for `∫_0^∞ ∫_V`: the two iterated integrals agree when the integrand is
measurable, integrable in `t` for a.e. `x`, and the iterated norm integral is integrable in `x`. -/
theorem integral_integral_swap_Ioi {f : ℝ → V → ℂ}
    (hf : AEStronglyMeasurable (Function.uncurry f) ((volume.restrict (Ioi (0 : ℝ))).prod volume))
    (h1 : ∀ᵐ x : V, IntegrableOn (fun t ↦ f t x) (Ioi 0))
    (h2 : Integrable (fun x : V ↦ ∫ t in Ioi (0 : ℝ), ‖f t x‖)) :
    ∫ t in Ioi (0 : ℝ), ∫ x, f t x = ∫ x, ∫ t in Ioi (0 : ℝ), f t x :=
  integral_integral_swap ((integrable_prod_iff' hf).2 ⟨h1, h2⟩)

/-! ### The Gaussian Fourier duality -/

/-- `∫ e^{−t|x|²} 𝓕φ(x) dx = ∫ φ(ξ) (π/t)^{d/2} e^{−π²|ξ|²/t} dξ` for `t > 0`. -/
theorem integral_gaussian_mul_fourier {t : ℝ} (ht : 0 < t) (φ : 𝓢(V, ℂ)) :
    ∫ x, Complex.exp (-(t : ℂ) * ‖x‖ ^ 2) * 𝓕 (φ : V → ℂ) x =
      ∫ ξ, φ ξ * ((((π / t) ^ ((Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-π ^ 2 * ‖ξ‖ ^ 2 / t)) := by
  have htc : 0 < (t : ℂ).re := by simpa using ht
  have hG : Integrable (fun x : V ↦ Complex.exp (-(t : ℂ) * ‖x‖ ^ 2)) :=
    (ComplexGaussianSchwartz.gaussianS (t : ℂ) htc).integrable
  simp_rw [mul_comm _ (𝓕 (φ : V → ℂ) _)]
  rw [FourierL2.integral_fourier_mul_eq φ.integrable hG]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  beta_reduce
  rw [fourier_gaussian_innerProductSpace htc ξ, Complex.ofReal_cpow (div_pos Real.pi_pos ht).le]
  simp

/-! ### Assembly: `𝓕(|x|^{−α}) = C |ξ|^{α−d}` -/

/-- The constant `π^{α−d/2} Γ((d−α)/2) / Γ(α/2)`. -/
def rieszConst (d α : ℝ) : ℝ := π ^ (α - d / 2) * Real.Gamma ((d - α) / 2) / Real.Gamma (α / 2)

/-- The Riesz constant is positive for `0 < α < d`. -/
theorem rieszConst_pos {d α : ℝ} (hα : 0 < α) (hαd : α < d) : 0 < rieszConst d α := by
  unfold rieszConst
  positivity

section main

variable [Nontrivial V] {α : ℝ}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [Nontrivial V] in
/-- `(|x|²)^{−α/2} = |x|^{−α}`. -/
theorem norm_sq_rpow_neg_half (α : ℝ) (x : V) : (‖x‖ ^ 2) ^ (-(α / 2)) = ‖x‖ ^ (-α) := by
  rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  push_cast
  ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [Nontrivial V] in
/-- The first profile: `∫_0^∞ t^{α/2−1} e^{−t|x|²} dt = Γ(α/2) |x|^{−α}` for `x ≠ 0`. -/
theorem integral_profile₁ (hα : 0 < α) {x : V} (hx : x ≠ 0) :
    ∫ t in Ioi (0 : ℝ), t ^ (α / 2 - 1) * Real.exp (-(t * ‖x‖ ^ 2)) =
      Real.Gamma (α / 2) * ‖x‖ ^ (-α) := by
  have hu : 0 < ‖x‖ ^ 2 := by positivity
  rw [integral_rpow_mul_exp_neg_mul (by linarith) hu, norm_sq_rpow_neg_half]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
omit [InnerProductSpace ℝ V] in
/-- Rewriting the second profile `t^{α/2−1} (π/t)^{d/2} e^{−π²|ξ|²/t}`. -/
theorem profile₂_eq [NormedSpace ℝ V] {t : ℝ} (ht : 0 < t) (ξ : V) :
    t ^ (α / 2 - 1) * ((π / t) ^ ((Module.finrank ℝ V : ℝ) / 2) *
      Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / t))) =
    π ^ ((Module.finrank ℝ V : ℝ) / 2) *
      (t ^ ((α - Module.finrank ℝ V) / 2 - 1) * Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / t))) := by
  rw [Real.div_rpow Real.pi_pos.le ht.le, show (α - Module.finrank ℝ V) / 2 - 1 =
    α / 2 - 1 - (Module.finrank ℝ V : ℝ) / 2 by ring, Real.rpow_sub ht (α / 2 - 1)]
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
omit [InnerProductSpace ℝ V] in
/-- The second profile: for `ξ ≠ 0`,
`∫_0^∞ t^{α/2−1} (π/t)^{d/2} e^{−π²|ξ|²/t} dt = π^{d/2} Γ((d−α)/2) π^{α−d} |ξ|^{α−d}`. -/
theorem integral_profile₂ [NormedSpace ℝ V] (hαd : α < Module.finrank ℝ V) {ξ : V} (hξ : ξ ≠ 0) :
    ∫ t in Ioi (0 : ℝ), t ^ (α / 2 - 1) * ((π / t) ^ ((Module.finrank ℝ V : ℝ) / 2) *
      Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / t))) =
    π ^ ((Module.finrank ℝ V : ℝ) / 2) * (Real.Gamma (((Module.finrank ℝ V : ℝ) - α) / 2) *
      (π ^ (α - Module.finrank ℝ V) * ‖ξ‖ ^ (α - Module.finrank ℝ V))) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ profile₂_eq ht ξ), integral_const_mul,
    integral_rpow_mul_exp_neg_div (by linarith) (by positivity), ← mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), ← Real.mul_rpow Real.pi_pos.le (norm_nonneg _)]
  congr 3 <;> push_cast <;> ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
omit [InnerProductSpace ℝ V] in
/-- The heat-kernel profile on the Fourier side is integrable in time for `ξ ≠ 0`. -/
theorem integrableOn_profile₂ [NormedSpace ℝ V]
    (hαd : α < Module.finrank ℝ V) {ξ : V} (hξ : ξ ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ t ^ (α / 2 - 1) * ((π / t) ^ ((Module.finrank ℝ V : ℝ) / 2) *
      Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / t)))) (Ioi 0) :=
  IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp_neg_div (by linarith)
    (by positivity : 0 < π ^ 2 * ‖ξ‖ ^ 2)).const_mul _) (fun _ ht ↦ (profile₂_eq ht ξ).symm)
    measurableSet_Ioi

/-- The first integrand `f₁(t, x) = t^{α/2−1} e^{−t|x|²} 𝓕φ(x)`. -/
def f₁ (α : ℝ) (φ : 𝓢(V, ℂ)) (t : ℝ) (x : V) : ℂ :=
  ((t ^ (α / 2 - 1) * Real.exp (-(t * ‖x‖ ^ 2)) : ℝ) : ℂ) * 𝓕 (φ : V → ℂ) x

/-- The second integrand `f₂(t, ξ) = t^{α/2−1} (π/t)^{d/2} e^{−π²|ξ|²/t} φ(ξ)`. -/
def f₂ (α : ℝ) (φ : 𝓢(V, ℂ)) (t : ℝ) (ξ : V) : ℂ :=
  ((t ^ (α / 2 - 1) * ((π / t) ^ ((Module.finrank ℝ V : ℝ) / 2) *
    Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / t))) : ℝ) : ℂ) * φ ξ

omit [Nontrivial V] in
/-- The Fourier transform of a Schwartz function is continuous. -/
theorem continuous_fourier_schwartz (φ : 𝓢(V, ℂ)) : Continuous (𝓕 (φ : V → ℂ)) :=
  (𝓕 φ : 𝓢(V, ℂ)).continuous

omit [Nontrivial V] in
/-- The integrand `f₁` is almost everywhere strongly measurable in both variables. -/
theorem aestronglyMeasurable_f₁ (α : ℝ) (φ : 𝓢(V, ℂ)) :
    AEStronglyMeasurable (Function.uncurry (f₁ α φ))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  refine Measurable.aestronglyMeasurable ?_
  unfold f₁ Function.uncurry
  refine Measurable.mul ?_ ((continuous_fourier_schwartz φ).measurable.comp measurable_snd)
  fun_prop

omit [Nontrivial V] in
/-- The integrand `f₂` is almost everywhere strongly measurable in both variables. -/
theorem aestronglyMeasurable_f₂ (α : ℝ) (φ : 𝓢(V, ℂ)) :
    AEStronglyMeasurable (Function.uncurry (f₂ α φ))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  refine Measurable.aestronglyMeasurable ?_
  unfold f₂ Function.uncurry
  fun_prop

omit [Nontrivial V] in
/-- Subordination: `|x|^{−α} 𝓕φ(x) = Γ(α/2)⁻¹ ∫_0^∞ f₁(t, x) dt` for `x ≠ 0`. -/
theorem integral_f₁_eq (hα : 0 < α) (φ : 𝓢(V, ℂ)) {x : V} (hx : x ≠ 0) :
    ∫ t in Ioi (0 : ℝ), f₁ α φ t x =
      ((Real.Gamma (α / 2) : ℝ) : ℂ) * (((‖x‖ ^ (-α) : ℝ) : ℂ) * 𝓕 (φ : V → ℂ) x) := by
  unfold f₁
  rw [integral_mul_const, integral_complex_ofReal, integral_profile₁ hα hx]
  push_cast
  ring

omit [Nontrivial V] in
/-- The time integral of `‖f₁‖`, computed with the Gamma function. -/
theorem integral_norm_f₁_eq (hα : 0 < α) (φ : 𝓢(V, ℂ)) {x : V} (hx : x ≠ 0) :
    ∫ t in Ioi (0 : ℝ), ‖f₁ α φ t x‖ =
      Real.Gamma (α / 2) * (‖x‖ ^ (-α) * ‖𝓕 (φ : V → ℂ) x‖) := by
  have e : ∀ t ∈ Ioi (0 : ℝ), ‖f₁ α φ t x‖ =
      (t ^ (α / 2 - 1) * Real.exp (-(t * ‖x‖ ^ 2))) * ‖𝓕 (φ : V → ℂ) x‖ := fun t (ht : 0 < t) ↦ by
    rw [f₁, norm_mul, Complex.norm_of_nonneg (by positivity)]
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_mul_const, integral_profile₁ hα hx]
  ring

omit [Nontrivial V] in
/-- The integrand `f₁` is integrable in time for `x ≠ 0`. -/
theorem integrableOn_f₁ (hα : 0 < α) (φ : 𝓢(V, ℂ)) {x : V} (hx : x ≠ 0) :
    IntegrableOn (fun t ↦ f₁ α φ t x) (Ioi 0) := by
  have hu : 0 < ‖x‖ ^ 2 := by positivity
  exact ((integrableOn_rpow_mul_exp_neg_mul (by linarith) hu).ofReal).mul_const _

/-- First Fubini. -/
theorem swap_f₁ (hα : 0 < α) (hαd : α < Module.finrank ℝ V) (φ : 𝓢(V, ℂ)) :
    ∫ x, ∫ t in Ioi (0 : ℝ), f₁ α φ t x = ∫ t in Ioi (0 : ℝ), ∫ x, f₁ α φ t x := by
  refine (integral_integral_swap_Ioi (aestronglyMeasurable_f₁ α φ) ?_ ?_).symm
  · filter_upwards [Measure.ae_ne (volume : Measure V) 0] with x hx
    exact integrableOn_f₁ hα φ hx
  · refine ((integrable_norm_rpow_neg_mul_schwartz hα.le hαd (𝓕 φ)).const_mul
      (Real.Gamma (α / 2))).congr ?_
    filter_upwards [Measure.ae_ne (volume : Measure V) 0] with x hx
    exact (integral_norm_f₁_eq hα φ hx).symm

omit [Nontrivial V] in
/-- The inner `x`-integral of `f₁`, by the Gaussian Fourier duality. -/
theorem integral_f₁_x (φ : 𝓢(V, ℂ)) {t : ℝ} (ht : 0 < t) :
    ∫ x, f₁ α φ t x = ∫ ξ, f₂ α φ t ξ := by
  have e1 : (fun x ↦ f₁ α φ t x) = fun x ↦ ((t ^ (α / 2 - 1) : ℝ) : ℂ) *
      (Complex.exp (-(t : ℂ) * ‖x‖ ^ 2) * 𝓕 (φ : V → ℂ) x) := by
    funext x
    unfold f₁
    push_cast
    ring_nf
  rw [e1, integral_const_mul, integral_gaussian_mul_fourier ht φ, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  unfold f₂
  push_cast
  ring_nf

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- The time integral of `‖f₂‖`, computed with the Gamma function. -/
theorem integral_norm_f₂_eq (hαd : α < Module.finrank ℝ V) (φ : 𝓢(V, ℂ)) {ξ : V} (hξ : ξ ≠ 0) :
    ∫ t in Ioi (0 : ℝ), ‖f₂ α φ t ξ‖ =
      (π ^ ((Module.finrank ℝ V : ℝ) / 2) * (Real.Gamma (((Module.finrank ℝ V : ℝ) - α) / 2) *
        π ^ (α - Module.finrank ℝ V))) * (‖ξ‖ ^ (-((Module.finrank ℝ V : ℝ) - α)) * ‖φ ξ‖) := by
  have e : ∀ t ∈ Ioi (0 : ℝ), ‖f₂ α φ t ξ‖ =
      (t ^ (α / 2 - 1) * ((π / t) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / t)))) * ‖φ ξ‖ := fun t (ht : 0 < t) ↦ by
    rw [f₂, norm_mul, Complex.norm_of_nonneg (by positivity)]
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_mul_const, integral_profile₂ hαd hξ,
    neg_sub]
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- The integrand `f₂` is integrable in time for `ξ ≠ 0`. -/
theorem integrableOn_f₂ (hαd : α < Module.finrank ℝ V) (φ : 𝓢(V, ℂ)) {ξ : V} (hξ : ξ ≠ 0) :
    IntegrableOn (fun t ↦ f₂ α φ t ξ) (Ioi 0) :=
  ((integrableOn_profile₂ hαd hξ).ofReal).mul_const _

/-- Second Fubini. -/
theorem swap_f₂ (hα : 0 < α) (hαd : α < Module.finrank ℝ V) (φ : 𝓢(V, ℂ)) :
    ∫ t in Ioi (0 : ℝ), ∫ ξ, f₂ α φ t ξ = ∫ ξ, ∫ t in Ioi (0 : ℝ), f₂ α φ t ξ := by
  refine integral_integral_swap_Ioi (aestronglyMeasurable_f₂ α φ) ?_ ?_
  · filter_upwards [Measure.ae_ne (volume : Measure V) 0] with ξ hξ
    exact integrableOn_f₂ hαd φ hξ
  · exact ((integrable_norm_rpow_neg_mul_schwartz (by linarith) (by linarith) φ).const_mul
      _).congr ((Measure.ae_ne (volume : Measure V) 0).mono fun ξ hξ ↦
        (integral_norm_f₂_eq hαd φ hξ).symm)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- The inner `t`-integral of `f₂`. -/
theorem integral_f₂_t (hαd : α < Module.finrank ℝ V) (φ : 𝓢(V, ℂ)) {ξ : V} (hξ : ξ ≠ 0) :
    ∫ t in Ioi (0 : ℝ), f₂ α φ t ξ =
      ((π ^ ((Module.finrank ℝ V : ℝ) / 2) * (Real.Gamma (((Module.finrank ℝ V : ℝ) - α) / 2) *
        π ^ (α - Module.finrank ℝ V)) : ℝ) : ℂ) *
        (((‖ξ‖ ^ (α - Module.finrank ℝ V) : ℝ) : ℂ) * φ ξ) := by
  unfold f₂
  rw [integral_mul_const, integral_complex_ofReal, integral_profile₂ hαd hξ]
  push_cast
  ring

/-- **The Fourier transform of `|x|^{−α}`** (`0 < α < d`), as a tempered distribution: for every
Schwartz function `φ`,
`∫ |x|^{−α} 𝓕φ(x) dx = π^{α−d/2} Γ((d−α)/2)/Γ(α/2) ∫ |ξ|^{α−d} φ(ξ) dξ`. -/
theorem integral_norm_rpow_neg_mul_fourier (hα : 0 < α) (hαd : α < Module.finrank ℝ V)
    (φ : 𝓢(V, ℂ)) :
    ∫ x, ((‖x‖ ^ (-α) : ℝ) : ℂ) * 𝓕 (φ : V → ℂ) x =
      ((rieszConst (Module.finrank ℝ V) α : ℝ) : ℂ) *
        ∫ ξ, ((‖ξ‖ ^ (α - Module.finrank ℝ V) : ℝ) : ℂ) * φ ξ := by
  have hΓ : (Real.Gamma (α / 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.Gamma_pos_of_pos (half_pos hα)).ne'
  have hne := Measure.ae_ne (volume : Measure V) 0
  have h := (swap_f₁ hα hαd φ).trans ((setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
    integral_f₁_x φ ht).trans (swap_f₂ hα hαd φ))
  rw [integral_congr_ae (hne.mono fun x hx ↦ integral_f₁_eq hα φ hx),
    integral_congr_ae (hne.mono fun ξ hξ ↦ integral_f₂_t hαd φ hξ), integral_const_mul,
    integral_const_mul] at h
  rw [← mul_right_inj' hΓ, h, ← mul_assoc ((Real.Gamma (α / 2) : ℝ) : ℂ)]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  rw [rieszConst, show α - (Module.finrank ℝ V : ℝ) / 2 =
    (Module.finrank ℝ V : ℝ) / 2 + (α - Module.finrank ℝ V) by ring, Real.rpow_add Real.pi_pos]
  field_simp [Complex.ofReal_ne_zero.1 hΓ]

/-- The constant in the convention `f̂(ξ) = ∫ e^{−ix·ξ} f(x) dx`:
`C_{α,d} = 2^{d−α} π^{d/2} Γ((d−α)/2) / Γ(α/2)`. -/
def rieszConstUnnormalized (d α : ℝ) : ℝ :=
  2 ^ (d - α) * π ^ (d / 2) * Real.Gamma ((d - α) / 2) / Real.Gamma (α / 2)

/-- The unnormalized Riesz constant is positive for `0 < α < d`. -/
theorem rieszConstUnnormalized_pos {d α : ℝ} (hα : 0 < α) (hαd : α < d) :
    0 < rieszConstUnnormalized d α := by
  unfold rieszConstUnnormalized
  positivity

/-- The relation between the two normalizations of the Riesz constant. -/
theorem two_pi_rpow_mul_rieszConst (d α : ℝ) :
    (2 * π) ^ (d - α) * rieszConst d α = rieszConstUnnormalized d α := by
  unfold rieszConst rieszConstUnnormalized
  rw [Real.mul_rpow (by norm_num) Real.pi_pos.le, mul_div_assoc, mul_div_assoc, ← mul_assoc,
    mul_assoc (2 ^ (d - α)), ← Real.rpow_add Real.pi_pos]
  congr 3
  ring

omit [Nontrivial V] in
/-- Scaling bridge between the conventions: `|x|^{−α} f̂(x)` (unnormalized convention) is the
Mathlib-convention integrand evaluated at `x/(2π)`, with `|x| = |2π · (x/(2π))|`. -/
theorem norm_rpow_neg_mul_unnormalizedFT_eq (α : ℝ) (φ : 𝓢(V, ℂ)) (x : V) :
    ((‖x‖ ^ (-α) : ℝ) : ℂ) * FourierSchwartz.unnormalizedFT (φ : V → ℂ) x =
      ((‖(2 * π) • ((2 * π)⁻¹ • x)‖ ^ (-α) : ℝ) : ℂ) * 𝓕 (φ : V → ℂ) ((2 * π)⁻¹ • x) := by
  rw [FourierSchwartz.unnormalizedFT_eq, smul_inv_smul₀ (by positivity : (2 * π : ℝ) ≠ 0)]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
omit [InnerProductSpace ℝ V] in
/-- Homogeneity of the kernel: `|R y|^{−α} g(y) = R^{−α} (|y|^{−α} g(y))` for `R > 0`. -/
theorem norm_smul_rpow_neg_mul_eq [NormedSpace ℝ V]
    {R : ℝ} (hR : 0 < R) (α : ℝ) (g : V → ℂ) (y : V) :
    ((‖R • y‖ ^ (-α) : ℝ) : ℂ) * g y = ((R ^ (-α) : ℝ) : ℂ) * (((‖y‖ ^ (-α) : ℝ) : ℂ) * g y) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, Real.mul_rpow hR.le (norm_nonneg _),
    Complex.ofReal_mul, mul_assoc]

/-- `|x|^{−α} 𝓕φ(x)` is integrable for `0 ≤ α < d` and Schwartz `φ`: the pairing defining
`𝓕(|x|^{−α})` is a genuine (Bochner) integral. -/
theorem integrable_norm_rpow_neg_mul_fourier (hα : 0 ≤ α) (hαd : α < Module.finrank ℝ V)
    (φ : 𝓢(V, ℂ)) :
    Integrable (fun x : V ↦ ((‖x‖ ^ (-α) : ℝ) : ℂ) * 𝓕 (φ : V → ℂ) x) :=
  integrable_norm_rpow_neg_smul_schwartz hα hαd (𝓕 φ : 𝓢(V, ℂ))

/-- `|ξ|^{α−d} φ(ξ)` is integrable for `0 < α < d` and Schwartz `φ`. -/
theorem integrable_norm_rpow_sub_finrank_mul_schwartz (hα : 0 < α) (hαd : α < Module.finrank ℝ V)
    (φ : 𝓢(V, ℂ)) :
    Integrable (fun ξ : V ↦ ((‖ξ‖ ^ (α - Module.finrank ℝ V) : ℝ) : ℂ) * φ ξ) := by
  simpa only [neg_sub] using integrable_norm_rpow_neg_smul_schwartz (V := V)
    (a := Module.finrank ℝ V - α) (by linarith) (by linarith) φ

/-- `|x|^{−α} f̂(x)` is integrable for `0 < α < d`, `f̂` in the convention
`f̂(ξ) = ∫ e^{−ix·ξ} f(x) dx`. -/
theorem integrable_norm_rpow_neg_mul_unnormalizedFT (hα : 0 ≤ α) (hαd : α < Module.finrank ℝ V)
    (φ : 𝓢(V, ℂ)) :
    Integrable
      (fun x : V ↦ ((‖x‖ ^ (-α) : ℝ) : ℂ) * FourierSchwartz.unnormalizedFT (φ : V → ℂ) x) := by
  have hR : (0 : ℝ) < 2 * π := by positivity
  simp_rw [norm_rpow_neg_mul_unnormalizedFT_eq α φ, norm_smul_rpow_neg_mul_eq hR α (𝓕 (φ : V → ℂ))]
  exact ((integrable_norm_rpow_neg_mul_fourier hα hαd φ).const_mul _).comp_smul (inv_ne_zero hR.ne')

/-- **The Fourier transform of `|x|^{−α}` in the convention `f̂(ξ) = ∫ e^{−ix·ξ} f(x) dx`**:
`∫ |x|^{−α} f̂(x) dx = 2^{d−α} π^{d/2} Γ((d−α)/2)/Γ(α/2) ∫ |ξ|^{α−d} φ(ξ) dξ`. -/
theorem integral_norm_rpow_neg_mul_unnormalizedFT (hα : 0 < α) (hαd : α < Module.finrank ℝ V)
    (φ : 𝓢(V, ℂ)) :
    ∫ x, ((‖x‖ ^ (-α) : ℝ) : ℂ) * FourierSchwartz.unnormalizedFT (φ : V → ℂ) x =
      ((rieszConstUnnormalized (Module.finrank ℝ V) α : ℝ) : ℂ) *
        ∫ ξ, ((‖ξ‖ ^ (α - Module.finrank ℝ V) : ℝ) : ℂ) * φ ξ := by
  have hR : (0 : ℝ) < 2 * π := by positivity
  simp_rw [norm_rpow_neg_mul_unnormalizedFT_eq α φ, norm_smul_rpow_neg_mul_eq hR α (𝓕 (φ : V → ℂ))]
  rw [Measure.integral_comp_inv_smul volume (fun y ↦ (((2 * π) ^ (-α) : ℝ) : ℂ) *
      (((‖y‖ ^ (-α) : ℝ) : ℂ) * 𝓕 (φ : V → ℂ) y)) (2 * π), integral_const_mul,
    integral_norm_rpow_neg_mul_fourier hα hαd φ, Complex.real_smul, abs_of_pos (pow_pos hR _),
    ← two_pi_rpow_mul_rieszConst, sub_eq_add_neg (Module.finrank ℝ V : ℝ), Real.rpow_add hR,
    Real.rpow_natCast]
  push_cast
  ring

end main

end RieszPotentialFT

end
