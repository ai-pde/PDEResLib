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
  have h := integral_comp_mul_left_Ioi (fun x ↦ Real.exp (-x) * x ^ (β - 1)) 0 hu
  rw [mul_zero, ← Real.Gamma_eq_integral hβ, smul_eq_mul] at h
  have e : ∀ x ∈ Ioi (0 : ℝ), Real.exp (-(u * x)) * (u * x) ^ (β - 1) =
      u ^ (β - 1) * (x ^ (β - 1) * Real.exp (-(x * u))) := by
    intro x hx
    rw [Real.mul_rpow hu.le (le_of_lt hx), mul_comm x u]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul] at h
  have hpow : 0 < u ^ (β - 1) := Real.rpow_pos_of_pos hu _
  have h2 : ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * Real.exp (-(t * u)) =
      u⁻¹ * Real.Gamma β / u ^ (β - 1) := by
    rw [eq_div_iff hpow.ne', mul_comm]
    exact h
  rw [h2, Real.rpow_sub hu, Real.rpow_one, Real.rpow_neg hu.le]
  field_simp

/-- Integrability of `t^{β−1} e^{−tu}` on `(0, ∞)`. -/
theorem integrableOn_rpow_mul_exp_neg_mul {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    IntegrableOn (fun t : ℝ ↦ t ^ (β - 1) * Real.exp (-(t * u))) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun x ↦ Real.exp (-x) * x ^ (β - 1)) 0 hu).mpr
    (by rw [mul_zero]; exact Real.GammaIntegral_convergent hβ)
  have e : ∀ x ∈ Ioi (0 : ℝ), Real.exp (-(u * x)) * (u * x) ^ (β - 1) =
      u ^ (β - 1) * (x ^ (β - 1) * Real.exp (-(x * u))) := by
    intro x hx
    rw [Real.mul_rpow hu.le (le_of_lt hx), mul_comm x u]
    ring
  have h2 : IntegrableOn (fun x : ℝ ↦ u ^ (β - 1) * (x ^ (β - 1) * Real.exp (-(x * u))))
      (Ioi 0) := (integrableOn_congr_fun e measurableSet_Ioi).mp h
  have hpow : u ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hpow) _).mp h2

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
  have h := integral_comp_rpow_Ioi (fun t : ℝ ↦ t ^ (γ - 1) * Real.exp (-(c / t)))
    (p := -1) (by norm_num)
  rw [← h, setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ rpow_mul_exp_neg_div_comp_inv hx)]
  have h2 := integral_rpow_mul_exp_neg_mul (β := -γ) (u := c) (by linarith) hc
  rw [neg_neg] at h2
  have e : ∀ x : ℝ, x ^ (-γ - 1) * Real.exp (-(x * c)) = x ^ (-γ - 1) * Real.exp (-(x * c)) :=
    fun _ ↦ rfl
  exact h2

/-- Integrability of `t^{γ−1} e^{−c/t}` on `(0, ∞)` for `γ < 0`, `c > 0`. -/
theorem integrableOn_rpow_mul_exp_neg_div {γ c : ℝ} (hγ : γ < 0) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) * Real.exp (-(c / t))) (Ioi 0) := by
  rw [← integrableOn_Ioi_comp_rpow_iff _ (p := -1) (by norm_num)]
  refine (integrableOn_congr_fun (fun x hx ↦ (rpow_mul_exp_neg_div_comp_inv hx).symm)
    measurableSet_Ioi).mp ?_
  have h := integrableOn_rpow_mul_exp_neg_mul (β := -γ) (u := c) (by linarith) hc
  exact h

/-! ### `|x|^{−a}` against Schwartz functions -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `|x|^{−a}` is integrable on every ball `B(0,R)` when `a < d`. -/
theorem integrableOn_norm_rpow_neg_ball [Nontrivial V] {a : ℝ} (ha : a < Module.finrank ℝ V)
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : V ↦ ‖x‖ ^ (-a)) (ball (0 : V) R) := by
  rw [integrableOn_fun_norm_addHaar (μ := volume) (f := fun y : ℝ ↦ y ^ (-a))]
  have hd : 1 ≤ Module.finrank ℝ V := Module.finrank_pos
  have hcongr : IntegrableOn (fun y : ℝ ↦ y ^ (Module.finrank ℝ V - 1) • y ^ (-a)) (Ioo 0 R) ↔
      IntegrableOn (fun y : ℝ ↦ y ^ ((Module.finrank ℝ V : ℝ) - 1 + -a)) (Ioo 0 R) := by
    refine integrableOn_congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    simp only [smul_eq_mul]
    rw [← Real.rpow_natCast y (Module.finrank ℝ V - 1), ← Real.rpow_add hy.1, Nat.cast_sub hd,
      Nat.cast_one]
  rw [hcongr, intervalIntegral.integrableOn_Ioo_rpow_iff hR]
  linarith

/-- `|x|^{−a}` is locally integrable for `a < d` (so it defines a tempered distribution when
moreover `a ≥ 0`). -/
theorem locallyIntegrable_norm_rpow_neg [Nontrivial V] {a : ℝ} (had : a < Module.finrank ℝ V) :
    LocallyIntegrable (fun x : V ↦ ‖x‖ ^ (-a)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : V)
  rcases le_or_gt R 0 with hR0 | hR0
  · have hsub : K ⊆ ∅ := hR.trans (by rw [Metric.ball_eq_empty.mpr hR0])
    rw [Set.subset_empty_iff.mp hsub]
    exact integrableOn_empty
  · exact (integrableOn_norm_rpow_neg_ball had hR0).mono_set hR

/-- `|x|^{−a} |ψ(x)|` is integrable for `0 ≤ a < d` and Schwartz `ψ`. -/
theorem integrable_norm_rpow_neg_mul_schwartz [Nontrivial V] {a : ℝ} (ha0 : 0 ≤ a)
    (had : a < Module.finrank ℝ V) (ψ : 𝓢(V, ℂ)) :
    Integrable (fun x : V ↦ ‖x‖ ^ (-a) * ‖ψ x‖) := by
  set S := SchwartzMap.seminorm ℂ 0 0 ψ with hS_def
  have hS : ∀ x, ‖ψ x‖ ≤ S := fun x ↦ ψ.norm_le_seminorm ℂ x
  have h0 : IntegrableOn (fun x : V ↦ ‖x‖ ^ (-a) * S) (ball (0 : V) 1) :=
    (integrableOn_norm_rpow_neg_ball had one_pos).mul_const S
  have hint1 : Integrable ((ball (0 : V) 1).indicator fun x ↦ ‖x‖ ^ (-a) * S) :=
    h0.integrable_indicator measurableSet_ball
  have hint2 : Integrable (fun x ↦ ‖ψ x‖) := ψ.integrable.norm
  refine (hint1.add hint2).mono' ?_ ?_
  · exact ((measurable_norm.pow_const _).mul ψ.continuous.measurable.norm).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
    by_cases hx : x ∈ ball (0 : V) 1
    · rw [Set.indicator_of_mem hx]
      have h1 := hS x
      have h0 : 0 ≤ ‖x‖ ^ (-a) := by positivity
      nlinarith [norm_nonneg (ψ x)]
    · rw [Set.indicator_of_notMem hx, zero_add]
      rw [mem_ball, dist_zero_right, not_lt] at hx
      have h1 : ‖x‖ ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
      calc ‖x‖ ^ (-a) * ‖ψ x‖ ≤ 1 * ‖ψ x‖ := by gcongr
        _ = ‖ψ x‖ := one_mul _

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
    ∫ t in Ioi (0 : ℝ), ∫ x, f t x = ∫ x, ∫ t in Ioi (0 : ℝ), f t x := by
  have hint : Integrable (Function.uncurry f) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [integrable_prod_iff' hf]
    exact ⟨h1, h2⟩
  exact integral_integral_swap hint

/-! ### The Gaussian Fourier duality -/

/-- `∫ e^{−t|x|²} 𝓕φ(x) dx = ∫ φ(ξ) (π/t)^{d/2} e^{−π²|ξ|²/t} dξ` for `t > 0`. -/
theorem integral_gaussian_mul_fourier {t : ℝ} (ht : 0 < t) (φ : 𝓢(V, ℂ)) :
    ∫ x, Complex.exp (-(t : ℂ) * ‖x‖ ^ 2) * 𝓕 (φ : V → ℂ) x =
      ∫ ξ, φ ξ * ((((π / t) ^ ((Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-π ^ 2 * ‖ξ‖ ^ 2 / t)) := by
  have htc : 0 < (t : ℂ).re := by simpa using ht
  have hG : Integrable (fun x : V ↦ Complex.exp (-(t : ℂ) * ‖x‖ ^ 2)) :=
    (ComplexGaussianSchwartz.gaussianS (t : ℂ) htc).integrable
  have h := FourierL2.integral_fourier_mul_eq φ.integrable hG
  have e : (fun x : V ↦ Complex.exp (-(t : ℂ) * ‖x‖ ^ 2) * 𝓕 (φ : V → ℂ) x) =
      fun x ↦ 𝓕 (φ : V → ℂ) x * Complex.exp (-(t : ℂ) * ‖x‖ ^ 2) := by
    funext x; ring
  rw [e, h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  beta_reduce
  rw [fourier_gaussian_innerProductSpace htc ξ, Complex.ofReal_cpow (div_pos Real.pi_pos ht).le]
  push_cast
  rfl

/-! ### Assembly: `𝓕(|x|^{−α}) = C |ξ|^{α−d}` -/

/-- The constant `π^{α−d/2} Γ((d−α)/2) / Γ(α/2)`. -/
def rieszConst (d α : ℝ) : ℝ := π ^ (α - d / 2) * Real.Gamma ((d - α) / 2) / Real.Gamma (α / 2)

/-- The Riesz constant is positive for `0 < α < d`. -/
theorem rieszConst_pos {d α : ℝ} (hα : 0 < α) (hαd : α < d) : 0 < rieszConst d α := by
  unfold rieszConst
  have h1 := Real.Gamma_pos_of_pos (show 0 < (d - α) / 2 by linarith)
  have h2 := Real.Gamma_pos_of_pos (show 0 < α / 2 by linarith)
  have h3 : 0 < π ^ (α - d / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  positivity

/-- For almost every `x` with respect to `(volume : Measure V)`, `x` is nonzero. -/
theorem ae_ne_zero [Nontrivial V] : ∀ᵐ x ∂(volume : Measure V), x ≠ 0 := by
  rw [ae_iff]
  have h : {a : V | ¬ a ≠ 0} = {0} := by ext a; simp
  rw [h]
  exact measure_singleton 0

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
  have e2 : π ^ ((Module.finrank ℝ V : ℝ) / 2) / t ^ ((Module.finrank ℝ V : ℝ) / 2) =
      π ^ ((Module.finrank ℝ V : ℝ) / 2) * t ^ (-((Module.finrank ℝ V : ℝ) / 2)) := by
    rw [Real.rpow_neg ht.le, div_eq_mul_inv]
  rw [Real.div_rpow Real.pi_pos.le ht.le, e2]
  have e : t ^ (α / 2 - 1) * t ^ (-((Module.finrank ℝ V : ℝ) / 2)) =
      t ^ ((α - Module.finrank ℝ V) / 2 - 1) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  rw [← e]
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
  have hc : 0 < π ^ 2 * ‖ξ‖ ^ 2 := by
    have : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    positivity
  have hγ : (α - Module.finrank ℝ V) / 2 < 0 := by linarith
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ profile₂_eq ht ξ),
    integral_const_mul, integral_rpow_mul_exp_neg_div hγ hc]
  congr 2
  · congr 1; ring
  · rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast π 2,
      ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_mul (norm_nonneg _)]
    congr 2 <;> push_cast <;> ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
omit [InnerProductSpace ℝ V] in
/-- The heat-kernel profile on the Fourier side is integrable in time for `ξ ≠ 0`. -/
theorem integrableOn_profile₂ [NormedSpace ℝ V]
    (hαd : α < Module.finrank ℝ V) {ξ : V} (hξ : ξ ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ t ^ (α / 2 - 1) * ((π / t) ^ ((Module.finrank ℝ V : ℝ) / 2) *
      Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / t)))) (Ioi 0) := by
  have hc : 0 < π ^ 2 * ‖ξ‖ ^ 2 := by
    have : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    positivity
  have hγ : (α - Module.finrank ℝ V) / 2 < 0 := by linarith
  refine (integrableOn_congr_fun (fun t ht ↦ (profile₂_eq ht ξ).symm) measurableSet_Ioi).mp ?_
  exact (integrableOn_rpow_mul_exp_neg_div hγ hc).const_mul _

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
  refine Complex.measurable_ofReal.comp ?_
  refine Measurable.mul (f := fun a : ℝ × V ↦ a.1 ^ (α / 2 - 1)) (measurable_fst.pow_const _) ?_
  exact Real.measurable_exp.comp (measurable_fst.mul (measurable_snd.norm.pow_const 2)).neg

omit [Nontrivial V] in
/-- The integrand `f₂` is almost everywhere strongly measurable in both variables. -/
theorem aestronglyMeasurable_f₂ (α : ℝ) (φ : 𝓢(V, ℂ)) :
    AEStronglyMeasurable (Function.uncurry (f₂ α φ))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  refine Measurable.aestronglyMeasurable ?_
  unfold f₂ Function.uncurry
  refine Measurable.mul ?_ (φ.continuous.measurable.comp measurable_snd)
  refine Complex.measurable_ofReal.comp ?_
  refine Measurable.mul (f := fun a : ℝ × V ↦ a.1 ^ (α / 2 - 1)) (measurable_fst.pow_const _) ?_
  refine Measurable.mul (f := fun a : ℝ × V ↦ (π / a.1) ^ ((Module.finrank ℝ V : ℝ) / 2))
    ((measurable_const.div measurable_fst).pow_const _) ?_
  exact Real.measurable_exp.comp
    ((measurable_const.mul (measurable_snd.norm.pow_const 2)).div measurable_fst).neg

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
      (t ^ (α / 2 - 1) * Real.exp (-(t * ‖x‖ ^ 2))) * ‖𝓕 (φ : V → ℂ) x‖ := by
    intro t ht
    unfold f₁
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    have : 0 < t := ht
    positivity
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
  · filter_upwards [ae_ne_zero (V := V)] with x hx
    exact integrableOn_f₁ hα φ hx
  · have hint : Integrable (fun x : V ↦ Real.Gamma (α / 2) * (‖x‖ ^ (-α) * ‖𝓕 (φ : V → ℂ) x‖)) :=
      (integrable_norm_rpow_neg_mul_schwartz hα.le hαd (𝓕 φ)).const_mul _
    refine hint.congr ?_
    filter_upwards [ae_ne_zero (V := V)] with x hx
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
        Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / t)))) * ‖φ ξ‖ := by
    intro t ht
    unfold f₂
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    have : 0 < t := ht
    positivity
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
  · filter_upwards [ae_ne_zero (V := V)] with ξ hξ
    exact integrableOn_f₂ hαd φ hξ
  · have hint : Integrable (fun ξ : V ↦
        (π ^ ((Module.finrank ℝ V : ℝ) / 2) * (Real.Gamma (((Module.finrank ℝ V : ℝ) - α) / 2) *
          π ^ (α - Module.finrank ℝ V))) * (‖ξ‖ ^ (-((Module.finrank ℝ V : ℝ) - α)) * ‖φ ξ‖)) :=
      (integrable_norm_rpow_neg_mul_schwartz (by linarith) (by linarith) φ).const_mul _
    refine hint.congr ?_
    filter_upwards [ae_ne_zero (V := V)] with ξ hξ
    exact (integral_norm_f₂_eq hαd φ hξ).symm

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
    exact_mod_cast (Real.Gamma_pos_of_pos (by linarith : 0 < α / 2)).ne'
  -- Step A: subordination
  have hA : ∫ x, ((‖x‖ ^ (-α) : ℝ) : ℂ) * 𝓕 (φ : V → ℂ) x =
      ((Real.Gamma (α / 2) : ℝ) : ℂ)⁻¹ * ∫ x, ∫ t in Ioi (0 : ℝ), f₁ α φ t x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero (V := V)] with x hx
    rw [integral_f₁_eq hα φ hx, ← mul_assoc, inv_mul_cancel₀ hΓ, one_mul]
  -- Steps B–E
  have hB : ∫ x, ∫ t in Ioi (0 : ℝ), f₁ α φ t x = ∫ t in Ioi (0 : ℝ), ∫ ξ, f₂ α φ t ξ := by
    rw [swap_f₁ hα hαd φ]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ integral_f₁_x φ ht
  have hC : ∫ t in Ioi (0 : ℝ), ∫ ξ, f₂ α φ t ξ =
      ((π ^ ((Module.finrank ℝ V : ℝ) / 2) * (Real.Gamma (((Module.finrank ℝ V : ℝ) - α) / 2) *
        π ^ (α - Module.finrank ℝ V)) : ℝ) : ℂ) *
        ∫ ξ, ((‖ξ‖ ^ (α - Module.finrank ℝ V) : ℝ) : ℂ) * φ ξ := by
    rw [swap_f₂ hα hαd φ, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero (V := V)] with ξ hξ
    exact integral_f₂_t hαd φ hξ
  rw [hA, hB, hC, ← mul_assoc]
  congr 1
  unfold rieszConst
  have hd : (Module.finrank ℝ V : ℝ) / 2 + (α - Module.finrank ℝ V) =
      α - Module.finrank ℝ V / 2 := by
    ring
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  rw [← hd, Real.rpow_add Real.pi_pos]
  field_simp

/-- The constant in the convention `f̂(ξ) = ∫ e^{−ix·ξ} f(x) dx`:
`C_{α,d} = 2^{d−α} π^{d/2} Γ((d−α)/2) / Γ(α/2)`. -/
def rieszConstUnnormalized (d α : ℝ) : ℝ :=
  2 ^ (d - α) * π ^ (d / 2) * Real.Gamma ((d - α) / 2) / Real.Gamma (α / 2)

/-- The unnormalized Riesz constant is positive for `0 < α < d`. -/
theorem rieszConstUnnormalized_pos {d α : ℝ} (hα : 0 < α) (hαd : α < d) :
    0 < rieszConstUnnormalized d α := by
  unfold rieszConstUnnormalized
  have h1 := Real.Gamma_pos_of_pos (show 0 < (d - α) / 2 by linarith)
  have h2 := Real.Gamma_pos_of_pos (show 0 < α / 2 by linarith)
  have h3 : 0 < π ^ (d / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have h4 : 0 < (2 : ℝ) ^ (d - α) := Real.rpow_pos_of_pos two_pos _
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
  have h := integrable_norm_rpow_neg_smul_schwartz (V := V) (a := Module.finrank ℝ V - α)
    (by linarith) (by linarith) φ
  simpa only [neg_sub] using h

/-- `|x|^{−α} f̂(x)` is integrable for `0 < α < d`, `f̂` in the convention
`f̂(ξ) = ∫ e^{−ix·ξ} f(x) dx`. -/
theorem integrable_norm_rpow_neg_mul_unnormalizedFT (hα : 0 ≤ α) (hαd : α < Module.finrank ℝ V)
    (φ : 𝓢(V, ℂ)) :
    Integrable
      (fun x : V ↦ ((‖x‖ ^ (-α) : ℝ) : ℂ) * FourierSchwartz.unnormalizedFT (φ : V → ℂ) x) := by
  have hRpos : (0 : ℝ) < 2 * π := by positivity
  have h1 : (fun x : V ↦ ((‖x‖ ^ (-α) : ℝ) : ℂ) * FourierSchwartz.unnormalizedFT (φ : V → ℂ) x) =
      fun x ↦ (fun y ↦ (((2 * π) ^ (-α) : ℝ) : ℂ) *
        (((‖y‖ ^ (-α) : ℝ) : ℂ) * 𝓕 (φ : V → ℂ) y)) ((2 * π)⁻¹ • x) := by
    funext x
    rw [norm_rpow_neg_mul_unnormalizedFT_eq α φ x, norm_smul_rpow_neg_mul_eq hRpos]
  rw [h1]
  exact ((integrable_norm_rpow_neg_mul_fourier hα hαd φ).const_mul _).comp_smul
    (inv_ne_zero hRpos.ne')

/-- **The Fourier transform of `|x|^{−α}` in the convention `f̂(ξ) = ∫ e^{−ix·ξ} f(x) dx`**:
`∫ |x|^{−α} f̂(x) dx = 2^{d−α} π^{d/2} Γ((d−α)/2)/Γ(α/2) ∫ |ξ|^{α−d} φ(ξ) dξ`. -/
theorem integral_norm_rpow_neg_mul_unnormalizedFT (hα : 0 < α) (hαd : α < Module.finrank ℝ V)
    (φ : 𝓢(V, ℂ)) :
    ∫ x, ((‖x‖ ^ (-α) : ℝ) : ℂ) * FourierSchwartz.unnormalizedFT (φ : V → ℂ) x =
      ((rieszConstUnnormalized (Module.finrank ℝ V) α : ℝ) : ℂ) *
        ∫ ξ, ((‖ξ‖ ^ (α - Module.finrank ℝ V) : ℝ) : ℂ) * φ ξ := by
  set R : ℝ := 2 * π with hR
  have hRpos : 0 < R := by positivity
  set f : V → ℂ := fun y ↦ ((‖R • y‖ ^ (-α) : ℝ) : ℂ) * 𝓕 (φ : V → ℂ) y with hf
  have h1 : (fun x : V ↦ ((‖x‖ ^ (-α) : ℝ) : ℂ) * FourierSchwartz.unnormalizedFT (φ : V → ℂ) x) =
      fun x ↦ f (R⁻¹ • x) := by
    funext x
    exact norm_rpow_neg_mul_unnormalizedFT_eq α φ x
  have h2 : f = fun y ↦ ((R ^ (-α) : ℝ) : ℂ) * (((‖y‖ ^ (-α) : ℝ) : ℂ) * 𝓕 (φ : V → ℂ) y) := by
    funext y
    exact norm_smul_rpow_neg_mul_eq hRpos α _ y
  rw [h1, Measure.integral_comp_inv_smul volume f R, h2, integral_const_mul,
    integral_norm_rpow_neg_mul_fourier hα hαd φ, Complex.real_smul,
    abs_of_pos (pow_pos hRpos _), ← two_pi_rpow_mul_rieszConst, ← hR, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_add hRpos]
  congr 2

end main

end RieszPotentialFT

end
