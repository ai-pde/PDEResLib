import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The integral `∫_{ℝ^d} (1 + |x|²)^{−s} dx = π^{d/2} Γ(s − d/2) / Γ(s)`

For a finite-dimensional real inner product space `V` of dimension `d` (Lebesgue/Haar measure
normalised on an orthonormal basis) and `s > d/2`,

`∫_V (1 + ‖x‖²)^{−s} dx = π^{d/2} · Γ(s − d/2) / Γ(s)`.

The proof is the classical **Gamma-function subordination**:
`Γ(s) (1 + |x|²)^{−s} = ∫_0^∞ t^{s−1} e^{−t(1+|x|²)} dt`, Fubini–Tonelli on `(0,∞) × V`, the Gaussian
integral `∫_V e^{−t|x|²} dx = (π/t)^{d/2}`, and `∫_0^∞ t^{s−d/2−1} e^{−t} dt = Γ(s − d/2)`.

This is the normalisation integral of the Poisson kernel of the half-space (`s = (d+1)/2`), of the
Cauchy/Student-type densities, and of the Bessel-potential kernels.

## Main declarations

* `OneAddNormSqIntegral.integral_rpow_mul_exp_neg_mul_Ioi_eq` — `∫_0^∞ t^{s−1} e^{−rt} dt = Γ(s) r^{−s}`;
* `OneAddNormSqIntegral.integrableOn_rpow_mul_exp_neg_mul_Ioi` — integrability of that integrand;
* `OneAddNormSqIntegral.gamma_mul_rpow_neg_one_add_norm_sq` — the subordination identity at `r = 1 + |x|²`;
* `OneAddNormSqIntegral.integral_rexp_neg_mul_one_add_norm_sq` — `∫_V e^{−t(1+|x|²)} dx = e^{−t} (π/t)^{d/2}`;
* `OneAddNormSqIntegral.integral_rpow_neg_one_add_norm_sq` — the main formula.
-/

namespace OneAddNormSqIntegral

open MeasureTheory Set Real

/-! ### One-dimensional Gamma integrals -/

/-- `∫_0^∞ t^{s−1} e^{−rt} dt = Γ(s) r^{−s}` for `s, r > 0`. -/
theorem integral_rpow_mul_exp_neg_mul_Ioi_eq {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-(r * t)) = Real.Gamma s * r ^ (-s) := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hs hr, one_div, Real.inv_rpow hr.le,
    ← Real.rpow_neg hr.le, mul_comm]

/-- Integrability of `t^{s−1} e^{−rt}` on `(0, ∞)` for `s, r > 0`. -/
theorem integrableOn_rpow_mul_exp_neg_mul_Ioi {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (s - 1) * Real.exp (-(r * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s - 1) (b := r)
    (by linarith) one_pos hr
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]

/-- **Gamma subordination**: `Γ(s) (1 + |x|²)^{−s} = ∫_0^∞ t^{s−1} e^{−t(1+|x|²)} dt` for `s > 0`. -/
theorem gamma_mul_rpow_neg_one_add_norm_sq {V : Type*} [NormedAddCommGroup V] {s : ℝ}
    (hs : 0 < s) (x : V) :
    Real.Gamma s * (1 + ‖x‖ ^ 2) ^ (-s) =
      ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-((1 + ‖x‖ ^ 2) * t)) :=
  (integral_rpow_mul_exp_neg_mul_Ioi_eq hs (by positivity)).symm

/-! ### The Gaussian slice -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `∫_V e^{−t(1+|x|²)} dx = e^{−t} (π/t)^{d/2}` for `t > 0`. -/
theorem integral_rexp_neg_mul_one_add_norm_sq {t : ℝ} (ht : 0 < t) :
    ∫ x : V, Real.exp (-((1 + ‖x‖ ^ 2) * t)) =
      Real.exp (-t) * (π / t) ^ ((Module.finrank ℝ V : ℝ) / 2) := by
  have h : ∀ x : V, Real.exp (-((1 + ‖x‖ ^ 2) * t)) = Real.exp (-t) * Real.exp (-t * ‖x‖ ^ 2) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [h]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm ht]

/-- The joint integrand `t^{s−1} e^{−t(1+|x|²)}` is integrable on `(0,∞) × V` when `s > d/2`. -/
theorem integrable_uncurry_rpow_mul_exp {s : ℝ} (hs : (Module.finrank ℝ V : ℝ) / 2 < s) :
    Integrable (Function.uncurry fun (t : ℝ) (x : V) => t ^ (s - 1) * Real.exp (-((1 + ‖x‖ ^ 2) * t)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun (t : ℝ) (x : V) => t ^ (s - 1) * Real.exp (-((1 + ‖x‖ ^ 2) * t)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine Measurable.aestronglyMeasurable ?_
    exact (measurable_fst.pow_const _).mul
      (((measurable_const.add (measurable_snd.norm.pow_const 2)).mul measurable_fst).neg.exp)
  rw [integrable_prod_iff' hmeas]
  refine ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
  · simp only [Function.uncurry_apply_pair]
    exact integrableOn_rpow_mul_exp_neg_mul_Ioi hs0 (show (0 : ℝ) < 1 + ‖x‖ ^ 2 by positivity)
  · have hint := (integrable_rpow_neg_one_add_norm_sq (E := V) (μ := volume) (r := 2 * s)
      (by linarith)).const_mul (Real.Gamma s)
    refine hint.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.uncurry_apply_pair]
    have e1 : (-(2 * s) / 2 : ℝ) = -s := by ring
    rw [e1, gamma_mul_rpow_neg_one_add_norm_sq hs0 x]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le

/-- **`∫_{ℝ^d} (1 + |x|²)^{−s} dx = π^{d/2} Γ(s − d/2) / Γ(s)`** for `s > d/2`. -/
theorem integral_rpow_neg_one_add_norm_sq {s : ℝ} (hs : (Module.finrank ℝ V : ℝ) / 2 < s) :
    ∫ x : V, (1 + ‖x‖ ^ 2) ^ (-s) =
      π ^ ((Module.finrank ℝ V : ℝ) / 2) * Real.Gamma (s - (Module.finrank ℝ V : ℝ) / 2) /
        Real.Gamma s := by
  set d : ℝ := (Module.finrank ℝ V : ℝ) with hd
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hΓ : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs0
  -- Γ(s) ∫ (1+|x|²)^{-s} = ∫_x ∫_t t^{s-1} e^{-t(1+|x|²)}
  have h1 : Real.Gamma s * ∫ x : V, (1 + ‖x‖ ^ 2) ^ (-s) =
      ∫ x : V, ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-((1 + ‖x‖ ^ 2) * t)) := by
    rw [← integral_const_mul]
    congr 1
    funext x
    exact gamma_mul_rpow_neg_one_add_norm_sq hs0 x
  -- Fubini
  have h2 : ∫ x : V, ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-((1 + ‖x‖ ^ 2) * t)) =
      ∫ t in Ioi (0 : ℝ), ∫ x : V, t ^ (s - 1) * Real.exp (-((1 + ‖x‖ ^ 2) * t)) :=
    (integral_integral_swap (integrable_uncurry_rpow_mul_exp hs)).symm
  -- the Gaussian slice
  have h3 : ∫ t in Ioi (0 : ℝ), ∫ x : V, t ^ (s - 1) * Real.exp (-((1 + ‖x‖ ^ 2) * t)) =
      ∫ t in Ioi (0 : ℝ), π ^ (d / 2) * (t ^ (s - d / 2 - 1) * Real.exp (-(1 * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : (0 : ℝ) < t := ht
    rw [integral_const_mul, integral_rexp_neg_mul_one_add_norm_sq ht, Real.div_rpow Real.pi_pos.le ht.le,
      div_eq_mul_inv, ← Real.rpow_neg ht.le, one_mul]
    have e : t ^ (s - 1) * (π ^ (d / 2) * (t ^ (-(d / 2)))) = π ^ (d / 2) * t ^ (s - d / 2 - 1) := by
      rw [← mul_assoc, mul_comm (t ^ (s - 1)), mul_assoc, ← Real.rpow_add ht]
      congr 2
      ring
    calc t ^ (s - 1) * (Real.exp (-t) * (π ^ (d / 2) * t ^ (-(d / 2))))
        = (t ^ (s - 1) * (π ^ (d / 2) * t ^ (-(d / 2)))) * Real.exp (-t) := by ring
      _ = π ^ (d / 2) * (t ^ (s - d / 2 - 1) * Real.exp (-t)) := by rw [e]; ring
  -- the remaining Gamma integral
  have h4 : ∫ t in Ioi (0 : ℝ), π ^ (d / 2) * (t ^ (s - d / 2 - 1) * Real.exp (-(1 * t))) =
      π ^ (d / 2) * Real.Gamma (s - d / 2) := by
    rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi_eq (by linarith) one_pos,
      Real.one_rpow, mul_one]
  rw [eq_div_iff hΓ.ne', mul_comm, h1, h2, h3, h4]

end OneAddNormSqIntegral
