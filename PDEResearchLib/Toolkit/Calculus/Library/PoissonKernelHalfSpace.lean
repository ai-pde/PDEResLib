import Mathlib
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.HarmonicAnalyticity
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.SubharmonicFunctions

/-!
# The Poisson kernel of the upper half-space `ℝ^{m+1}_+`

On the product model `EN m = WithLp 2 (EM m × ℝ)` of `ℝ^{m+1}` (a point is `(x', xₙ)` with
`x' ∈ ℝᵐ = EuclideanSpace ℝ (Fin m)`), the upper half-space is `{x | 0 < x.snd}` and Evans'
Poisson kernel (§2.2.4) is `K(x, y') = 2 xₙ / (n α(n) |x − (y', 0)|ⁿ)`, `n = m + 1`,
`α(n) = |B(0,1) ⊂ ℝⁿ|`.

Main declarations (`Library.Laplace`):

* `poissonKernelHalfSpace`, `poissonKernelHalfSpace_eq_rpow` — the kernel and its coordinate form;
* `laplacian_poissonKernelHalfSpace`, `contDiffAt_poissonKernelHalfSpace` — harmonic and smooth
  off its pole;
* `integral_poissonKernelHalfSpace` — unit mass `∫_{ℝᵐ} K(x, y') dy' = 1` for `xₙ > 0`;
* `continuousOn_` / `harmonic_` / `tendsto_integral_poissonKernelHalfSpace_mul` — the Poisson
  integral of bounded data is continuous and harmonic in the half-space and attains continuous
  boundary values (Evans §2.2.4, Theorem 14);
* `eq_integral_poissonKernelHalfSpace_mul_of_bounded` — every bounded harmonic function on the
  half-space, continuous up to the boundary, is the Poisson integral of its boundary values;
* `integral_poissonKernelHalfSpace_mul_poissonKernelHalfSpace` — the semigroup law;
* `abs_integral_poissonKernelHalfSpace_mul_le_of_support` — decay `|P g(x)| ≤ C ‖g‖₁ / |x|^{n−1}`
  for data supported in a ball;
* `integral_rpow_neg_one_add_norm_sq` — `∫_V (1 + ‖x‖²)^{−s} = π^{d/2} Γ(s − d/2) / Γ(s)`.

Every statement holds for all `m` (including the half-line `m = 0`).
-/

open Set Filter Topology Metric MeasureTheory Module
open scoped Laplacian ContDiff

namespace Library

/-! ## L258: The Poisson kernel of the upper half-space `ℝ^{m+1}_+`: harmonicity, unit mass, representation of bounded harmonic functions, the semigroup law -/

namespace Laplace

open GeneralizedDivergenceStandalone

attribute [local instance 2000] IsBoundedSMul.continuousSMul

variable {m : ℕ}

/-- **`∫_V (1 + ‖x‖²)^{−s} dx = π^{d/2} Γ(s − d/2) / Γ(s)`** for a finite-dimensional real inner
product space `V` of dimension `d` and `s > d/2` (Gamma subordination
`Γ(s)(1 + ‖x‖²)^{−s} = ∫₀^∞ t^{s−1} e^{−t(1+‖x‖²)} dt`, Tonelli, and the Gaussian integral).
Mathlib has only the integrability (`integrable_rpow_neg_one_add_norm_sq`); this is the
normalisation integral of the half-space Poisson kernel (`s = (d+1)/2`).
Reference: `OneAddNormSqIntegral.integral_rpow_neg_one_add_norm_sq`
(`PDE/Background/CalculusMeasureTheory/IntegralOneAddNormSqRpow.lean`). -/
theorem integral_rpow_neg_one_add_norm_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {s : ℝ}
    (hs : (Module.finrank ℝ V : ℝ) / 2 < s) :
    ∫ x : V, (1 + ‖x‖ ^ 2) ^ (-s) =
      Real.pi ^ ((Module.finrank ℝ V : ℝ) / 2) *
        Real.Gamma (s - (Module.finrank ℝ V : ℝ) / 2) / Real.Gamma s := by
  set d : ℝ := (Module.finrank ℝ V : ℝ) with hd
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hΓ : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs0
  have hGamma : ∀ {a r : ℝ}, 0 < a → 0 < r →
      ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-(r * t)) = Real.Gamma a * r ^ (-a) := by
    intro a r ha hr
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr, one_div, Real.inv_rpow hr.le,
      ← Real.rpow_neg hr.le, mul_comm]
  have hsub : ∀ x : V, Real.Gamma s * (1 + ‖x‖ ^ 2) ^ (-s) =
      ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-((1 + ‖x‖ ^ 2) * t)) :=
    fun x => (hGamma hs0 (by positivity)).symm
  have hint : Integrable
      (Function.uncurry fun (t : ℝ) (x : V) => t ^ (s - 1) * Real.exp (-((1 + ‖x‖ ^ 2) * t)))
      (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod volume) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun (t : ℝ) (x : V) => t ^ (s - 1) * Real.exp (-((1 + ‖x‖ ^ 2) * t)))
        (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod volume) := by
      refine Measurable.aestronglyMeasurable ?_
      exact (measurable_fst.pow_const _).mul
        (((measurable_const.add (measurable_snd.norm.pow_const 2)).mul measurable_fst).neg.exp)
    rw [integrable_prod_iff' hmeas]
    refine ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
    · have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s - 1)
        (b := 1 + ‖x‖ ^ 2) (by linarith) le_rfl (by positivity)
      refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
      simp only [Real.rpow_one, neg_mul, Function.uncurry_apply_pair]
    · have hint := (integrable_rpow_neg_one_add_norm_sq (E := V) (μ := volume) (r := 2 * s)
        (by linarith)).const_mul (Real.Gamma s)
      refine hint.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Function.uncurry_apply_pair]
      have e1 : (-(2 * s) / 2 : ℝ) = -s := by ring
      rw [e1, hsub x]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg]
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le
  have h1 : Real.Gamma s * ∫ x : V, (1 + ‖x‖ ^ 2) ^ (-s) =
      ∫ x : V, ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-((1 + ‖x‖ ^ 2) * t)) := by
    rw [← integral_const_mul]
    congr 1
    funext x
    exact hsub x
  have h2 : ∫ x : V, ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-((1 + ‖x‖ ^ 2) * t)) =
      ∫ t in Ioi (0 : ℝ), ∫ x : V, t ^ (s - 1) * Real.exp (-((1 + ‖x‖ ^ 2) * t)) :=
    (integral_integral_swap hint).symm
  have h3 : ∫ t in Ioi (0 : ℝ), ∫ x : V, t ^ (s - 1) * Real.exp (-((1 + ‖x‖ ^ 2) * t)) =
      ∫ t in Ioi (0 : ℝ), Real.pi ^ (d / 2) * (t ^ (s - d / 2 - 1) * Real.exp (-(1 * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : (0 : ℝ) < t := ht
    have hG : ∫ x : V, Real.exp (-((1 + ‖x‖ ^ 2) * t)) =
        Real.exp (-t) * (Real.pi / t) ^ (d / 2) := by
      have h : ∀ x : V, Real.exp (-((1 + ‖x‖ ^ 2) * t)) =
          Real.exp (-t) * Real.exp (-t * ‖x‖ ^ 2) := by
        intro x
        rw [← Real.exp_add]
        congr 1
        ring
      simp_rw [h]
      rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm ht]
    rw [integral_const_mul, hG, Real.div_rpow Real.pi_pos.le ht.le,
      div_eq_mul_inv, ← Real.rpow_neg ht.le, one_mul]
    have e : t ^ (s - 1) * (Real.pi ^ (d / 2) * (t ^ (-(d / 2)))) =
        Real.pi ^ (d / 2) * t ^ (s - d / 2 - 1) := by
      rw [← mul_assoc, mul_comm (t ^ (s - 1)), mul_assoc, ← Real.rpow_add ht]
      congr 2
      ring
    calc t ^ (s - 1) * (Real.exp (-t) * (Real.pi ^ (d / 2) * t ^ (-(d / 2))))
        = (t ^ (s - 1) * (Real.pi ^ (d / 2) * t ^ (-(d / 2)))) * Real.exp (-t) := by ring
      _ = Real.pi ^ (d / 2) * (t ^ (s - d / 2 - 1) * Real.exp (-t)) := by rw [e]; ring
  have h4 : ∫ t in Ioi (0 : ℝ), Real.pi ^ (d / 2) * (t ^ (s - d / 2 - 1) * Real.exp (-(1 * t))) =
      Real.pi ^ (d / 2) * Real.Gamma (s - d / 2) := by
    rw [integral_const_mul, hGamma (by linarith) one_pos, Real.one_rpow, mul_one]
  rw [eq_div_iff hΓ.ne', mul_comm, h1, h2, h3, h4]

end Laplace

end Library
