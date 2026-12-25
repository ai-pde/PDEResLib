import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import PDE.Inequalities.LpInterpolation

/-!
# Fourier-side Sobolev norms `Hˢ` on the Schwartz space

For a Schwartz function `u ∈ 𝓢(V, ℂ)` on a finite-dimensional real inner product space `V`
(e.g. `ℝⁿ = EuclideanSpace ℝ (Fin n)`) and a real `s`, the `Hˢ` norm is defined through the
Fourier transform (Mathlib's `SchwartzMap.fourierTransformCLM`, normalisation
`𝓕u(ξ) = ∫ e^{−2πi⟨x,ξ⟩} u(x) dx`, which is irrelevant for the inequalities below):

  `‖u‖²_{Hˢ} = ∫ (1 + |ξ|²)ˢ |û(ξ)|² dξ`  (`SchwartzHs.hsENormSq`), `‖u‖_{Hˢ} = (‖u‖²_{Hˢ})^{1/2}`
  (`SchwartzHs.hsENorm`), both valued in `ℝ≥0∞`.

Main result: `SchwartzHs.hsENorm_interpolate` — for `s = θ s₁ + (1 − θ) s₂`, `0 < θ < 1`,
`‖u‖_{Hˢ} ≤ ‖u‖_{H^{s₁}}^θ ‖u‖_{H^{s₂}}^{1−θ}` (pointwise factorisation of the integrand and
Hölder's inequality in geometric-mean form, `Inequalities.lintegral_rpow_mul_rpow_le`).

The extension of the inequality from Schwartz functions to `H^{s₁} ∩ H^{s₂}` (which requires the
`L²` Fourier transform / a definition of `Hˢ(ℝⁿ)` for real `s`) is not provided here.
-/

open MeasureTheory ENNReal SchwartzMap

namespace SchwartzHs

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Japanese-bracket weight `(1 + |ξ|²)ˢ`, as an extended nonnegative real. -/
noncomputable def weight (s : ℝ) (ξ : V) : ℝ≥0∞ := ENNReal.ofReal (1 + ‖ξ‖ ^ 2) ^ s

/-- `‖u‖²_{Hˢ} = ∫ (1 + |ξ|²)ˢ |û(ξ)|² dξ` for a Schwartz function `u`. -/
noncomputable def hsENormSq (s : ℝ) (u : 𝓢(V, ℂ)) : ℝ≥0∞ :=
  ∫⁻ ξ, weight s ξ * ‖fourierTransformCLM ℂ u ξ‖ₑ ^ (2 : ℝ)

/-- `‖u‖_{Hˢ} = (∫ (1 + |ξ|²)ˢ |û(ξ)|² dξ)^{1/2}` for a Schwartz function `u`. -/
noncomputable def hsENorm (s : ℝ) (u : 𝓢(V, ℂ)) : ℝ≥0∞ := hsENormSq s u ^ (1 / 2 : ℝ)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Pointwise factorisation of the `Hˢ` integrand for `s = θ s₁ + (1 − θ) s₂`. -/
theorem weight_mul_interpolate (s₁ s₂ θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ξ : V) (N : ℝ≥0∞) :
    weight (θ * s₁ + (1 - θ) * s₂) ξ * N ^ (2 : ℝ) =
      (weight s₁ ξ * N ^ (2 : ℝ)) ^ θ * (weight s₂ ξ * N ^ (2 : ℝ)) ^ (1 - θ) := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hb0 : ENNReal.ofReal (1 + ‖ξ‖ ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hbT : ENNReal.ofReal (1 + ‖ξ‖ ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold weight
  rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0, ENNReal.mul_rpow_of_nonneg _ _ h1θ,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  have hN : N ^ (2 : ℝ) = N ^ (2 * θ) * N ^ (2 * (1 - θ)) := by
    rw [← ENNReal.rpow_add_of_nonneg (2 * θ) (2 * (1 - θ)) (by linarith) (by linarith)]
    congr 1; ring
  have hw : ENNReal.ofReal (1 + ‖ξ‖ ^ 2) ^ (θ * s₁ + (1 - θ) * s₂) =
      ENNReal.ofReal (1 + ‖ξ‖ ^ 2) ^ (s₁ * θ) * ENNReal.ofReal (1 + ‖ξ‖ ^ 2) ^ (s₂ * (1 - θ)) := by
    rw [← ENNReal.rpow_add (s₁ * θ) (s₂ * (1 - θ)) hb0 hbT]; congr 1; ring
  rw [hw]
  conv_lhs => rw [hN]
  ring

theorem measurable_integrand (s : ℝ) (u : 𝓢(V, ℂ)) :
    Measurable fun ξ => weight s ξ * ‖fourierTransformCLM ℂ u ξ‖ₑ ^ (2 : ℝ) := by
  unfold weight
  refine Measurable.mul ?_ ?_
  · exact (ENNReal.measurable_ofReal.comp (by fun_prop)).pow_const s
  · exact ((fourierTransformCLM ℂ u).continuous.measurable.enorm).pow_const _

/-- **Interpolation of `Hˢ` norms on the Schwartz space**: for `0 < θ < 1`,
`‖u‖_{H^{θ s₁ + (1−θ) s₂}} ≤ ‖u‖_{H^{s₁}}^θ ‖u‖_{H^{s₂}}^{1−θ}`. -/
theorem hsENorm_interpolate (u : 𝓢(V, ℂ)) {θ s₁ s₂ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    hsENorm (θ * s₁ + (1 - θ) * s₂) u ≤ hsENorm s₁ u ^ θ * hsENorm s₂ u ^ (1 - θ) := by
  have hsq : hsENormSq (θ * s₁ + (1 - θ) * s₂) u ≤
      hsENormSq s₁ u ^ θ * hsENormSq s₂ u ^ (1 - θ) := by
    unfold hsENormSq
    simp_rw [weight_mul_interpolate s₁ s₂ θ hθ0.le hθ1.le]
    exact Inequalities.lintegral_rpow_mul_rpow_le (measurable_integrand s₁ u).aemeasurable
      (measurable_integrand s₂ u).aemeasurable hθ0 hθ1
  unfold hsENorm
  calc hsENormSq (θ * s₁ + (1 - θ) * s₂) u ^ (1 / 2 : ℝ)
      ≤ (hsENormSq s₁ u ^ θ * hsENormSq s₂ u ^ (1 - θ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq (by norm_num)
    _ = (hsENormSq s₁ u ^ (1 / 2 : ℝ)) ^ θ * (hsENormSq s₂ u ^ (1 / 2 : ℝ)) ^ (1 - θ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          mul_comm θ, mul_comm (1 - θ), ENNReal.rpow_mul, ENNReal.rpow_mul]

end SchwartzHs
