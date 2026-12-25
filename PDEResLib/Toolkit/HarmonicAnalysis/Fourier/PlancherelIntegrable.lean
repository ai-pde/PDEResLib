import PDEResLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.LittlewoodPaleySquareL2

/-!
# Plancherel's identity for integrable functions with square-integrable modulus (real form)

For `H ∈ L¹(V) ∩ L²(V)` (an integrable function with `‖H‖²` integrable), the classical Fourier
integral `𝓕 H` has square-integrable modulus and

  `∫ ‖𝓕 H(ξ)‖² dξ = ∫ ‖H(x)‖² dx`

(`FourierL2.integral_norm_sq_fourier_eq_of_integrable`), together with the integrability statement
`FourierL2.integrable_norm_sq_fourier_of_integrable`. This is the real-valued (Bochner) form of the
lower-integral identity `LittlewoodPaleySquare.lintegral_enorm_sq_eq_lintegral_enorm_fourier_sq`;
it is the form needed to compute `L²`-norms in a *parameter* variable (e.g. the time integral
`∫ |u(x,t)|² dt` of a dispersive wave at fixed `x`, where `t ↦ u(x,t)` is a Fourier integral).
-/

open MeasureTheory
open scoped FourierTransform ENNReal

noncomputable section

namespace FourierL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `∫⁻ ‖𝓕 H‖ₑ² = ofReal (∫ ‖H‖²)` for `H ∈ L¹ ∩ L²`. -/
theorem lintegral_enorm_fourier_sq_eq_ofReal {H : V → ℂ} (hH : Integrable H)
    (hH2 : Integrable (fun x => ‖H x‖ ^ 2)) :
    ∫⁻ ξ, ‖𝓕 H ξ‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖H x‖ ^ 2) := by
  rw [← LittlewoodPaleySquare.lintegral_enorm_sq_eq_lintegral_enorm_fourier_sq hH,
    ofReal_integral_eq_lintegral_ofReal hH2 (Filter.Eventually.of_forall fun x => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- For `H ∈ L¹ ∩ L²`, `‖𝓕 H‖²` is integrable. -/
theorem integrable_norm_sq_fourier_of_integrable {H : V → ℂ} (hH : Integrable H)
    (hH2 : Integrable (fun x => ‖H x‖ ^ 2)) : Integrable (fun ξ => ‖𝓕 H ξ‖ ^ 2) := by
  refine ⟨((continuous_fourier_of_integrable hH).norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have h : ∀ ξ, ‖‖𝓕 H ξ‖ ^ 2‖ₑ = ‖𝓕 H ξ‖ₑ ^ 2 := fun ξ => by
    rw [Real.enorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [h]
  rw [lintegral_enorm_fourier_sq_eq_ofReal hH hH2]
  exact ENNReal.ofReal_lt_top

/-- **Plancherel for `L¹ ∩ L²`** (real form): `∫ ‖𝓕 H‖² = ∫ ‖H‖²`. -/
theorem integral_norm_sq_fourier_eq_of_integrable {H : V → ℂ} (hH : Integrable H)
    (hH2 : Integrable (fun x => ‖H x‖ ^ 2)) : ∫ ξ, ‖𝓕 H ξ‖ ^ 2 = ∫ x, ‖H x‖ ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ξ => sq_nonneg _)
    ((continuous_fourier_of_integrable hH).norm.pow 2).aestronglyMeasurable]
  have h : ∀ ξ, ENNReal.ofReal (‖𝓕 H ξ‖ ^ 2) = ‖𝓕 H ξ‖ₑ ^ 2 := fun ξ => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [h]
  rw [lintegral_enorm_fourier_sq_eq_ofReal hH hH2,
    ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg _)]

end FourierL2

end
