import PDEResearchLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.LittlewoodPaleySquareL2
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B46.Ref.Background.HarmonicAnalysis.PlancherelIntegrable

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
    ∫⁻ ξ, ‖𝓕 H ξ‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖H x‖ ^ 2) :=
  _root_.GraduateBatchB46.Library.FourierL2.lintegral_enorm_fourier_sq_eq_ofReal hH hH2

/-- For `H ∈ L¹ ∩ L²`, `‖𝓕 H‖²` is integrable. -/
theorem integrable_norm_sq_fourier_of_integrable {H : V → ℂ} (hH : Integrable H)
    (hH2 : Integrable (fun x => ‖H x‖ ^ 2)) : Integrable (fun ξ => ‖𝓕 H ξ‖ ^ 2) :=
  _root_.GraduateBatchB46.Library.FourierL2.integrable_norm_sq_fourier_of_integrable hH hH2

/-- **Plancherel for `L¹ ∩ L²`** (real form): `∫ ‖𝓕 H‖² = ∫ ‖H‖²`. -/
theorem integral_norm_sq_fourier_eq_of_integrable {H : V → ℂ} (hH : Integrable H)
    (hH2 : Integrable (fun x => ‖H x‖ ^ 2)) : ∫ ξ, ‖𝓕 H ξ‖ ^ 2 = ∫ x, ‖H x‖ ^ 2 :=
  _root_.GraduateBatchB46.Library.FourierL2.integral_norm_sq_fourier_eq_of_integrable hH hH2

end FourierL2

end
