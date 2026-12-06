import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierTransform

/-!
# The `L²` Fourier transform of an `L¹ ∩ L²` function is the Fourier integral

Mathlib's Fourier transform on `L²(V)` (`MeasureTheory.Lp.fourierTransformₗᵢ`, obtained by
extending Plancherel from the Schwartz space) is defined abstractly. This module shows that for
`F ∈ L²(V)` which is also integrable, the `L²` (inverse) Fourier transform is represented almost
everywhere by the classical Fourier integral `𝓕⁻ F (x) = ∫ e^{2πi⟪ξ,x⟫} F(ξ) dξ`
(`FourierL2.coeFn_fourierInv_ae_eq`, `FourierL2.coeFn_fourier_ae_eq`).

The proof pairs both sides with Schwartz test functions: the `L²` transform agrees with the
distributional transform (`MeasureTheory.Lp.fourierInv_toTemperedDistribution_eq`), the
distributional transform of an integrable function is computed by Fubini
(`VectorFourier.integral_fourierIntegral_smul_eq_flip`), and two locally integrable functions
with the same integrals against all `C_c^∞` functions agree a.e.
(`ae_eq_of_integral_contDiff_smul_eq`).

This is the bridge needed to turn Fourier-side (Sobolev) information about an `L²` function into
pointwise information (continuous / smooth representatives).
-/

open MeasureTheory SchwartzMap FourierTransform
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace FourierL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Fubini for the inverse Fourier integral: `∫ (𝓕⁻φ) F = ∫ φ (𝓕⁻F)` for integrable `φ, F`. -/
theorem integral_fourierInv_mul_eq {φ F : V → ℂ} (hφ : Integrable φ) (hF : Integrable F) :
    ∫ x, 𝓕⁻ φ x * F x = ∫ ξ, φ ξ * 𝓕⁻ F ξ :=
  _root_.Library.FourierL2.integral_fourierInv_mul_eq hφ hF

/-- Fubini for the Fourier integral: `∫ (𝓕φ) F = ∫ φ (𝓕F)` for integrable `φ, F`. -/
theorem integral_fourier_mul_eq {φ F : V → ℂ} (hφ : Integrable φ) (hF : Integrable F) :
    ∫ x, 𝓕 φ x * F x = ∫ ξ, φ ξ * 𝓕 F ξ :=
  _root_.Library.FourierL2.integral_fourier_mul_eq hφ hF

section Bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Fourier integral of an integrable function is continuous. -/
theorem continuous_fourier_of_integrable {F : V → E} (hF : Integrable F) : Continuous (𝓕 F) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by simp only [innerₗ_apply_apply]; fun_prop) hF

/-- The inverse Fourier integral of an integrable function is continuous. -/
theorem continuous_fourierInv_of_integrable {F : V → E} (hF : Integrable F) :
    Continuous (𝓕⁻ F) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by simp only [LinearMap.neg_apply, innerₗ_apply_apply]; fun_prop) hF

/-- `‖𝓕 F x‖ ≤ ∫ ‖F‖`. -/
theorem norm_fourier_le (F : V → E) (x : V) : ‖𝓕 F x‖ ≤ ∫ ξ, ‖F ξ‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

/-- `‖𝓕⁻ F x‖ ≤ ∫ ‖F‖`. -/
theorem norm_fourierInv_le (F : V → E) (x : V) : ‖𝓕⁻ F x‖ ≤ ∫ ξ, ‖F ξ‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

end Bounds

/-- Two locally integrable functions with the same integrals against all complex Schwartz
functions agree a.e. -/
theorem ae_eq_of_integral_schwartz_mul_eq {f g : V → ℂ} (hf : LocallyIntegrable f)
    (hg : LocallyIntegrable g) (h : ∀ φ : 𝓢(V, ℂ), ∫ x, φ x * f x = ∫ x, φ x * g x) :
    f =ᵐ[volume] g :=
  _root_.Library.FourierL2.ae_eq_of_integral_schwartz_mul_eq hf hg h

/-- **The `L²` inverse Fourier transform of an integrable `L²` function is the Fourier
integral**, almost everywhere. -/
theorem coeFn_fourierInv_ae_eq (F : Lp ℂ 2 (volume : Measure V)) (hF : Integrable (F : V → ℂ)) :
    ((𝓕⁻ F : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume] 𝓕⁻ (F : V → ℂ) :=
  _root_.Library.FourierL2.coeFn_fourierInv_ae_eq F hF

/-- **The `L²` Fourier transform of an integrable `L²` function is the Fourier integral**,
almost everywhere. -/
theorem coeFn_fourier_ae_eq (F : Lp ℂ 2 (volume : Measure V)) (hF : Integrable (F : V → ℂ)) :
    ((𝓕 F : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume] 𝓕 (F : V → ℂ) :=
  _root_.Library.FourierL2.coeFn_fourier_ae_eq F hF

end FourierL2

end
