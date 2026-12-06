import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Int.Log
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B46.Ref.Background.HarmonicAnalysis.ConvolutionL2Fourier
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierTransform

namespace GraduateBatchB46
open _root_.Library

/-! Ported from `PDE.Background.HarmonicAnalysis.PlancherelIntegrable` (reference snapshot `PDE/Background/HarmonicAnalysis/PlancherelIntegrable.lean`) for batch B46.
Namespace `Schrodinger` is renamed `SchrodingerRef` to avoid clashes with the Library.
Only the declarations in the dependency cone of the B46 contract are kept.
Reuse rationale: reference-encoding infrastructure (`BoundedSymbol` multipliers, the reference
propagator `SchrodingerRef.propagator`, the reference `lpNorm`/`HLS` and radial-profile vocabulary)
on which the B46 contract proofs rest; it is transported to the Library encoding by
`Contrib/B46/Ref/Bridge.lean` and stays in Contrib because it twins Library vocabulary. -/

namespace Library
open _root_.Library

open MeasureTheory
open scoped FourierTransform ENNReal

noncomputable section

namespace FourierL2
open _root_.Library.FourierL2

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

end Library

end GraduateBatchB46
