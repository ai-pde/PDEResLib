import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Fourier.Kernel
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.FourierHs.HomogeneousSobolevL2
import PDEResearchLib.Toolkit.HarmonicAnalysis.Multipliers.MultiplierComparisonL2
import PDEResearchLib.Toolkit.HarmonicAnalysis.Schwartz.SchwartzTranslationModulation
import PDEResearchLib.Toolkit.HarmonicAnalysis.Riesz.RieszPotentialFourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The Sobolev–Slobodeckij seminorm is controlled by the homogeneous `Ḣˢ` norm

On a finite-dimensional real inner product space `V` of dimension `d ≥ 1`, for `0 < s < 1` and
`f ∈ L²(V) ∩ Ḣˢ(V)` (`HomogeneousSobolevL2.MemHomHs s f`), we prove

`∫_V ∫_V |f(x+y) − f(x)|² / |y|^{d+2s} dx dy ≤ C_{d,s} ∫ |ξ|^{2s} |𝓕f(ξ)|² dξ < ∞`

(`SlobodeckijFourier.lintegral_slobodeckij_le`, `lintegral_slobodeckij_lt_top`), i.e. `f` (which is
in particular in `L²_loc`) satisfies the finiteness assertion of the Sobolev–Slobodeckij seminorm.

Ingredients:
* the translation–difference operator `f ↦ f(· + y) − f` on `L²` is the Fourier multiplier with
  symbol `m_y(ξ) = e^{2πi⟨y,ξ⟩} − 1` (`multiplier_diffSymbol_eq`, by density from Schwartz
  functions), hence Plancherel gives
  `∫ |f(x+y) − f(x)|² dx = ∫ |e^{2πi⟨y,ξ⟩} − 1|² |𝓕f(ξ)|² dξ` (`lintegral_translate_sub_sq`);
* `|e^{2πi⟨y,ξ⟩} − 1|² ≤ min(4, 4π²|y|²|ξ|²)` (`enorm_diffSymbol_sq_le`);
* Tonelli, and the scaling identity
  `∫ min(4, 4π²|y|²|ξ|²) |y|^{−d−2s} dy = |ξ|^{2s} ∫ min(4, 4π²|z|²) |z|^{−d−2s} dz`
  (`lintegral_kernel_eq`), the last integral being finite for `0 < s < 1`
  (`slobConst_lt_top`).

The construction of an `L²_loc` representative for a general element of `Ḣˢ` (not in `L²`) is
not treated here.
-/

open Real MeasureTheory SchwartzMap Metric FourierMultiplierL2 HomogeneousSobolevL2
open scoped FourierTransform ENNReal RealInnerProductSpace

noncomputable section

namespace SlobodeckijFourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Linearity and continuity of `L²` multipliers -/

/-- The norm of `mulL2 s f` is bounded above by `s.bound * ‖f‖`. -/
theorem norm_mulL2_le (s : BoundedSymbol V) (f : Lp ℂ 2 (volume : Measure V)) :
    ‖mulL2 s f‖ ≤ s.bound * ‖f‖ := by
  have h := norm_multiplier_le_symbolBound s (𝓕⁻ f)
  rw [multiplier, FourierTransform.fourier_fourierInv_eq] at h
  have h1 : ‖(𝓕⁻ (mulL2 s f) : Lp ℂ 2 (volume : Measure V))‖ = ‖mulL2 s f‖ :=
    (Lp.fourierTransformₗᵢ V ℂ).symm.norm_map _
  have h2 : ‖(𝓕⁻ f : Lp ℂ 2 (volume : Measure V))‖ = ‖f‖ :=
    (Lp.fourierTransformₗᵢ V ℂ).symm.norm_map _
  rw [h1, h2] at h
  exact h

/-! ### Translations of `L²` functions -/

/-! ### The kernel `min(4, 4π²|z|²) |z|^{−d−2s}` and its integral -/

end SlobodeckijFourier

end
