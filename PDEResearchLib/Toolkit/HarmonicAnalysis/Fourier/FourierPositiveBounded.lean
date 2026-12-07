import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.FourierL2Integrable
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B265.Ref.SobolevSharpRef
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.Ref.FourierRef

/-!
# Bounded `L²` functions with nonnegative Fourier transform have integrable Fourier transform

Let `V` be a finite-dimensional real inner product space (e.g. `ℝᵈ`) and `f ∈ L²(V)` with `L²`
(Plancherel) Fourier transform `𝓕f` (Mathlib's normalisation `𝓕f(ξ) = ∫ e^{−2πi⟪x,ξ⟫} f(x) dx`).
If `𝓕f ≥ 0` a.e. and `f` has a representative `g` with `‖g‖ ≤ M` everywhere, then
  `∫ 𝓕f(ξ) dξ = ‖𝓕f‖_{L¹} ≤ M`     (`FourierPositiveBounded.lintegral_enorm_fourier_le_of_bounded`).
In particular `𝓕f ∈ L¹` (a Bochner-type statement: a bounded function of positive type has an
integrable Fourier transform).

The proof pairs `𝓕f` with the Gaussians `G_b(ξ) = e^{−b‖ξ‖²}`, `b > 0`. Plancherel gives
`∫ 𝓕f · G_b = ∫ f · 𝓕⁻G_b` (`integral_fourier_mul_gaussianFn`), `𝓕⁻G_b` is a positive Gaussian
with `∫ 𝓕⁻G_b = G_b(0) = 1` (`integral_norm_fourierInv_gaussianFn`), so
`∫ 𝓕f · G_b ≤ M` for every `b > 0` (`lintegral_enorm_fourier_mul_gaussian_le`); letting `b ↓ 0`
and using monotone convergence gives the claim.

This is the tool used to show that Sobolev embeddings `Hˢ ⊂ L^∞ ∩ C₀` fail for `s ≤ d/2`: it
suffices to produce `f ∈ Hˢ` with `𝓕f ≥ 0` and `𝓕f ∉ L¹`.
-/

open MeasureTheory FourierTransform Complex Filter Topology
open scoped ENNReal

noncomputable section

namespace FourierPositiveBounded

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable (V) in
/-- The Gaussian `ξ ↦ exp(−b‖ξ‖²)`, as a complex-valued function on `V`. -/
def gaussianFn (b : ℝ) : V → ℂ :=
  toolkit_unfold% (_root_.GraduateBatchB265.Library.FourierPositiveBounded.gaussianFn V b)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The norm of `gaussianFn V b ξ` equals the exponential of `-b * ‖ξ‖ ^ 2`. -/
theorem norm_gaussianFn (b : ℝ) (ξ : V) : ‖gaussianFn V b ξ‖ = Real.exp (-b * ‖ξ‖ ^ 2) :=
  _root_.GraduateBatchB265.Library.FourierPositiveBounded.norm_gaussianFn b ξ

/-- If `0 < b`, then `gaussianFn V b` is integrable. -/
theorem integrable_gaussianFn {b : ℝ} (hb : 0 < b) : Integrable (gaussianFn V b) :=
  _root_.GraduateBatchB265.Library.FourierPositiveBounded.integrable_gaussianFn hb

/-- The inverse Fourier integral only depends on the a.e.-class of the function. -/
theorem fourierInv_congr_ae {F G : V → ℂ} (h : F =ᵐ[volume] G) (x : V) : 𝓕⁻ F x = 𝓕⁻ G x :=
  _root_.GraduateBatchB273.Library.FourierPositiveBounded.fourierInv_congr_ae h x

end FourierPositiveBounded

end

-- Keep the generated equation and congruence lemmas available to importers.
toolkit_realize
  FourierPositiveBounded.gaussianFn.eq_1
