import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierTransform

namespace GraduateBatchB50
open _root_.Library

/-! Ported from `PDE.Background.HarmonicAnalysis.FourierTransformSchwartz` (reference snapshot `PDE/Background/HarmonicAnalysis/FourierTransformSchwartz.lean`) for batch B50.
Only the declarations in the dependency cone of the B50 Huygens/local-decay theorems are kept.
Reuse rationale: reference infrastructure (Fourier representation of `C²` waves, the causal
fundamental solution kernels and their odd/even-dimensional support and decay estimates) on
which `Library.Wave.eq_zero_of_norm_add_lt_of_odd` and
`Library.Wave.tendsto_setIntegral_abs_sq_of_even` rest; it stays in Contrib as a
batch-specific port of a long reference cone. -/

namespace Library
open _root_.Library

open Real MeasureTheory SchwartzMap
open scoped FourierTransform RealInnerProductSpace LineDeriv ComplexConjugate

noncomputable section

namespace FourierSchwartz
open _root_.Library.FourierSchwartz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The normalisation constant `(2π)^{-d/2}` of the unitary Fourier transform on `V`,
`d = dim V`. -/
def unitaryConst (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : ℝ :=
  (2 * π) ^ (-(Module.finrank ℝ V : ℝ) / 2)

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

section EuclideanSpace

variable {d : ℕ}

end EuclideanSpace

section Unitary

/-- Scaling `x ↦ c • x`, `c ≠ 0`, as a continuous linear equivalence of `V`. -/
def scaleEquiv (c : ℝ) (hc : c ≠ 0) : V ≃L[ℝ] V :=
  (LinearEquiv.smulOfNeZero ℝ V c hc).toContinuousLinearEquiv

omit [MeasurableSpace V] [BorelSpace V] in
/-- If `c ≠ 0`, then `scaleEquiv c hc x` equals `c • x`. -/
@[simp] lemma scaleEquiv_apply (c : ℝ) (hc : c ≠ 0) (x : V) : scaleEquiv c hc x = c • x := by
  simp [scaleEquiv]

variable {d : ℕ}

end Unitary

section Gaussian

variable {d : ℕ}

end Gaussian

section Plancherel

end Plancherel

section Symmetries

/-- Scaling: `𝓕 (f(c ·)) (ξ) = |c|^{-d} 𝓕f(ξ/c)` for `c ≠ 0`. -/
theorem fourier_comp_smul_apply (f : V → E) {c : ℝ} (hc : c ≠ 0) (ξ : V) :
    𝓕 (fun x => f (c • x)) ξ = |(c ^ Module.finrank ℝ V)⁻¹| • 𝓕 f (c⁻¹ • ξ) := by
  simp only [Real.fourier_eq]
  rw [← Measure.integral_comp_smul volume (fun y => 𝐞 (-⟪y, c⁻¹ • ξ⟫) • f y) c]
  refine congrArg (fun g : V → E => ∫ x, g x) ?_
  funext x
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- Scaling for the inverse transform: `𝓕⁻ (g(c ·)) (x) = |c|^{-d} 𝓕⁻ g (x/c)` for `c ≠ 0`. -/
theorem fourierInv_comp_smul_apply (g : V → E) {c : ℝ} (hc : c ≠ 0) (x : V) :
    𝓕⁻ (fun ξ => g (c • ξ)) x = |(c ^ Module.finrank ℝ V)⁻¹| • 𝓕⁻ g (c⁻¹ • x) := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg, fourier_comp_smul_apply g hc,
    smul_neg]

end Symmetries

section Heisenberg

variable {d : ℕ}

end Heisenberg

section Laplacian

open scoped Laplacian

variable [CompleteSpace E]

end Laplacian

section IntervalIndicator

end IntervalIndicator

end FourierSchwartz

end

end Library

end GraduateBatchB50
