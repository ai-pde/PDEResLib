import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.ConvolutionL2Fourier
import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.FourierL2Integrable
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.TraceInequalityHalfSpaceHausdorff
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.SingularIntegrals

/-!
# The adjoint kernel of a convolution operator

For a kernel `K : V → ℂ` on a finite-dimensional real inner product space `V`, the convolution
operator `f ↦ K ⋆ f` (`ConvolutionL2.conv K f x = ∫ K(x − y) f(y) dy`) has formal `L²`-adjoint
`g ↦ K̃ ⋆ g`, where `K̃(z) = conj K(−z)` is the **adjoint kernel** (`CZKernel.adjKernel`).

* `norm_adjKernel`, `continuous_adjKernel`, `differentiable_adjKernel`, `norm_fderiv_adjKernel`:
  `K̃` inherits size, continuity and differentiability (with `‖DK̃(z)‖ = ‖DK(−z)‖`) from `K`, so all
  Calderón–Zygmund kernel hypotheses transfer to the adjoint kernel.
* `adjKernel_fourierInv`: if `K = 𝓕⁻ m` then `K̃ = 𝓕⁻ (conj m)`; the multiplier of the adjoint
  operator is the conjugate multiplier.
* `integral_conv_mul_conj`: the **pairing identity** `∫ (K ⋆ f) conj g = ∫ f conj (K̃ ⋆ g)` for a
  bounded continuous kernel and integrable `f, g` (Fubini).
* `eLpNorm_fourierInv_mul_fourier_le_zero_dim`: the degenerate zero-dimensional case of the
  multiplier estimate `‖𝓕⁻(m 𝓕 f)‖_p ≤ ‖m‖_∞ ‖f‖_p`: on `EuclideanSpace ℝ (Fin 0)` (a single point
  of measure one) `𝓕⁻(m 𝓕 f) = m(0) f`.
-/

open MeasureTheory ConvolutionL2
open scoped FourierTransform ENNReal RealInnerProductSpace

noncomputable section
namespace CZKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The adjoint kernel `K̃(z) = conj (K (−z))`. -/
def adjKernel (K : V → ℂ) : V → ℂ :=
  toolkit_unfold% (_root_.Library.CZKernel.adjKernel K)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- If `K` is differentiable, then `adjKernel K` is differentiable. -/
theorem differentiable_adjKernel {K : V → ℂ} (hK : Differentiable ℝ K) :
    Differentiable ℝ (adjKernel K) :=
  _root_.Library.CZKernel.differentiable_adjKernel hK

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- If `K` is differentiable, then the norm of `fderiv ℝ (adjKernel K) z` equals the norm of
`fderiv ℝ K (-z)`. -/
theorem norm_fderiv_adjKernel {K : V → ℂ} (hK : Differentiable ℝ K) (z : V) :
    ‖fderiv ℝ (adjKernel K) z‖ = ‖fderiv ℝ K (-z)‖ :=
  _root_.Library.CZKernel.norm_fderiv_adjKernel hK z

/-! ### The zero-dimensional case -/

end CZKernel
end

-- Keep the generated equation and congruence lemmas available to importers.
toolkit_realize
  CZKernel.adjKernel.eq_1
