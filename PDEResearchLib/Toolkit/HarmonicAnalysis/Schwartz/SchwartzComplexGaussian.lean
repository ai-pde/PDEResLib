import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.SchwartzParametricFamilies

/-!
# Complex Gaussians `x ↦ e^{−b|x|²}` (`Re b > 0`) are Schwartz functions

On a real inner product space `V` and for `b ∈ ℂ` with `Re b > 0`, the complex Gaussian
`G_b(x) = exp(−b‖x‖²)` is a Schwartz function (`ComplexGaussianSchwartz.gaussianS b hb : 𝓢(V, ℂ)`).
The decay estimates are obtained from the Faà di Bruno bound `norm_iteratedFDeriv_comp_le` applied
to `G_b = h_b ∘ q` with `h_b(u) = e^{−bu}` on `ℝ` (all of whose derivatives are `(−b)^i e^{−bu}`) and
`q(x) = ‖x‖²` (temperate growth), together with the elementary bound
`(1+t)^N e^{−βt²} ≤ 2^N (1 + N!/β^N)` (`one_add_pow_mul_exp_le`).

With Mathlib's `𝓕f(ξ) = ∫ e^{−2πi⟨x,ξ⟩} f(x) dx` on a finite-dimensional `V` of dimension `d`,
`𝓕 G_b (ξ) = (π/b)^{d/2} e^{−π²|ξ|²/b}` (`fourier_gaussianS`), so that
`|𝓕 G_b(ξ)| = (π/|b|)^{d/2} e^{−π²|ξ|² Re(1/b)}` (`norm_fourier_gaussianS`).
-/

open Real MeasureTheory SchwartzMap
open scoped FourierTransform ContDiff

noncomputable section

namespace ComplexGaussianSchwartz

/-! ### The one-dimensional profile `h_b(u) = e^{−bu}` -/

/-- `h_b(u) = exp(−b u)`, `u ∈ ℝ`. -/
def expNeg (b : ℂ) (u : ℝ) : ℂ :=
  toolkit_unfold% (_root_.Library.ComplexGaussianSchwartz.expNeg b u)

/-! ### The elementary bound `(1+t)^N e^{−βt²} ≤ 2^N (1 + N!/β^N)` -/

/-! ### The complex Gaussian on `V` -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The complex Gaussian `x ↦ exp(−b‖x‖²)`, `Re b > 0`, as a Schwartz function. -/
def gaussianS (b : ℂ) (hb : 0 < b.re) : 𝓢(V, ℂ) :=
  toolkit_unfold% (_root_.Library.ComplexGaussianSchwartz.gaussianS b hb)

/-- If `0 < b.re`, then `gaussianS b hb x` equals `Complex.exp (-b * ‖x‖ ^ 2)`. -/
@[simp] theorem gaussianS_apply (b : ℂ) (hb : 0 < b.re) (x : V) :
    gaussianS b hb x = Complex.exp (-b * ‖x‖ ^ 2) :=
  _root_.Library.ComplexGaussianSchwartz.gaussianS_apply b hb x

/-! ### Fourier transform -/

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

end ComplexGaussianSchwartz

end

-- Keep the generated equation and congruence lemmas available to importers.
toolkit_realize
  ComplexGaussianSchwartz.expNeg.eq_1
