import Mathlib
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.FourierSobolev

namespace GraduateBatchB265
open _root_.Library

/-! Reference dependency of batch B265 (problem GT1345): the declarations of the cone of the sharpness counterexample
`SobolevEmbeddingSharp.memHs_counterexample` (`PDE/FunctionSpaces/SobolevSpace/SobolevEmbeddingSharpness.lean`):
the profile `⟨ξ⟩^{−d}/(1 + log⟨ξ⟩²)`, its dyadic-annuli integrals, and the Gaussian facts of
`PDE/Background/HarmonicAnalysis/FourierPositiveBounded.lean`, ported with namespaces moved under `Library`.
Reuse rationale: the borderline `s = d/2` counterexample to `Hˢ ⊂ L^∞` and the dyadic annulus integrals; kept in
Contrib as reference infrastructure. -/

noncomputable section

/-! ### From `PDE/Background/CalculusMeasureTheory/DyadicAnnuliIntegrals.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Metric Filter Topology
open scoped ENNReal
namespace DyadicAnnuli
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable (V) in
/-- The dyadic annulus `A_k = {ξ : 2^k ≤ ‖ξ‖ < 2^{k+1}}`. -/
def annulus (k : ℕ) : Set V := ball 0 (2 ^ (k + 1)) \ ball 0 (2 ^ k)
variable (V) in
/-- The integrand `⟨ξ⟩^{−d} / (1 + log(1 + ‖ξ‖²))`. -/
def bracketDivLog (ξ : V) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ (-((Module.finrank ℝ V : ℝ) / 2)) / (1 + Real.log (1 + ‖ξ‖ ^ 2))
end DyadicAnnuli
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/FourierPositiveBounded.lean` -/
namespace Library
open _root_.Library
open MeasureTheory FourierTransform Complex Filter Topology
open scoped ENNReal
namespace FourierPositiveBounded
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable (V) in
/-- The Gaussian `ξ ↦ exp(−b‖ξ‖²)`, as a complex-valued function on `V`. -/
def gaussianFn (b : ℝ) : V → ℂ := fun ξ => cexp (-(b : ℂ) * ‖ξ‖ ^ 2)
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `gaussianFn V b ξ` equals `((Real.exp (-b * ‖ξ‖ ^ 2) : ℝ) : ℂ)`. -/
theorem gaussianFn_eq_ofReal (b : ℝ) (ξ : V) :
    gaussianFn V b ξ = ((Real.exp (-b * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  unfold gaussianFn
  rw [Complex.ofReal_exp]
  push_cast
  ring_nf
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The norm of `gaussianFn V b ξ` equals the exponential of `-b * ‖ξ‖ ^ 2`. -/
theorem norm_gaussianFn (b : ℝ) (ξ : V) : ‖gaussianFn V b ξ‖ = Real.exp (-b * ‖ξ‖ ^ 2) := by
  rw [gaussianFn_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
/-- If `0 < b`, then `gaussianFn V b` is integrable. -/
theorem integrable_gaussianFn {b : ℝ} (hb : 0 < b) : Integrable (gaussianFn V b) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := (b : ℂ))
    (by simpa using hb) 0 0
  refine h.congr (Eventually.of_forall fun v => ?_)
  simp [gaussianFn]
end FourierPositiveBounded
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/SobolevEmbeddingSharpness.lean` -/
namespace Library
open _root_.Library
open MeasureTheory FourierTransform Filter Topology Metric
open scoped ENNReal
namespace SobolevEmbeddingSharp
open FourierSobolevL2 DyadicAnnuli
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable (V) in
/-- The Fourier-side profile `F(ξ) = ⟨ξ⟩^{−d} / (1 + log(1 + |ξ|²))`, as a complex function. -/
def profile : V → ℂ := fun ξ => (bracketDivLog V ξ : ℂ)
end SobolevEmbeddingSharp
end Library

end

end GraduateBatchB265
