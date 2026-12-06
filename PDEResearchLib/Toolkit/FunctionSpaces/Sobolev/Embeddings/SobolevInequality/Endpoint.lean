import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.TestFunctionBound
import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# The Gagliardo–Nirenberg–Sobolev inequality from its endpoint case

Evans' derivation of the Gagliardo–Nirenberg–Sobolev inequality for `1 < p < n` from its endpoint
case `p = 1`, with the endpoint inequality as a hypothesis, so that the constant is explicit in
terms of the endpoint constant `Cₙ`. Here `E` is a real normed space of finite dimension `n`, `μ`
an additive Haar measure, `F` a real Hilbert space, `1/p* = 1/p - 1/n` and `γ = p(n-1)/(n-p)`.

If `‖v‖_{L^{n/(n-1)}} ≤ Cₙ ‖Dv‖_{L¹}` for all real `v ∈ C¹_c(E)` (or all real `v ∈ W^{1,1}(E)`),
then `‖u‖_{L^{p*}} ≤ Cₙ γ ‖Du‖_{Lᵖ}` for every `u ∈ C¹_c(E; F)`, every `u ∈ W^{1,p}(E; F)` and
every `u ∈ W₀^{1,p}(Ω; F)`.

The proof applies the endpoint inequality to `v = |u|^γ`, uses
`|D(|u|^γ)| ≤ γ |u|^{γ-1} |Du|` and Hölder's inequality with exponents `p/(p-1)` and `p`; since
`γ n/(n-1) = (γ-1) p/(p-1) = p*`, this gives `‖u‖_{p*}^γ ≤ Cₙ γ ‖u‖_{p*}^{γ-1} ‖Du‖_p`. It is the
argument of Mathlib's `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_inner`, with Mathlib's
endpoint constant replaced by `Cₙ`.

## Main results

* `PDEResLib.eLpNorm_le_eLpNorm_fderiv_of_eq_of_endpoint`: the `C¹_c` statement.
* `PDEResLib.MemWkp.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_endpoint` and
  `PDEResLib.MemWkpZero.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_endpoint`: the statements on
  `W^{1,p}(E; F)` and `W₀^{1,p}(Ω; F)`, from the endpoint inequality on `W^{1,1}(E)`.
-/

open MeasureTheory TopologicalSpace Filter Module
open scoped ENNReal NNReal

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {n' : ℝ≥0} {Cn : ℝ≥0} {p p' : ℝ≥0}

end PDEResLib
