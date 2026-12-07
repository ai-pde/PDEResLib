import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.FourierTransform
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierMultipliers
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.SingularIntegrals
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.FourierMultipliers
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.Ref.LittlewoodPaleyRef

namespace GraduateBatchB273
open _root_.Library

/-! ## L502: The Littlewood–Paley square function: smooth decompositions, weak type `(1,1)`, endpoint counterexamples, sharp dyadic projections -/

/-!
**Smooth decompositions.** For `ψ : V → ℂ` and `k ∈ ℤ` put `ψ_k(x) = 2^{kd} ψ(2^k x)`
(`Library.FourierSchwartz.scaledKernel ψ (2^k)`), `P_k f = ψ_k ⋆ f` and
`Sf(x) = (Σ_{k∈ℤ} |P_k f(x)|²)^{1/2}` (`LittlewoodPaleySquare.squareFunction`, `ℝ≥0∞`-valued).
`ψ ∈ 𝓢` **generates a smooth Littlewood–Paley decomposition**
(`LittlewoodPaleySquare.IsSmoothDecomposition`) when `ψ ≠ 0`, `𝓕ψ` is supported in an annulus
`r₁ ≤ |ξ| ≤ r₂` and `Σ_k 𝓕ψ(2^{−k}ξ) = 1` for `ξ ≠ 0`. Results: `∫ψ = 0`, gradient decay of the
dilates, bounded overlap of the symbols, the `L²` bound `∫ (Sf)² ≤ A ∫ |f|²`, the weak type
`(1,1)` of `S`, and the failure of the
strong `L¹` and the `L^∞` bounds.

**Sharp dyadic projections** on `L²(ℝ)`: `P_k f = 𝓕⁻(𝟙_{[2^k,2^{k+1})} 𝓕f)`
(`LittlewoodPaleySquare.sharpProj`, the Library's `L²` multiplier with an indicator symbol);
the `p = 2` identity `∫ (Sf)² = ∫_{(0,∞)} |𝓕f|²` and the non-smoothness of the random-sign
symbols `Σ_k ε_k 𝟙_{[2^k,2^{k+1})}`.

References: `PDE/Background/HarmonicAnalysis/LittlewoodPaleySquareFunction.lean`,
`LittlewoodPaleyKernelEstimates.lean`, `LittlewoodPaleySquareL2.lean`,
`LittlewoodPaleyWeakType.lean`, `LittlewoodPaleyL1Counterexample.lean`,
`LittlewoodPaleyLinftyCounterexample.lean`, `SharpDyadicSquareFunction.lean`,
`FourierProjections.lean`.
-/

namespace Library
open _root_.Library

section
open MeasureTheory SchwartzMap Set Filter Topology
open scoped FourierTransform ENNReal Convolution

noncomputable section

namespace LittlewoodPaleySquare
open _root_.Library.LittlewoodPaleySquare

section Smooth

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The **Littlewood–Paley square function** `Sf(x) = (Σ_{k∈ℤ} |ψ_k ⋆ f(x)|²)^{1/2} ∈ [0, ∞]`,
`ψ_k(x) = 2^{kd} ψ(2^k x)`.
Encoding: `ℝ≥0∞`-valued (divergent sums are `∞`, not a junk value), the generator a plain
function `ψ : V → ℂ`, the dilates `Library.FourierSchwartz.scaledKernel ψ (2^k)` and the pieces
Mathlib's convolution `⋆[ContinuousLinearMap.mul ℂ ℂ, volume]` (so Young's inequality applies;
`ConvolutionL2.conv_eq_convolution` converts to the Calderón–Zygmund `conv`).
Reference: `LittlewoodPaleySquare.squareFunction`
(`PDE/Background/HarmonicAnalysis/LittlewoodPaleySquareFunction.lean`). -/
def squareFunction (ψ : V → ℂ) (f : V → ℂ) (x : V) : ℝ≥0∞ :=
  (∑' k : ℤ, ‖(FourierSchwartz.scaledKernel ψ ((2 : ℝ) ^ k) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
    f) x‖ₑ ^ 2) ^ (1 / 2 : ℝ)

/-- `ψ ∈ 𝓢(V, ℂ)` **generates a smooth Littlewood–Paley decomposition** `f = Σ_k ψ_k ⋆ f`:
`ψ ≠ 0`, `𝓕ψ` is supported in an annulus `{r₁ ≤ |ξ| ≤ r₂}`, `0 < r₁ < r₂`, and the dilated
symbols form a partition of unity `Σ_k 𝓕ψ(2^{−k}ξ) = 1` for `ξ ≠ 0`.
Reference: `LittlewoodPaleySquare.IsSmoothDecomposition`
(`PDE/Background/HarmonicAnalysis/LittlewoodPaleySquareFunction.lean`). -/
structure IsSmoothDecomposition (ψ : 𝓢(V, ℂ)) : Prop where
  /-- `ψ` is nonzero. -/
  ne_zero : ψ ≠ 0
  /-- The Fourier transform of `ψ` vanishes outside a closed annulus with strictly positive inner
  radius. -/
  annular : ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧
    ∀ ξ : V, 𝓕 (ψ : V → ℂ) ξ ≠ 0 → r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂
  /-- For every `ξ : V`, if `ξ` is nonzero, then `(fun k : ℤ => 𝓕 (ψ : V → ℂ) ((2 : ℝ) ^ (-k) •
  ξ))` has sum `1`. -/
  partition : ∀ ξ : V, ξ ≠ 0 → HasSum (fun k : ℤ => 𝓕 (ψ : V → ℂ) ((2 : ℝ) ^ (-k) • ξ)) 1

end Smooth

section Euclidean

variable {n : ℕ}

end Euclidean

section Sharp

end Sharp

end LittlewoodPaleySquare

end

end

end Library

end GraduateBatchB273
