import Mathlib.MeasureTheory.Measure.SeparableMeasure
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Zero

/-!
# Separability of `W^{k,p}(Ω)`, `H^k₀(Ω)` and `H^{-k}(Ω)`

Let `E` be a finite-dimensional real inner-product space with an s-finite Borel measure `μ`,
`Ω ⊆ E` any open set (no boundedness or regularity), `F` a separable real Banach space and
`1 ≤ p < ∞`. Then `W^{k,p}(Ω; F)` is second-countable, hence separable; so are its subspace
`W₀^{k,p}(Ω; F)`, the Hilbert space `H^k₀(Ω; F)` and (for a Haar measure) its dual `H^{-k}(Ω; F)`.

## Main results

* `PDEResLib.FrobeniusMultilinear.instSecondCountableTopology`: `FrobeniusMultilinear E F j` is
  second-countable when `F` is.
* `PDEResLib.WkpSpace.instSecondCountableTopology`: `W^{k,p}(Ω; F)` is second-countable for
  `p < ∞` (as an instance, under `Fact (p ≠ ∞)`, as for Mathlib's `Lp.SecondCountableTopology`);
  `PDEResLib.WkpZero.instSecondCountableTopology`: the same for the subspace `W₀^{k,p}(Ω; F)`.
* `PDEResLib.HkZero.instSecondCountableTopology`, `PDEResLib.HkNeg.instSecondCountableTopology`:
  `H^k₀(Ω; F)` and `H^{-k}(Ω; F)` are second-countable (no hypothesis on `Ω`).

## Implementation notes

`W^{k,p}(Ω; F)` embeds isometrically into the finite product
`Π_{j ≤ k} Lᵖ(Ω; FrobeniusMultilinear E F j)` (`PDEResLib.WkpSpace.toPiLpₗᵢ`), and `Lᵖ` of an
s-finite measure on the countably generated Borel σ-algebra of `E` with separable values is
second-countable for `p < ∞` (Mathlib's `MeasureTheory.Lp.SecondCountableTopology`). The dual
`H^{-k}(Ω; F)` is the image of `H^k₀(Ω; F)` under the Riesz isometry `PDEResLib.HkZero.riesz`.
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace PDEResLib

/-- `FrobeniusMultilinear E F j` is second-countable when `F` is: it embeds isometrically into
the finite product `PiLp 2 (fun _ => F)` (`PDEResLib.FrobeniusMultilinear.toPiLpStdₗᵢ`). -/
instance FrobeniusMultilinear.instSecondCountableTopology {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [SecondCountableTopology F] {j : ℕ} :
    SecondCountableTopology (FrobeniusMultilinear E F j) :=
  (FrobeniusMultilinear.toPiLpStdₗᵢ E F j).isometry.isEmbedding.secondCountableTopology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {k : ℕ}

/-- **`W^{k,p}(Ω; F)` is second-countable**, hence separable, for every open `Ω`, an s-finite
measure `μ`, `1 ≤ p < ∞` and a separable Banach space `F`. -/
instance WkpSpace.instSecondCountableTopology [SFinite μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (p ≠ ∞)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [SeparableSpace F] : SecondCountableTopology (WkpSpace μ Ω p k F) :=
  haveI := UniformSpace.secondCountable_of_separable F
  (WkpSpace.toPiLpₗᵢ μ Ω p k F).isometry.isEmbedding.secondCountableTopology

/-- **`W₀^{k,p}(Ω; F)` is second-countable**, hence separable, for every open `Ω`, an s-finite
measure `μ`, `1 ≤ p < ∞` and a separable Banach space `F` (a subspace of `W^{k,p}(Ω; F)`). -/
instance WkpZero.instSecondCountableTopology [SFinite μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (p ≠ ∞)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [SeparableSpace F] : SecondCountableTopology (WkpZero μ Ω p k F) :=
  inferInstance

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [SeparableSpace F]

/-- **`H^k₀(Ω; F)` is second-countable**, hence separable, for every open `Ω`, an s-finite
measure `μ` and a separable Hilbert space `F`. -/
instance HkZero.instSecondCountableTopology [SFinite μ] :
    SecondCountableTopology (HkZero μ Ω k F) :=
  haveI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  inferInstance

/-- **`H^{-k}(Ω; F)` is second-countable**, hence separable, for every open `Ω`, a Haar measure
`μ` and a separable Hilbert space `F`: it is the image of `H^k₀(Ω; F)` under the Riesz
isometry. -/
instance HkNeg.instSecondCountableTopology [μ.IsAddHaarMeasure] :
    SecondCountableTopology (HkNeg μ Ω k F) :=
  haveI : SeparableSpace (HkNeg μ Ω k F) :=
    (HkZero.riesz μ Ω k F).surjective.denseRange.separableSpace (HkZero.riesz μ Ω k F).continuous
  UniformSpace.secondCountable_of_separable _

end PDEResLib
