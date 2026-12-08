import Mathlib

/-! ## L583: The Hardy–Littlewood maximal function on `ℝᵈ` and fractional integrals: the uncentered ball maximal function on a finite-dimensional inner product space, its weak `(1,1)` and strong `(a,a)` bounds, Hedberg's pointwise estimate and the Hardy–Littlewood–Sobolev bound for `fracIntegral`/`rieszPot` -/

/-!
# Hardy–Littlewood maximal function and Hardy–Littlewood–Sobolev inequality on `V` (port)

Ported from the reference modules `PDE/Background/HarmonicAnalysis/HardyLittlewoodMaximalND.lean`,
`HardyLittlewoodSobolevND.lean`, `RieszPotentialLpLq.lean` (and one lemma each of
`HardyLittlewoodSobolevOneDimProof.lean`, `CriticalSobolevEmbeddingND.lean`): the uncentered maximal
function on a finite-dimensional real inner product space, its weak `(1,1)` and strong `(a,a)` bounds,
and Hedberg's proof of the HLS inequality for the fractional integral.
-/

set_option linter.unusedSectionVars false

noncomputable section

/-! ### From `PDE/Background/HarmonicAnalysis/HardyLittlewoodMaximalND.lean` -/
namespace Library
open MeasureTheory Set Metric
open scoped ENNReal
namespace HardyLittlewoodMaximalND
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- The average of `g` over the ball `B(x, r)`. -/
noncomputable def avg (g : V → ℝ≥0∞) (x : V) (r : ℝ) : ℝ≥0∞ :=
  (∫⁻ s in ball x r, g s) / volume (ball x r)
/-- The uncentered Hardy–Littlewood maximal function of `g : V → ℝ≥0∞`. -/
noncomputable def maximal (g : V → ℝ≥0∞) (t : V) : ℝ≥0∞ :=
  ⨆ (x : V) (r : ℝ) (_ : 0 < r) (_ : t ∈ ball x r), avg g x r
/-- The dilation factor of the weak-type bound: `4ᵈ`. -/
noncomputable def dilConst (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : ℝ := 4 ^ Module.finrank ℝ V
/-- The strong-type constant `2 · 4ᵈ · a 2^{a−1}/(a−1)` of the maximal theorem. -/
noncomputable def strongConst (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (a : ℝ) : ℝ := 2 * dilConst V * a * 2 ^ (a - 1) / (a - 1)
end HardyLittlewoodMaximalND
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/HardyLittlewoodSobolevOneDimProof.lean` -/
namespace Library
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology
namespace HLSOneDimRef
end HLSOneDimRef
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/HardyLittlewoodSobolevND.lean` -/
namespace Library
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology
namespace HardyLittlewoodSobolevND
open HardyLittlewoodMaximalND
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- The fractional integral `(I_β g)(t) = ∫ |t − s|^{−β} g(s) ds` of `g : V → ℝ≥0∞`. -/
noncomputable def fracIntegral (β : ℝ) (g : V → ℝ≥0∞) (t : V) : ℝ≥0∞ :=
  ∫⁻ s, ‖t - s‖ₑ ^ (-β) * g s
/-- The `L^r(V)` norm `(∫⁻ |g|^r)^{1/r}` of `g : V → ℝ≥0∞`. -/
noncomputable def lpNorm (r : ℝ) (g : V → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ t, g t ^ r) ^ (1 / r)
/-- The volume of the unit ball, as a real number. -/
noncomputable def unitBallVol (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] : ℝ :=
  (volume (ball (0 : V) 1)).toReal
/-- The constant of the near-part estimate: `4^d c_d ρ/(1 − ρ)`, `ρ = 2^{β−d}`. -/
noncomputable def nearConst (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (β : ℝ) : ℝ :=
  dilConst V * unitBallVol V * (2 : ℝ) ^ (β - Module.finrank ℝ V) /
    (1 - (2 : ℝ) ^ (β - Module.finrank ℝ V))
/-- The constant of the kernel integral: `2^d c_d/(1 − 2^{d−γ})`. -/
noncomputable def farKernelConst (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (γ : ℝ) : ℝ :=
  2 ^ Module.finrank ℝ V * unitBallVol V / (1 - (2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) - γ))
/-- The constant of the far-part estimate: `C_{βa'}^{1/a'}`, `a' = a/(a−1)`. -/
noncomputable def farConst (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (β a : ℝ) : ℝ :=
  (farKernelConst V (β * (a / (a - 1)))) ^ (1 / (a / (a - 1)))
/-- The base of the HLS constant: `2^b C₁^a C₂^{b−a} C_a`. -/
noncomputable def hlsBase (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (β a b : ℝ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ b * ENNReal.ofReal (nearConst V β) ^ a * ENNReal.ofReal (farConst V β a) ^ (b - a) *
    ENNReal.ofReal (strongConst V a)
/-- The HLS constant (an extended real), `(2^b C₁^a C₂^{b−a} C_a)^{1/b}`. -/
noncomputable def hlsConstENN (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (β a b : ℝ) : ℝ≥0∞ :=
  hlsBase V β a b ^ (1 / b)

end HardyLittlewoodSobolevND
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/CriticalSobolevEmbeddingND.lean` -/
namespace Library
open MeasureTheory Set Metric Filter SchwartzMap
open scoped ENNReal FourierTransform RealInnerProductSpace ComplexConjugate
namespace CriticalSobolevEmbeddingND
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end CriticalSobolevEmbeddingND
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/RieszPotentialLpLq.lean` -/
namespace Library
open MeasureTheory Set
open scoped ENNReal
namespace RieszPotentialLpLq
open HardyLittlewoodSobolevND
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- The Riesz potential `I_β g(x) = ∫ ‖x − y‖^{−β} g(y) dy` of a complex-valued function
(Bochner integral; `0` where the integrand is not integrable). -/
def rieszPot (β : ℝ) (g : V → ℂ) (x : V) : ℂ := ∫ y, ((‖x - y‖ ^ (-β) : ℝ) : ℂ) * g y
end RieszPotentialLpLq
end Library

end

/-! ## L584: The Hardy–Littlewood–Sobolev inequality on `ℝᵈ` for Mathlib convolution with `|z|^{−β}`: `‖|·|^{−β} ⋆ g‖_{L^b} ≤ C ‖g‖_{L^a}`, `1/b = 1/a − (d − β)/d` -/

/-!
The Hardy–Littlewood–Sobolev inequality itself (not as a hypothesis), in
Riesz-potential form on any nontrivial finite-dimensional real inner product space `V`,
`d = dim V`: for `0 < β < d` and `1 < a < b`, `1/b = 1/a − (d − β)/d`,
`‖|·|^{−β} ∗ g‖_{L^b} ≤ C ‖g‖_{L^a}`.

Encoding: the Riesz potential `I g(x) = ∫ |x − y|^{−β} g(y) dy` is Mathlib's convolution
`(fun z => (‖z‖ ^ (-β) : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g` (`= ∫ |t|^{−β} g(x − t) dt`,
the same integral after `y = x − t`; `0` where the integrand is not integrable, as for the
reference's Bochner `rieszPot`), so no potential definition is introduced and Mathlib's
convolution API applies; the Library's `RieszPotential.kernelSetPotential` is real-valued and over
a set, so it does not serve complex `Lᵃ` data on the whole space.

Reference: `PDE/Background/HarmonicAnalysis/RieszPotentialLpLq.lean` (and Hedberg's proof in
`HardyLittlewoodSobolevND.lean`, `HardyLittlewoodMaximalND.lean`).
-/

namespace Library

open MeasureTheory
open scoped ENNReal Convolution

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end

end Library
