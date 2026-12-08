import Mathlib

/-! ## L364: Internal apparatus of the classical Fourier-series theorems: the reference port behind piecewise C¹ decay, Parseval, Dini's criterion and periodic solutions of f'' + Λf = g -/

/-!
# Fourier-series apparatus (reference port)

The proof cone behind the public L138 results on piecewise `C¹` decay, Parseval on `(0, L)` and
`(−L, L)`, the Dini–Lipschitz criterion, sine series of Lipschitz functions and the periodic
solutions of `f'' + Λ f = g` (`Library/HarmonicAnalysis/FourierSeriesReal.lean`). It keeps the
reference encodings, in `…Ref` namespaces under `Library`:

* `FourierSeriesRealRef`: the coefficients `cosCoeff f n`, `sinCoeff f n` on `[−π, π]` and their
  integration-by-parts identities;
* `TrigOrthogonalityRef`: sine orthogonality on `[0, π]`;
* `FourierL2Ref`: Parseval on `(a, b]` for real `L²` data, the reflected extension `reflExt`;
* `OrthogonalSystemRef`, `FourierFullRef`, `FourierSineRef`: complete orthogonal systems, Parseval
  on `(−L, L)` and for the sine system on `(0, L)`, the sine coefficients `sineCoeff l f n`, the sine
  partial sums `sinePartialSum`, the odd extension `oddExt` and pointwise convergence of sine series;
* `FourierDecayRef`: the structure `PiecewiseC1` (the same fields as `Library.PiecewiseC1`), the
  coefficients on `[−L, L]`, integration by parts along a partition, `O(1/n)` decay and the
  derivative identity;
* `FourierSeriesRef`: trigonometric series `term`/`partialSum`, the Weierstrass bound, the circle
  lift of a periodic function, the Dirichlet kernel and Dini's criterion, the exponential
  coefficients `expCoeff` and the resonance analysis of `f'' + Λ f = g`.

Adapted from `PDE/Background/FunctionalAnalysis/` (`FourierSeriesReal`, `TrigOrthogonalitySine`,
`FourierL2Parseval`, `OrthogonalSystemL2Interval`, `FourierFullL2Completeness`, `FourierSineSeries`,
`FourierSineL2Completeness`, `FourierCoefficientDecay`, `FourierCoefficientDerivativeIdentity`,
`FourierSeriesUniform`, `FourierDirichletKernel`, `FourierSineCoefficientPiecewiseC1`,
`FourierSineOddExtension`, `FourierSeriesODEResonance`) and
`PDE/Background/CalculusMeasureTheory/ContDiffTwoOfDeriv1D`.
-/

noncomputable section

/-! ### From `PDE/Background/FunctionalAnalysis/FourierSeriesReal.lean` -/
namespace Library
open MeasureTheory Real Set Filter Topology
open scoped ENNReal NNReal Interval
namespace FourierSeriesRealRef
/-- The real sine Fourier coefficient `b_n = (1/π) ∫_{-π}^{π} f x * sin (n x) dx`. -/
def sinCoeff (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (1 / π) * ∫ x in (-π)..π, f x * Real.sin (n * x)
/-- The zeroth sine coefficient always vanishes. -/
@[simp] theorem sinCoeff_zero (f : ℝ → ℝ) : sinCoeff f 0 = 0 := by
  simp [sinCoeff]
/-- A continuous `2π`-periodic function lifts to a continuous function on
`AddCircle (2 * π)`. -/
theorem continuous_periodic_lift {β : Type*} [TopologicalSpace β] {f : ℝ → β}
    (hf : Continuous f) (hper : Function.Periodic f (2 * π)) :
    Continuous (hper.lift : AddCircle (2 * π) → β) :=
  hf.quotient_liftOn' _
end FourierSeriesRealRef
end Library

/-! ### From `PDE/Background/FunctionalAnalysis/TrigOrthogonalitySine.lean` -/
namespace Library
open Real MeasureTheory intervalIntegral
namespace TrigOrthogonalityRef
end TrigOrthogonalityRef
end Library

/-! ### From `PDE/Background/FunctionalAnalysis/FourierL2Parseval.lean` -/
namespace Library
open MeasureTheory intervalIntegral Real Set Filter Topology
namespace FourierL2Ref
variable {a b : ℝ} {g : ℝ → ℝ}
variable {s L : ℝ} {f : ℝ → ℝ}
end FourierL2Ref
end Library

/-! ### From `PDE/Background/FunctionalAnalysis/OrthogonalSystemL2Interval.lean` -/
namespace Library
open MeasureTheory intervalIntegral Real Set Filter Topology FourierL2Ref
namespace OrthogonalSystemRef
/-- The coefficient `βₙ(f) = (∫_a^b f eₙ)/νₙ` of `f` with respect to `eₙ`, `νₙ = ∫_a^b eₙ²`. -/
noncomputable def coeff (a b : ℝ) (e : ℕ → ℝ → ℝ) (ν : ℕ → ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (∫ x in a..b, f x * e n x) / ν n
/-- **Complete orthogonal system on `(a, b)`**: continuous `eₙ` with `|eₙ| ≤ 1`, orthogonal with
`∫_a^b eₙ² = νₙ > 0`, and Parseval's identity for every `f ∈ L²(a, b)`. -/
structure IsCompleteOrthogonal (a b : ℝ) (e : ℕ → ℝ → ℝ) (ν : ℕ → ℝ) : Prop where
  /-- `a` is strictly less than `b`. -/
  lt : a < b
  /-- For every `n`, `e n` is continuous. -/
  continuous : ∀ n, Continuous (e n)
  /-- For every `n x`, the absolute value of `e n x` is bounded above by `1`. -/
  abs_le_one : ∀ n x, |e n x| ≤ 1
  /-- For every `n`, `ν n` is positive. -/
  pos : ∀ n, 0 < ν n
  /-- For every `m n`, `∫ x in a..b, e m x * e n x` equals `if m = n then ν m else 0`. -/
  orth : ∀ m n, ∫ x in a..b, e m x * e n x = if m = n then ν m else 0
  /-- For every `f : ℝ → ℝ`, if `f` belongs to $L^2$ with respect to `volume.restrict (Ioc a b)`,
  then `fun n => ν n * coeff a b e ν f n ^ 2` has sum `(∫ x in a..b, f x ^ 2)`. -/
  parseval : ∀ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Ioc a b)) →
    HasSum (fun n => ν n * coeff a b e ν f n ^ 2) (∫ x in a..b, f x ^ 2)
variable {a b : ℝ} {e : ℕ → ℝ → ℝ} {ν : ℕ → ℝ} {f g : ℝ → ℝ} {c : ℕ → ℝ}
end OrthogonalSystemRef
end Library

/-! ### From `PDE/Background/FunctionalAnalysis/FourierFullL2Completeness.lean` -/
namespace Library
open MeasureTheory intervalIntegral Real Set Filter Topology FourierL2Ref
namespace FourierFullRef
variable {L : ℝ} {f : ℝ → ℝ}
end FourierFullRef
end Library

/-! ### From `PDE/Background/FunctionalAnalysis/FourierSineSeries.lean` -/
namespace Library
open Real Filter Topology Set
namespace FourierSineRef
/-- The `n`-th Fourier sine coefficient of `f` on `[0, l]`. -/
noncomputable def sineCoeff (l : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (2 / l) * ∫ x in (0:ℝ)..l, f x * Real.sin (n * π * x / l)
end FourierSineRef
end Library

/-! ### From `PDE/Background/FunctionalAnalysis/FourierSineL2Completeness.lean` -/
namespace Library
open MeasureTheory intervalIntegral Real Set Filter Topology FourierL2Ref
namespace FourierSineRef
variable {L : ℝ} {f : ℝ → ℝ}
end FourierSineRef
end Library

/-! ### From `PDE/Background/FunctionalAnalysis/FourierCoefficientDecay.lean` -/
namespace Library
open scoped Interval
open Real MeasureTheory Filter Topology Set Asymptotics intervalIntegral
namespace FourierDecayRef
/-- **Piecewise `C¹` function on `[a, b]`**: a strictly increasing partition
`a = x₀ < x₁ < ⋯ < x_{m+1} = b` and `C¹` functions `piece j` on `ℝ` with `f = piece j` on the open
piece `(x_j, x_{j+1})` (so `f` and `f'` have one-sided limits at every node). -/
structure PiecewiseC1 (f : ℝ → ℝ) (a b : ℝ) where
  /-- The number of interior breakpoints in the piecewise differentiable representation. -/
  m : ℕ
  /-- The ordered partition points, including the two endpoints. -/
  pts : Fin (m + 2) → ℝ
  /-- `pts` is strictly increasing. -/
  strictMono : StrictMono pts
  /-- `pts 0` equals `a`. -/
  first : pts 0 = a
  /-- `pts (Fin.last (m + 1))` equals `b`. -/
  last : pts (Fin.last (m + 1)) = b
  /-- The differentiable branch on each partition interval. -/
  piece : Fin (m + 1) → ℝ → ℝ
  /-- For every `j`, `piece j` is continuously differentiable. -/
  piece_contDiff : ∀ j, ContDiff ℝ 1 (piece j)
  /-- For every `j`, for every `t ∈ Ioo (pts j.castSucc) (pts j.succ)`, `f t` equals `piece j t`.
  -/
  eq_piece : ∀ j, ∀ t ∈ Ioo (pts j.castSucc) (pts j.succ), f t = piece j t
namespace PiecewiseC1
variable {f : ℝ → ℝ} {a b : ℝ} (P : PiecewiseC1 f a b)
end PiecewiseC1
end FourierDecayRef
end Library

/-! ### From `PDE/Background/FunctionalAnalysis/FourierCoefficientDerivativeIdentity.lean` -/
namespace Library
open scoped Interval
open Real MeasureTheory Filter Topology Set Asymptotics intervalIntegral
namespace FourierDecayRef
namespace PiecewiseC1
variable {f : ℝ → ℝ} {a b : ℝ} (P : PiecewiseC1 f a b)
end PiecewiseC1
end FourierDecayRef
end Library

/-! ### From `PDE/Background/FunctionalAnalysis/FourierSeriesUniform.lean` -/
namespace Library
open Real Filter Topology Set Metric MeasureTheory
open FourierSeriesRealRef
namespace FourierSeriesRef
section Coefficients
variable {f : ℝ → ℝ}
/-- `2 * π` is positive. -/
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
/-- If `f` has period `2 * π`, then `fun x => (f x : ℂ)` has period `2 * π`. -/
theorem periodic_ofReal (hper : Function.Periodic f (2 * π)) :
    Function.Periodic (fun x => (f x : ℂ)) (2 * π) := fun x => by simp [hper x]
/-- The complexification of a continuous `2π`-periodic function, as a continuous function on the
circle `AddCircle (2π)`. -/
def circleLift (hf : Continuous f) (hper : Function.Periodic f (2 * π)) :
    C(AddCircle (2 * π), ℂ) :=
  ⟨(periodic_ofReal hper).lift,
    continuous_periodic_lift (Complex.continuous_ofReal.comp hf) (periodic_ofReal hper)⟩
end Coefficients
section IBP
end IBP
end FourierSeriesRef
end Library

/-! ### From `PDE/Background/FunctionalAnalysis/FourierDirichletKernel.lean` -/
namespace Library
open Real Filter Topology Set MeasureTheory intervalIntegral
open FourierSeriesRealRef
namespace FourierSeriesRef
section Convolution
variable {f : ℝ → ℝ}
end Convolution
section Pointwise
variable {f : ℝ → ℝ}
end Pointwise
end FourierSeriesRef
end Library

/-! ### From `PDE/Background/FunctionalAnalysis/FourierSineCoefficientPiecewiseC1.lean` -/
namespace Library
open scoped Interval
open Real MeasureTheory Filter Topology Set intervalIntegral
namespace FourierDecayRef
namespace PiecewiseC1
variable {f : ℝ → ℝ} {a b : ℝ} (P : PiecewiseC1 f a b)
include P
end PiecewiseC1
end FourierDecayRef
end Library

/-! ### From `PDE/Background/FunctionalAnalysis/FourierSineOddExtension.lean` -/
namespace Library
open Real Filter Topology Set MeasureTheory intervalIntegral
open FourierSeriesRealRef
namespace FourierSineRef
variable {f : ℝ → ℝ}
end FourierSineRef
end Library

/-! ### From `PDE/Background/CalculusMeasureTheory/ContDiffTwoOfDeriv1D.lean` -/
namespace Library
namespace FourierSeriesRef
end FourierSeriesRef
end Library

/-! ### From `PDE/Background/FunctionalAnalysis/FourierSeriesODEResonance.lean` -/
namespace Library
open Real Filter Topology Set MeasureTheory
open FourierSeriesRealRef
namespace FourierSeriesRef
/-- `2 * π` is positive. -/
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
variable {f g : ℝ → ℝ}
section ODE
variable {Λ : ℝ} (hf : ContDiff ℝ 2 f) (hper : Function.Periodic f (2 * π))
  (hode : ∀ x, deriv (deriv f) x + Λ * f x = g x)
include hf hode
end ODE
end FourierSeriesRef
namespace FourierSeriesRef
variable {f g : ℝ → ℝ} {Λ : ℝ}
end FourierSeriesRef
end Library

/-! ### Bridge to Mathlib's `fourierCoeffOn` -/
namespace Library
namespace FourierSeriesRef
open Real
end FourierSeriesRef
end Library

end

/-! ### `L²` convergence of the partial sums of complete orthogonal expansions -/
namespace Library
open MeasureTheory intervalIntegral Real Set Filter Topology
namespace OrthogonalSystemRef

end OrthogonalSystemRef
namespace FourierSineRef

end FourierSineRef
end Library
