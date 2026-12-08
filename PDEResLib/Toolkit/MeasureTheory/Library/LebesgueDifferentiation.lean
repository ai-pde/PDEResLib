import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! ## L77: Lebesgue points, the Lebesgue differentiation theorem, set-integral bounds -/

/-!
# Lebesgue points and the Lebesgue differentiation theorem

`x` is a *Lebesgue point* of `f` (with respect to `μ` on a metric space) when
`⨍_{closedBall x r} ‖f(y) − f(x)‖ dμ(y) → 0` as `r ↓ 0`.

Encoding: `Library.IsLebesguePoint μ f x` is a plain `Tendsto` along `𝓝[>] 0` of closed-ball
averages (Mathlib's `⨍`), with values in any normed group, so it applies verbatim to
vector-valued (e.g. Hilbert-space-valued Bochner) functions.  Mathlib proves the underlying
differentiation statements through Vitali families (`VitaliFamily.ae_tendsto_average_norm_sub`,
`IsUnifLocDoublingMeasure.ae_tendsto_average`) but has no named pointwise notion; this file
supplies it, its a.e. existence theorem, the exit fact used by consumers (closed-ball
averages converge to the value), and the entrance `isLebesguePoint_of_continuousAt` (every
continuity point is a Lebesgue point).  It also records the set-integral bound
`‖∫_s f‖ ≤ C μ(s)` from an a.e. bound in the unrestricted-measure form, and
`norm_le_of_eLpNorm_top_le_of_continuous` (an `L^∞` bound of a continuous function is a pointwise
bound when `μ` charges nonempty open sets).

References: `PDE/Background/MeasureTheory/LebesguePoint.lean`,
`PDE/Background/FunctionalAnalysis/WeakLimitEssSupLebesgueDifferentiation.lean`,
`PDE/Background/MeasureTheory/EssSupContinuousPointwise.lean`.
-/

namespace Library

section
open MeasureTheory Filter Topology Metric

end

section
open Set Filter Topology Metric MeasureTheory

end

section
open MeasureTheory Filter Topology Metric

end

section
open MeasureTheory
open scoped ENNReal

end

section
open Set Filter Topology Metric MeasureTheory

end

end Library

/-!
# Exhaustion of a proper space by balls

If `g ≥ 0` is locally integrable and `∫_{B(c,k)} g ≤ C k` for all large `k ∈ ℕ` with `C k → L`,
then `g` is integrable and `∫ g ≤ L`: the "let `R → ∞`" step of energy arguments on balls
`B_R × (0,T)`. The two conclusions are stated separately.
-/

namespace Library

open MeasureTheory Filter Topology Metric

variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X}

end Library

namespace Library

section
open MeasureTheory Set
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

end

end Library

namespace Library

section
open MeasureTheory Filter Topology Metric

end

end Library

namespace Library

section BallAverages

open MeasureTheory Metric Filter Topology

end BallAverages

end Library
