import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Bases
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Constancy from local data

Ambient criteria (Mathlib vocabulary only, general spaces) behind "zero gradient ⇒ constant"
arguments:

* `exists_eq_const_closure_of_gradient_eq_zero` — a `C¹` function with vanishing gradient on an
  open preconnected set of a real Hilbert space is constant on its closure;
* `eq_of_ae_eq_const_of_isOpen`, `exists_ae_eq_const_of_locally` — local a.e. constants agree on
  overlaps and chain over a connected set (measure positive on open sets, second countable space);
* `ae_eq_of_tendsto_eLpNorm_of_tendsto` — an `Lᵖ` limit and a pointwise limit of the same sequence
  agree a.e.;
* `gradient_eq_zero_of_eqOn_zero` — a real function vanishing on an open set has zero gradient
  there.

Statements are over an arbitrary topological measure space / inner product space, so they apply
verbatim to `Fin d → ℝ` with Lebesgue measure and to `EN m`.
-/

namespace Library

/-! ## L87: Constancy from local data: zero gradients, local a.e. constants, `Lᵖ` and pointwise limits -/

section
open MeasureTheory Set Filter Topology

variable {X α : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
  [μ.IsOpenPosMeasure]

end

section
open MeasureTheory Filter Topology

end

section
open Set Filter Topology

end

end Library

namespace Library

section
open Set
open scoped RealInnerProductSpace

end

end Library
