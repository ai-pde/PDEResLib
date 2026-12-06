import Mathlib
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.HilbertSpaces
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.TraceApparatus
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheorem
import PDEResearchLib.Toolkit.Calculus.Library.SmoothCutoff
import PDEResearchLib.Toolkit.MeasureTheory.Library.LocalConstancy
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevOneDim
import PDEResearchLib.Toolkit.Calculus.Library.BoundaryGeometry

/-! ## L103: The trace operator `H¹(Ω) → L²(∂Ω)` on bounded `C¹` domains: zero-trace subspaces, traces of constants, the boundary Poincaré inequality -/

/-!
# The trace operator `H¹(Ω) → L²(∂Ω)` on bounded `C¹` domains

For `Ω ⊆ EN m = ℝ^{m+1}` open (`H1 Ω hΩ`, the `H¹` space of `toPi m '' Ω`), surface measure
`μHE[m]` on `∂Ω = frontier Ω`:

* `L2Boundary m Ω = L²(∂Ω, μHE[m])`, the `C¹` classes `c1Classes hΩ hb`, and
  `dense_c1Classes_of_hasC1Boundary` (density of `C¹(Ω̄)` in `H¹(Ω)` on bounded `C¹` domains) and
  `dense_c1Classes_of_convex` (on bounded convex domains);
* the trace as a property of an operator: `IsTraceOperator hΩ hb Tr` for a bounded linear
  `Tr : H¹(Ω) →L L²(∂Ω)` restricting every globally `C¹` function to `∂Ω`; it exists
  (`exists_isTraceOperator`) and is unique when `C¹` classes are dense
  (`existsUnique_isTraceOperator_of_dense`), so statements quantified over every such `Tr` are
  statements about *the* trace; traces of constants (`IsTraceOperator.trace_constClassP`);
* zero-trace subspaces `traceZeroOn Tr Γ` (the space `V_Γ` of a mixed problem), their
  closedness (`isClosed_traceZeroOn`);
* the boundary (trace–)Poincaré inequality `‖v‖²_{H¹} ≤ C (∫_Ω |Dv|² + ‖Tr v‖²_{L²(∂Ω)})` on
  bounded connected `C¹` domains (`exists_boundaryPoincare`).
* exponent-general trace operators `IsTraceOperatorW1p hΩ p Tr` for
  `Tr : W^{1,p}(Ω) →L Lᵖ(∂Ω)` (`1 ≤ p ≤ ∞`), traces of constants
  (`IsTraceOperatorW1p.trace_constClassP`), the bridge `isTraceOperatorW1p_two_iff` to
  `IsTraceOperator`;
* the abstract trace-zero Poincaré inequality `‖u‖_{Lᵖ(U)} ≤ C ‖ |Du| ‖_{Lᵖ(U)}` for every
  `1 ≤ p ≤ ∞` (`Sobolev.exists_eLpNorm_le_gradNormW1_of_trace_zero`), with its inputs
  `Lp.isClosed_setOf_coeFn_ae_restrict_eq_zero` and
  `Sobolev.eq_zero_of_trace_ae_eq_zero_of_ae_eq_const`;
* compactness from a trace-type estimate `‖T u‖² ≤ C (‖u‖²_{L²} + ‖u‖_{L²} ‖∇u‖_{L²})` when
  `H¹(U) ⋐ L²(U)` (`Sobolev.isCompactOperator_of_trace_estimate`).

The construction (trace inequality, extension by continuity, density, Rellich–Kondrachov) is in
`Library/FunctionSpaces/TraceApparatus.lean` (L102) and the files it imports.
-/

namespace Library

open MeasureTheory Set Bornology Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Sobolev.DomainEN

open GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

/-- **`L²(∂Ω)` for surface measure**: `L²` of the normalized `m`-dimensional Euclidean Hausdorff
measure `μHE[m]` restricted to `∂Ω = frontier Ω ⊆ ℝ^{m+1}`.
Reference: `Sobolev.DomainEN.L2Boundary` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
abbrev L2Boundary (m : ℕ) (Ω : Set (EN m)) : Type :=
  Lp ℝ 2 (μHE[m].restrict (frontier Ω))

end Sobolev.DomainEN

end Library

/-! ### `Lᵖ` functions have no trace: boundary-layer cutoffs -/

namespace Library

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev.Trace

variable {X : Type*} [MetricSpace X]

variable [MeasurableSpace X] [BorelSpace X]

end Sobolev.Trace

namespace Sobolev.Trace

open GeneralizedDivergenceStandalone

variable {m : ℕ}

end Sobolev.Trace

end Library

namespace Library

open MeasureTheory Set Bornology Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Lp

variable {α E X : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)] [NormedAddCommGroup X] [NormedSpace ℝ X]

end Lp

namespace Sobolev.DomainEN

open GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

end Sobolev.DomainEN

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Lp

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

end Lp

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {X : Type*} [MeasurableSpace X] {ν : Measure X}

end Sobolev

namespace Sobolev.DomainEN

open Bornology GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

end Sobolev.DomainEN

end

end Library

namespace Library

open MeasureTheory Set Bornology Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Sobolev.DomainEN

open GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

end Sobolev.DomainEN

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end Library

namespace Library

/-! ### The boundary Poincaré inequality without connectedness -/

open MeasureTheory Set Bornology Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Sobolev.DomainEN

open GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

end Sobolev.DomainEN

end Library

namespace Library


section
open MeasureTheory Set Bornology Filter Topology
open scoped ENNReal RealInnerProductSpace InnerProductSpace

namespace Sobolev.DomainEN

open GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

end Sobolev.DomainEN

namespace TraceSpace

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

end TraceSpace

end

end Library

namespace Library

section
open MeasureTheory Set Bornology Filter Topology
open scoped ENNReal

namespace Sobolev.DomainEN

open GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

end Sobolev.DomainEN

end

end Library

namespace Library

open MeasureTheory Set Bornology

open GeneralizedDivergenceStandalone

namespace GeneralizedDivergenceStandalone

variable {m : ℕ}

end GeneralizedDivergenceStandalone

open Filter Topology

namespace Sobolev.DomainEN

variable {m : ℕ} {Ω : Set (EN m)}

end Sobolev.DomainEN

end Library
