import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevCalculus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.HigherOrderSobolev
import PDEResearchLib.Toolkit.FunctionalInequalities.Library.SobolevEmbeddings

/-!
# Sobolev spaces on an interval `(a, b) ⊆ ℝ`; functions with zero weak gradient

L71 (any dimension, apparatus for L67): differentiation of the mollification `u^φ` of
`u ∈ L¹_loc(U)` (`Mollifier.hasFDerivAt_mollify`, `Mollifier.fderiv_mollify_apply`), and
**a locally integrable function with zero weak gradient on a connected open set is a.e.
constant** (`Mollifier.ae_eq_const_of_weakDeriv_zero`).

L67:

**Encoding.** The Library's Sobolev layer (L2/L3) lives on the coordinate model `Fin d → ℝ`,
`d : ℕ+`.  An interval is the subset `Ioo1 a b = {x | a < x 0 < b}` of `R1 = Fin ((1 : ℕ+) : ℕ) → ℝ`
(written with `(1 : ℕ+)` so that it unifies with `WkpU 1`, `H1U0 1`, `μU 1`, `partialU` without
casts); a real number `t` is the point `emb t = fun _ => t`.  So `W^{1,p}(a,b)` is
`WkpU 1 1 p (Ioo1 a b) (isOpen_Ioo1 a b)` and `H¹₀(a,b)` is `H1U0 1 (Ioo1 a b) (isOpen_Ioo1 a b)`,
and every Library fact about `WkpU`/`H1U0` applies verbatim.

Contents: the interval and its transport to `(a, b) ⊆ ℝ`, the absolutely continuous
representative of `W^{1,p}(a,b)` (and of any `L¹_loc` function with integrable weak derivative),
the quantitative embedding `H¹(a,b) ↪ C⁰`, the vanishing of the representative of `H¹₀(a,b)` at
the endpoints, and Poincaré's inequality on `H¹₀(a,b)` with the explicit constant `(b − a)²`;
point values via `Library.contRep`: the trace at `0` on `H¹(0,1)` (`SobolevOneDim.traceZeroₗ`,
`continuous_rep_emb_zero_eq`, `continuous_rep_apply_emb_eq`, `abs_traceZeroₗ_le`) and the
continuous representative of `W^{1,p}(ℝ)` (`exists_continuous_rep_line`,
`continuous_rep_line_unique`).
Completeness of `W^{k,p}(U)`, `Hᵏ₀(U)` and uniqueness of weak derivatives are
`Library.instCompleteSpace`, `Library.instCompleteHKU0`, `Library.WeakDerivUniqU` (L2).
-/

namespace Library

/-! ## L71: Mollification of `L¹_loc` functions and the zero-weak-gradient constancy theorem -/

section
open MeasureTheory Metric Filter Topology Set
open scoped Convolution

namespace Mollifier

variable {d : ℕ+}

/-- Local notation for `(Fin d → ℝ)`. -/
local notation "X" => (Fin d → ℝ)

end Mollifier

end

section
open MeasureTheory Metric Filter Topology Set
open scoped Convolution ENNReal ContDiff

variable {d : ℕ+}

namespace Sobolev

end Sobolev

end

/-! ## L67: Sobolev spaces on an interval -/

section
open MeasureTheory Set Filter Topology ENNReal

namespace SobolevOneDim

/-- The ambient space `ℝ¹` of the Sobolev layer, `Fin ((1 : ℕ+) : ℕ) → ℝ`.
Reference: `SobolevOneDim.R1` (`PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean`). -/
abbrev R1 : Type := Fin ((1 : ℕ+) : ℕ) → ℝ

/-- The open interval `(a, b)` as a subset of `ℝ¹ = R1`.
Reference: `SobolevOneDim.Ioo1` (`PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean`). -/
def Ioo1 (a b : ℝ) : Set R1 := {x | a < x 0 ∧ x 0 < b}

/-- `Ioo1 a b` has finite measure, so `μU 1 (Ioo1 a b)` is a finite measure.
Reference: `SobolevOneDim.isFiniteMeasure_μU_Ioo1` (`PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean`). -/
instance isFiniteMeasure_μU_Ioo1 (a b : ℝ) : IsFiniteMeasure (μU 1 (Ioo1 a b)) := by
  refine ⟨Sobolev.measure_lt_top_of_isBounded ?_⟩
  refine (isCompact_univ_pi fun _ : Fin ((1 : ℕ+) : ℕ) => isCompact_Icc (a := a) (b := b)
    ).isBounded.subset ?_
  intro x hx i _
  rw [Fin.fin_one_eq_zero i]
  exact ⟨hx.1.le, hx.2.le⟩

end SobolevOneDim

end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace SobolevOneDim

end SobolevOneDim

end

end Library

namespace Library

section
open MeasureTheory Set

end

end Library

namespace Library

section
open MeasureTheory Set

namespace SobolevOneDim

end SobolevOneDim

end

end Library

namespace Library

section

open MeasureTheory Set Filter Topology
open scoped ENNReal Interval

namespace SobolevOneDim

end SobolevOneDim

end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace SobolevOneDim

end SobolevOneDim

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace SobolevOneDim

variable {a b : ℝ} {p : ℝ≥0∞}

end SobolevOneDim

end

end Library
