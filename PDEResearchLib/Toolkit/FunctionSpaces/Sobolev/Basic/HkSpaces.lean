import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.MetricSpace.Sequences

import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.HilbertWeakCompactness

import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.LpFunctionSpaces

open MeasureTheory
open ENNReal
open Filter Topology

-- Cache typeclass instances to avoid repeated deep Submodule propagation when
-- elaborating Bochner spaces below.
/-- `(1 : ℝ≥0∞)` is bounded above by `2`. -/
instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- `(2 : ℝ≥0∞)` is finite. -/
instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

/-- Second countability of the L two space over an open subset of euclidean space with the
restricted Lebesgue measure. Follows from mathlib's general lemma once we supply the chain
of instances that the underlying measurable space is countably generated and the measure
is sigma finite. -/
noncomputable instance instSecondCountableTopologyLp_ℝ_2_μU
    {d : ℕ+} (U : Set (Fin d → ℝ)) :
    SecondCountableTopology (Lp ℝ 2 (μU d U)) := by
  unfold μU
  haveI : SecondCountableTopology (Fin d → ℝ) := inferInstance
  haveI : BorelSpace (Fin d → ℝ) := Pi.borelSpace
  haveI : MeasurableSpace.CountablyGenerated (Fin d → ℝ) :=
    BorelSpace.countablyGenerated
  haveI : SFinite ((volume : Measure (Fin d → ℝ)).restrict U) := inferInstance
  exact inferInstance

/-- `Lp ℝ 2 (μU d U)` is separable. -/
noncomputable instance instSeparableSpaceLp_ℝ_2_μU
    {d : ℕ+} (U : Set (Fin d → ℝ)) :
    TopologicalSpace.SeparableSpace (Lp ℝ 2 (μU d U)) :=
  inferInstance
