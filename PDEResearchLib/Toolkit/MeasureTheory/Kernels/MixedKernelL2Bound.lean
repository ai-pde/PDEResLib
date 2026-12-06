import PDEResearchLib.Toolkit.MeasureTheory.Kernels.VolterraKernelL2Bound

/-! # An L² bound for kernels with two separately translated weights -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PDEResLib

open VolterraKernel (rpow_half_pow_two)

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure E} [SFinite μ] [Measure.IsAddHaarMeasure μ]
  [Measure.IsNegInvariant μ]

end PDEResLib
