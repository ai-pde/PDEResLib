import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import PDEResLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatSolution
import PDEResLib.Toolkit.DeclarationCompatibility
import PDEResLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.Library.HeatKernelEstimatesND


namespace Heat

noncomputable section

open Real Set MeasureTheory Metric Filter Function Pointwise
open scoped BigOperators Topology Measure

/-- `heatKernelND α (-z) t` equals `heatKernelND α z t`. -/
lemma heatKernelND_even (z : E n) : heatKernelND α (-z) t = heatKernelND α z t :=
  _root_.Library.Heat.heatKernelND_even z

end
end Heat
