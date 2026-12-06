import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic
import Mathlib.Topology.Basic
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus

namespace GraduateBatchB12
open _root_.Library


/-! Ported for batch B12 from reference `PDE/Basics/Heat/HeatKernelND.lean` (only the declarations
needed by the B12 contract; reference proofs, namespaces moved under `Library`). -/

namespace Library
open _root_.Library

open MeasureTheory Filter InnerProductSpace Measure Set
open scoped Topology ENNReal Interval

namespace Heat
open _root_.Library.Heat

variable (α t : ℝ)

/-- Reference: `Heat.heatKernelND` (`PDE/Basics/Heat/HeatKernelND.lean`), ported for batch B12.
Reuse rationale: reference infrastructure behind the B12 heat-kernel results (1D and ℝⁿ heat kernels, bounded/Hölder data, reflections, Duhamel principle); it stays in Contrib unless promotion review finds independent use. -/
noncomputable def heatKernelND_ref {n : ℕ} (α : ℝ) (x : E n) (t : ℝ) : ℝ :=
  (1 / (Real.sqrt (4 * Real.pi * α * t))^n) * Real.exp (-‖x‖^2 / (4 * α * t))

/-- Reference: `Heat.heatKND` (`PDE/Basics/Heat/HeatKernelND.lean`), ported for batch B12.
Reuse rationale: reference infrastructure behind the B12 heat-kernel results (1D and ℝⁿ heat kernels, bounded/Hölder data, reflections, Duhamel principle); it stays in Contrib unless promotion review finds independent use. -/
noncomputable def heatKND (α : ℝ) : ℝ := 4 * Real.pi * α

/-- Reference: `Heat.cND` (`PDE/Basics/Heat/HeatKernelND.lean`), ported for batch B12.
Reuse rationale: reference infrastructure behind the B12 heat-kernel results (1D and ℝⁿ heat kernels, bounded/Hölder data, reflections, Duhamel principle); it stays in Contrib unless promotion review finds independent use. -/
@[simp]
noncomputable def cND (n : ℕ) (α : ℝ) (t : ℝ) : ℝ := 1 / (Real.sqrt ((heatKND α) * t))^n

section Derivatives

end Derivatives

end Heat


end Library

end GraduateBatchB12
