import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheoremApparatus
import PDEResearchLib.Toolkit.Calculus.GraphHausdorffMeasure.Library.HypersurfaceIntegration
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.MeanValueApparatus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatKernel.Library.HeatKernel

import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.Library.HeatKernelEstimatesND

namespace GraduateBatchB34
open _root_.Library

/-! Ported from `PDE/Basics/Heat/HeatSolutionND.lean` (reference snapshot,
`../archon_harness/reference_data/source/`), restricted to the declarations that batch B34 (Cauchy problems for the Laplace, heat and wave equations; `Contrib/B34/*.lean`)
needs; declarations of the reference module already present in `Library/` are imported, not
copied. Namespaces are the reference ones under `Library` (root-level reference declarations
live in `Library.RefRoot`).

Reuse rationale: necessary reference dependency of the batch-B34 Cauchy-problem results; it stays in
Contrib unless promotion review admits it. -/

namespace Library
open _root_.Library
open RefRoot

open MeasureTheory Filter InnerProductSpace Measure Set
open scoped Topology ENNReal Interval
namespace Heat
open _root_.Library.Heat


/-- The time-dependent uniform bound for the spatial gradient of the heat kernel. -/
noncomputable def KgradND (n : ℕ) (α t : ℝ) : ℝ :=
  1 / (Real.sqrt (α * t) * (Real.sqrt (4 * Real.pi * α * t))^n)

/-- The time-dependent uniform bound for the spatial Laplacian of the heat kernel. -/
noncomputable def KlaplacianND (n : ℕ) (α t : ℝ) : ℝ :=
  ((n : ℝ) + 2 * Real.exp (-1)) / (2 * α * t * (Real.sqrt (4 * Real.pi * α * t))^n)


variable {n : ℕ} {g : E n → ℝ} (hg_int : Integrable g volume)
end Heat

end Library

end GraduateBatchB34
