import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.MetricSpace.Sequences
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevCalculus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevEmbeddingApparatus
import PDEResearchLib.Toolkit.FunctionalInequalities.Library.SobolevEmbeddings
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.HilbertSpaces
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.IntegralOperatorsL2
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.CompactOperators
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.EllipticForms
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.EllipticRegularity
import PDEResearchLib.Toolkit.Calculus.Library.SmoothCutoff
import PDEResearchLib.Toolkit.Calculus.Library.UniformLimits
import PDEResearchLib.Toolkit.FunctionSpaces.Holder.Library.HolderSpaces

namespace GraduateBatchB5
open _root_.Library


/-! Ported for batch B5 from reference `PDE/Equations/Elliptic/DirichletPrinciple.lean` (only the declarations
needed by the B5 contract; reference proofs, namespaces moved under `Library`). -/

namespace Library
open _root_.Library

/-!
# Dirichlet's Principle in `H¹(Ω)`

For `u ∈ H¹(Ω) = W^{1,2}(Ω)` on an open set `Ω ⊆ ℝᵈ`, the following are equivalent:

* **weak harmonicity**: `∫_Ω Du · Dφ = 0` for every `φ ∈ C_c^∞(Ω)` (`IsWeaklyHarmonic`);
* **Dirichlet's principle**: `∫_Ω |Du|² ≤ ∫_Ω |Dv|²` for every `v ∈ H¹(Ω)` with `u − v ∈ H¹₀(Ω)`
  (`IsDirichletMinimizer`).

The Dirichlet form `a(u,w) = Σᵢ ⟪∂ᵢu, ∂ᵢw⟫_{L²}` (`dirichletForm`) is continuous in `w` for the
`H¹` norm, so weak harmonicity (vanishing on test functions) extends to `H¹₀(Ω) = closure C_c^∞(Ω)`;
the expansion `E(u + w) = E(u) + 2a(u,w) + E(w)` gives the minimising property. Conversely, testing
the minimising property with `v = u + s φ` and letting `s → 0` recovers `a(u, φ) = 0`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace



end Library

end GraduateBatchB5
