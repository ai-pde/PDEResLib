import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Real.Sign
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.OrderClosed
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

/-! Ported for batch B5 from reference `PDE/FunctionSpaces/SobolevSpace/ChartVolDiffeo.lean` (only the declarations
needed by the B5 contract; reference proofs, namespaces moved under `Library`). -/

namespace Library
open _root_.Library

/-!
# The two chart maps of the boundary-regularity argument as volume-preserving diffeomorphisms

In a cylinder chart `c` of a domain `Ω ⊆ ℝⁿ = EN m` (`GeneralizedDivergence`), the boundary is
straightened in two steps: the rigid motion `c.T` moves the chart to the standard position
(`Ω ∩ c.U = T(Σ_g ∩ cylinder)`, `Σ_g` the strict subgraph of `c.g`), and the shear
`Φ_γ (y', yₙ) = (y', yₙ − γ y')` flattens the graph of `γ = c.g` to `{zₙ = 0}`. This module
realises both maps, in the coordinates `toPi m : EN m ≃L (Fin (m+1) → ℝ)` of the Sobolev layer, as
`Sobolev.VolDiffeo (dN m)` structures (`DiffeoPullback`), so that the pullback theory applies:

* `rigidVolDiffeo T` — `y ↦ toPi (T (toPi⁻¹ y))` for a rigid motion `T : EN m ≃ᵃⁱ[ℝ] EN m`
  (constant Jacobian `rigidLin T`, Piola identity trivial);
* `shearVolDiffeo hγ` — `Φ_γ = Flattening.flatten 0 γ` with inverse `Φ_{−γ}`, for `γ ∈ C^∞`
  (Jacobian `shearCLM (Dγ)`, `|det| = 1`; the Piola identity holds because the only non-constant
  coefficients depend on `y'` alone); `shear_coef` computes the coefficients
  `Mᵢⱼ = ∂ᵢ(Φ_γ)ⱼ ∘ Φ_{−γ}`;
* `smoothRange`/`smoothBar` — the subspace of classes of globally `C¹` functions in `H¹(V)` and
  its closure, for an open bounded `V ⊆ ℝᵈ`; `C1Range_eq_smoothRange`, `H1Bar_eq_smoothBar`
  identify the divergence-theorem-side spaces of `H1DomainEN` with them, and
  `pullback_mem_smoothBar` shows that the pullback preserves these closures;
* chart geometry: for `γ_c = c.g` in coordinates, the flattened chart cylinder `flatCyl c` and the
  flattened domain `flatSet c`, with `flatSet_inter_flatCyl`:
  `flatSet c ∩ flatCyl c = {zₙ < 0} ∩ flatCyl c` — in the flattened chart the domain is the lower
  half-space.
-/



end Library

end GraduateBatchB5
