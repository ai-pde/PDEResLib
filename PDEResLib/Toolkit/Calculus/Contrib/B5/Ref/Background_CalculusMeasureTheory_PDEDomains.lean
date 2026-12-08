import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.OrderClosed
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevCalculus
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevEmbeddingApparatus
import PDEResLib.Toolkit.FunctionalInequalities.Library.SobolevEmbeddings
import PDEResLib.Toolkit.FunctionalAnalysis.Library.HilbertSpaces
import PDEResLib.Toolkit.FunctionalAnalysis.Library.IntegralOperatorsL2
import PDEResLib.Toolkit.FunctionalAnalysis.Library.CompactOperators
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.EllipticForms
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.EllipticRegularity
import PDEResLib.Toolkit.Calculus.Library.SmoothCutoff
import PDEResLib.Toolkit.Calculus.Library.UniformLimits
import PDEResLib.Toolkit.FunctionSpaces.Holder.Library.HolderSpaces

namespace GraduateBatchB5
open _root_.Library

/-! Ported for batch B5 from reference `PDE/Background/CalculusMeasureTheory/PDEDomains.lean` (only the declarations
needed by the B5 contract; reference proofs, namespaces moved under `Library`). -/

namespace Library
open _root_.Library

open Real Set Metric Filter Function Pointwise InnerProductSpace
open scoped BigOperators Topology Classical
open GeneralizedDivergenceStandalone



end Library

end GraduateBatchB5
