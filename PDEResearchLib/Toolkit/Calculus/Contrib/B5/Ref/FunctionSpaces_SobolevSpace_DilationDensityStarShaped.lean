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
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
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

import PDEResearchLib.Toolkit.Calculus.Contrib.B5.Ref.FunctionSpaces_SobolevSpace_ChartVolDiffeo

namespace GraduateBatchB5
open _root_.Library

/-! Ported for batch B5 from reference `PDE/FunctionSpaces/SobolevSpace/DilationDensityStarShaped.lean` (only the declarations
needed by the B5 contract; reference proofs, namespaces moved under `Library`). -/

namespace Library
open _root_.Library

/-!
# Density of `C¹(Ω̄)` in `H¹(Ω)` for star-shaped domains, by dilation

For a bounded open set `V ⊆ ℝᵈ` which is **strictly star-shaped with respect to `0`**
(`λ • closure V ⊆ V` for every `0 < λ < 1`; e.g. a Euclidean ball centred at `0`), the classes of
globally `C¹` functions are dense in `H¹(V) = W^{1,2}(V)`. The classical argument is:

1. **Dilation.** For `0 < λ < 1` the dilated function `u_λ(x) = u(λx)` lies in `H¹(λ⁻¹ V)`, and
   `λ⁻¹ V ⊇ closure V` (`Sobolev.Affine.pullback`); its restriction to `V` converges to `u` in
   `H¹(V)` as `λ → 1⁻`, because dilation is continuous in `L²`
   (`Sobolev.Dilation.tendsto_eLpNorm_comp_smul_sub`: for `F ∈ L²(ℝᵈ)`,
   `‖F(λ·) − F‖_{L²} → 0` as `λ → 1`, by approximating `F` with a continuous compactly supported
   function, for which the convergence is uniform) and `∂ᵢu_λ = λ (∂ᵢu)(λ·)`.
2. **Cutoff, zero extension, mollification.** A cutoff `ζ ∈ C_c^∞(λ⁻¹V)` with `ζ = 1` on `V`
   gives `ζ u_λ ∈ H¹(λ⁻¹V)` with compact support, whose zero extension lies in `H¹(ℝᵈ)`
   (`Sobolev.exists_zeroExt`); its mollifications are `C^∞` and converge in `H¹(ℝᵈ)`
   (`Sobolev.tendsto_mollifyElem`), hence their restrictions converge to `u_λ|_V` in `H¹(V)`. So
   `u_λ|_V` lies in the closure `smoothBar` of the smooth classes
   (`Sobolev.Dilation.exists_dilated_approx`).

Main results:

* `Sobolev.Dilation.smoothBar_eq_top_of_star` — `smoothBar hV hVb = ⊤` for a bounded open
  strictly star-shaped `V ⊆ ℝᵈ`;
* `Sobolev.DomainEN.H1Bar_eq_top_of_star` — the same for a domain `Ω ⊆ ℝⁿ = EN m` of the
  divergence-theorem framework: `C¹(Ω̄)` is dense in `H¹(Ω)` (`H1Bar hΩ hb = ⊤`);
* `Sobolev.DomainEN.H1Bar_eq_top_unitBall` — **`C¹(B̄₁)` is dense in `H¹(B₁)`** for the Euclidean
  unit ball `B₁ ⊆ ℝⁿ`.
-/



end Library

end GraduateBatchB5
