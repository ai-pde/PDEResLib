/-
Root import file for the reusable convex-integration library (`ConvexIntegration/Library/`).

* `Torus/`          — analysis on the flat torus `𝕋ᵈ` (periodic functions on `ι → ℝ`), `L^p` tools,
                       smooth signed powers, estimate toolkit
* `Operators/`      — antidivergences: `antidiv`, bilinear `R₁`, directional `R_N`; improved Hölder;
                       fast oscillations; divergence algebra
* `BuildingBlocks/` — periodized profiles, Mikado tubes, full-dimensional moving bumps, cutoffs
* `Diffeo/`, `Flow/` — volume-preserving diffeomorphisms and smooth flows (Lagrangian layer)
* `Transport/`      — smooth space-time families, weak solutions, limits, initial data
* `Scheme/`         — the abstract iteration, `L^p` schemes, limit passages, exact preservation
* `Schauder/`       — generic Schauder theory on the torus (Hölder estimates for the Laplacian,
                       inverse Laplacian, Leray projector, symmetric inverse divergence);
                       independent of convex integration

The three test papers in `ConvexIntegration/Test-Papers/` are built on this library only.
-/
import PDEResearchLib.ConvexIntegration.Library.Analysis.ParametricIntegral
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.BumpDerivEstimates
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.BumpEstimates
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.Cutoffs
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.Mikado
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.MikadoBlocks
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.MikadoDerivatives
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.MikadoIntegrals
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.MovingBump
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.PeriodicBump
import PDEResearchLib.ConvexIntegration.Library.Diffeo.Antidivergence
import PDEResearchLib.ConvexIntegration.Library.Diffeo.Basic
import PDEResearchLib.ConvexIntegration.Library.Diffeo.Integral
import PDEResearchLib.ConvexIntegration.Library.Diffeo.Oscillation
import PDEResearchLib.ConvexIntegration.Library.Diffeo.Pullback
import PDEResearchLib.ConvexIntegration.Library.Diffeo.Sobolev
import PDEResearchLib.ConvexIntegration.Library.Diffeo.TimeDependent
import PDEResearchLib.ConvexIntegration.Library.Flow.Smooth
import PDEResearchLib.ConvexIntegration.Library.Flow.TwoTime
import PDEResearchLib.ConvexIntegration.Library.Operators.Antidivergence
import PDEResearchLib.ConvexIntegration.Library.Operators.AntidivergenceParam
import PDEResearchLib.ConvexIntegration.Library.Operators.BilinearAntidivergence
import PDEResearchLib.ConvexIntegration.Library.Operators.BilinearAntidivergenceBounds
import PDEResearchLib.ConvexIntegration.Library.Operators.DirectionalAntidiv
import PDEResearchLib.ConvexIntegration.Library.Operators.DivergenceAlgebra
import PDEResearchLib.ConvexIntegration.Library.Operators.FastOscillation
import PDEResearchLib.ConvexIntegration.Library.Operators.ImprovedHolder
import PDEResearchLib.ConvexIntegration.Library.Scheme.Convergence
import PDEResearchLib.ConvexIntegration.Library.Scheme.ExactPreservation
import PDEResearchLib.ConvexIntegration.Library.Scheme.Iteration
import PDEResearchLib.ConvexIntegration.Library.Scheme.LimitContinuity
import PDEResearchLib.ConvexIntegration.Library.Scheme.LimitFunctions
import PDEResearchLib.ConvexIntegration.Library.Scheme.LimitSobolev
import PDEResearchLib.ConvexIntegration.Library.Scheme.LimitWeak
import PDEResearchLib.ConvexIntegration.Library.Scheme.LpScheme
import PDEResearchLib.ConvexIntegration.Library.Scheme.LpSummable
import PDEResearchLib.ConvexIntegration.Library.Scheme.ParameterLimits
import PDEResearchLib.ConvexIntegration.Library.Scheme.StepEstimatesLp
import PDEResearchLib.ConvexIntegration.Library.Torus.Basic
import PDEResearchLib.ConvexIntegration.Library.Torus.Calculus
import PDEResearchLib.ConvexIntegration.Library.Torus.EstimateTools
import PDEResearchLib.ConvexIntegration.Library.Torus.Integration
import PDEResearchLib.ConvexIntegration.Library.Torus.LpNorm
import PDEResearchLib.ConvexIntegration.Library.Torus.LpReal
import PDEResearchLib.ConvexIntegration.Library.Torus.LpTools
import PDEResearchLib.ConvexIntegration.Library.Torus.Partition
import PDEResearchLib.ConvexIntegration.Library.Torus.Primitive
import PDEResearchLib.ConvexIntegration.Library.Torus.Slices
import PDEResearchLib.ConvexIntegration.Library.Torus.SmoothNorms
import PDEResearchLib.ConvexIntegration.Library.Torus.SmoothPowers
import PDEResearchLib.ConvexIntegration.Library.Transport.CorollaryTools
import PDEResearchLib.ConvexIntegration.Library.Transport.InitialData
import PDEResearchLib.ConvexIntegration.Library.Transport.Limit
import PDEResearchLib.ConvexIntegration.Library.Transport.LpContinuity
import PDEResearchLib.ConvexIntegration.Library.Transport.SmoothFamilies
import PDEResearchLib.ConvexIntegration.Library.Transport.SpaceTime
import PDEResearchLib.ConvexIntegration.Library.Transport.W1p
import PDEResearchLib.ConvexIntegration.Library.Transport.WeakSolution
import PDEResearchLib.ConvexIntegration.Library.Transport.TimePartition
import PDEResearchLib.ConvexIntegration.Library.Transport.DefectCutoff
import PDEResearchLib.ConvexIntegration.Library.Flow.FlowFamilies
import PDEResearchLib.ConvexIntegration.Library.Schauder.Basic
import PDEResearchLib.ConvexIntegration.Library.Schauder.HolderBasic
import PDEResearchLib.ConvexIntegration.Library.Schauder.Interpolation
import PDEResearchLib.ConvexIntegration.Library.Schauder.InvLapAux1
import PDEResearchLib.ConvexIntegration.Library.Schauder.InvLapAux2
import PDEResearchLib.ConvexIntegration.Library.Schauder.InvLapAux3
import PDEResearchLib.ConvexIntegration.Library.Schauder.InverseLaplacian
import PDEResearchLib.ConvexIntegration.Library.Schauder.Operators
import PDEResearchLib.ConvexIntegration.Library.Schauder.Periodic
import PDEResearchLib.ConvexIntegration.Library.Schauder.PeriodicAux
import PDEResearchLib.ConvexIntegration.Library.Schauder.PeriodicAuxLocal
import PDEResearchLib.ConvexIntegration.Library.Schauder.WholeSpace
import PDEResearchLib.ConvexIntegration.Library.Schauder.WholeSpaceAux
