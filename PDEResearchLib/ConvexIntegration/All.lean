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
import PDEResearchLib.ConvexIntegration.Analysis.ParametricIntegral
import PDEResearchLib.ConvexIntegration.BuildingBlocks.BumpDerivEstimates
import PDEResearchLib.ConvexIntegration.BuildingBlocks.BumpEstimates
import PDEResearchLib.ConvexIntegration.BuildingBlocks.Cutoffs
import PDEResearchLib.ConvexIntegration.BuildingBlocks.Mikado
import PDEResearchLib.ConvexIntegration.BuildingBlocks.MikadoBlocks
import PDEResearchLib.ConvexIntegration.BuildingBlocks.MikadoDerivatives
import PDEResearchLib.ConvexIntegration.BuildingBlocks.MikadoIntegrals
import PDEResearchLib.ConvexIntegration.BuildingBlocks.MovingBump
import PDEResearchLib.ConvexIntegration.BuildingBlocks.PeriodicBump
import PDEResearchLib.ConvexIntegration.Diffeo.Antidivergence
import PDEResearchLib.ConvexIntegration.Diffeo.Basic
import PDEResearchLib.ConvexIntegration.Diffeo.Integral
import PDEResearchLib.ConvexIntegration.Diffeo.Oscillation
import PDEResearchLib.ConvexIntegration.Diffeo.Pullback
import PDEResearchLib.ConvexIntegration.Diffeo.Sobolev
import PDEResearchLib.ConvexIntegration.Diffeo.TimeDependent
import PDEResearchLib.ConvexIntegration.Flow.Smooth
import PDEResearchLib.ConvexIntegration.Flow.TwoTime
import PDEResearchLib.ConvexIntegration.Operators.Antidivergence
import PDEResearchLib.ConvexIntegration.Operators.AntidivergenceParam
import PDEResearchLib.ConvexIntegration.Operators.BilinearAntidivergence
import PDEResearchLib.ConvexIntegration.Operators.BilinearAntidivergenceBounds
import PDEResearchLib.ConvexIntegration.Operators.DirectionalAntidiv
import PDEResearchLib.ConvexIntegration.Operators.DivergenceAlgebra
import PDEResearchLib.ConvexIntegration.Operators.FastOscillation
import PDEResearchLib.ConvexIntegration.Operators.ImprovedHolder
import PDEResearchLib.ConvexIntegration.Scheme.Convergence
import PDEResearchLib.ConvexIntegration.Scheme.ExactPreservation
import PDEResearchLib.ConvexIntegration.Scheme.Iteration
import PDEResearchLib.ConvexIntegration.Scheme.LimitContinuity
import PDEResearchLib.ConvexIntegration.Scheme.LimitFunctions
import PDEResearchLib.ConvexIntegration.Scheme.LimitSobolev
import PDEResearchLib.ConvexIntegration.Scheme.LimitWeak
import PDEResearchLib.ConvexIntegration.Scheme.LpScheme
import PDEResearchLib.ConvexIntegration.Scheme.LpSummable
import PDEResearchLib.ConvexIntegration.Scheme.ParameterLimits
import PDEResearchLib.ConvexIntegration.Scheme.StepEstimatesLp
import PDEResearchLib.ConvexIntegration.Torus.Basic
import PDEResearchLib.ConvexIntegration.Torus.Calculus
import PDEResearchLib.ConvexIntegration.Torus.EstimateTools
import PDEResearchLib.ConvexIntegration.Torus.Integration
import PDEResearchLib.ConvexIntegration.Torus.LpNorm
import PDEResearchLib.ConvexIntegration.Torus.LpReal
import PDEResearchLib.ConvexIntegration.Torus.LpTools
import PDEResearchLib.ConvexIntegration.Torus.Partition
import PDEResearchLib.ConvexIntegration.Torus.Primitive
import PDEResearchLib.ConvexIntegration.Torus.Slices
import PDEResearchLib.ConvexIntegration.Torus.SmoothNorms
import PDEResearchLib.ConvexIntegration.Torus.SmoothPowers
import PDEResearchLib.ConvexIntegration.Transport.CorollaryTools
import PDEResearchLib.ConvexIntegration.Transport.InitialData
import PDEResearchLib.ConvexIntegration.Transport.Limit
import PDEResearchLib.ConvexIntegration.Transport.LpContinuity
import PDEResearchLib.ConvexIntegration.Transport.SmoothFamilies
import PDEResearchLib.ConvexIntegration.Transport.SpaceTime
import PDEResearchLib.ConvexIntegration.Transport.W1p
import PDEResearchLib.ConvexIntegration.Transport.WeakSolution
import PDEResearchLib.ConvexIntegration.Transport.TimePartition
import PDEResearchLib.ConvexIntegration.Transport.DefectCutoff
import PDEResearchLib.ConvexIntegration.Flow.FlowFamilies
import PDEResearchLib.ConvexIntegration.Schauder.Basic
import PDEResearchLib.ConvexIntegration.Schauder.HolderBasic
import PDEResearchLib.ConvexIntegration.Schauder.Interpolation
import PDEResearchLib.ConvexIntegration.Schauder.InvLapAux1
import PDEResearchLib.ConvexIntegration.Schauder.InvLapAux2
import PDEResearchLib.ConvexIntegration.Schauder.InvLapAux3
import PDEResearchLib.ConvexIntegration.Schauder.InverseLaplacian
import PDEResearchLib.ConvexIntegration.Schauder.Operators
import PDEResearchLib.ConvexIntegration.Schauder.Periodic
import PDEResearchLib.ConvexIntegration.Schauder.PeriodicAux
import PDEResearchLib.ConvexIntegration.Schauder.PeriodicAuxLocal
import PDEResearchLib.ConvexIntegration.Schauder.WholeSpace
import PDEResearchLib.ConvexIntegration.Schauder.WholeSpaceAux
