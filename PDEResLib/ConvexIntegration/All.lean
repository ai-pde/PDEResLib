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
import PDEResLib.ConvexIntegration.Analysis.ParametricIntegral
import PDEResLib.ConvexIntegration.BuildingBlocks.BumpDerivEstimates
import PDEResLib.ConvexIntegration.BuildingBlocks.BumpEstimates
import PDEResLib.ConvexIntegration.BuildingBlocks.Cutoffs
import PDEResLib.ConvexIntegration.BuildingBlocks.Mikado
import PDEResLib.ConvexIntegration.BuildingBlocks.MikadoBlocks
import PDEResLib.ConvexIntegration.BuildingBlocks.MikadoDerivatives
import PDEResLib.ConvexIntegration.BuildingBlocks.MikadoIntegrals
import PDEResLib.ConvexIntegration.BuildingBlocks.MovingBump
import PDEResLib.ConvexIntegration.BuildingBlocks.PeriodicBump
import PDEResLib.ConvexIntegration.Diffeo.Antidivergence
import PDEResLib.ConvexIntegration.Diffeo.Basic
import PDEResLib.ConvexIntegration.Diffeo.Integral
import PDEResLib.ConvexIntegration.Diffeo.Oscillation
import PDEResLib.ConvexIntegration.Diffeo.Pullback
import PDEResLib.ConvexIntegration.Diffeo.Sobolev
import PDEResLib.ConvexIntegration.Diffeo.TimeDependent
import PDEResLib.ConvexIntegration.Flow.Smooth
import PDEResLib.ConvexIntegration.Flow.TwoTime
import PDEResLib.ConvexIntegration.Operators.Antidivergence
import PDEResLib.ConvexIntegration.Operators.AntidivergenceParam
import PDEResLib.ConvexIntegration.Operators.BilinearAntidivergence
import PDEResLib.ConvexIntegration.Operators.BilinearAntidivergenceBounds
import PDEResLib.ConvexIntegration.Operators.DirectionalAntidiv
import PDEResLib.ConvexIntegration.Operators.DivergenceAlgebra
import PDEResLib.ConvexIntegration.Operators.FastOscillation
import PDEResLib.ConvexIntegration.Operators.ImprovedHolder
import PDEResLib.ConvexIntegration.Scheme.Convergence
import PDEResLib.ConvexIntegration.Scheme.ExactPreservation
import PDEResLib.ConvexIntegration.Scheme.Iteration
import PDEResLib.ConvexIntegration.Scheme.LimitContinuity
import PDEResLib.ConvexIntegration.Scheme.LimitFunctions
import PDEResLib.ConvexIntegration.Scheme.LimitSobolev
import PDEResLib.ConvexIntegration.Scheme.LimitWeak
import PDEResLib.ConvexIntegration.Scheme.LpScheme
import PDEResLib.ConvexIntegration.Scheme.LpSummable
import PDEResLib.ConvexIntegration.Scheme.ParameterLimits
import PDEResLib.ConvexIntegration.Scheme.StepEstimatesLp
import PDEResLib.ConvexIntegration.Torus.Basic
import PDEResLib.ConvexIntegration.Torus.Calculus
import PDEResLib.ConvexIntegration.Torus.EstimateTools
import PDEResLib.ConvexIntegration.Torus.Integration
import PDEResLib.ConvexIntegration.Torus.LpNorm
import PDEResLib.ConvexIntegration.Torus.LpReal
import PDEResLib.ConvexIntegration.Torus.LpTools
import PDEResLib.ConvexIntegration.Torus.Partition
import PDEResLib.ConvexIntegration.Torus.Primitive
import PDEResLib.ConvexIntegration.Torus.Slices
import PDEResLib.ConvexIntegration.Torus.SmoothNorms
import PDEResLib.ConvexIntegration.Torus.SmoothPowers
import PDEResLib.ConvexIntegration.Transport.CorollaryTools
import PDEResLib.ConvexIntegration.Transport.InitialData
import PDEResLib.ConvexIntegration.Transport.Limit
import PDEResLib.ConvexIntegration.Transport.LpContinuity
import PDEResLib.ConvexIntegration.Transport.SmoothFamilies
import PDEResLib.ConvexIntegration.Transport.SpaceTime
import PDEResLib.ConvexIntegration.Transport.W1p
import PDEResLib.ConvexIntegration.Transport.WeakSolution
import PDEResLib.ConvexIntegration.Transport.TimePartition
import PDEResLib.ConvexIntegration.Transport.DefectCutoff
import PDEResLib.ConvexIntegration.Flow.FlowFamilies
import PDEResLib.ConvexIntegration.Schauder.Basic
import PDEResLib.ConvexIntegration.Schauder.HolderBasic
import PDEResLib.ConvexIntegration.Schauder.Interpolation
import PDEResLib.ConvexIntegration.Schauder.InvLapAux1
import PDEResLib.ConvexIntegration.Schauder.InvLapAux2
import PDEResLib.ConvexIntegration.Schauder.InvLapAux3
import PDEResLib.ConvexIntegration.Schauder.InverseLaplacian
import PDEResLib.ConvexIntegration.Schauder.Operators
import PDEResLib.ConvexIntegration.Schauder.Periodic
import PDEResLib.ConvexIntegration.Schauder.PeriodicAux
import PDEResLib.ConvexIntegration.Schauder.PeriodicAuxLocal
import PDEResLib.ConvexIntegration.Schauder.WholeSpace
import PDEResLib.ConvexIntegration.Schauder.WholeSpaceAux
