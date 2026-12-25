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
import PDEResLib.ConvexIntegration.Library.Analysis.ParametricIntegral
import PDEResLib.ConvexIntegration.Library.BuildingBlocks.BumpDerivEstimates
import PDEResLib.ConvexIntegration.Library.BuildingBlocks.BumpEstimates
import PDEResLib.ConvexIntegration.Library.BuildingBlocks.Cutoffs
import PDEResLib.ConvexIntegration.Library.BuildingBlocks.Mikado
import PDEResLib.ConvexIntegration.Library.BuildingBlocks.MikadoBlocks
import PDEResLib.ConvexIntegration.Library.BuildingBlocks.MikadoDerivatives
import PDEResLib.ConvexIntegration.Library.BuildingBlocks.MikadoIntegrals
import PDEResLib.ConvexIntegration.Library.BuildingBlocks.MovingBump
import PDEResLib.ConvexIntegration.Library.BuildingBlocks.PeriodicBump
import PDEResLib.ConvexIntegration.Library.Diffeo.Antidivergence
import PDEResLib.ConvexIntegration.Library.Diffeo.Basic
import PDEResLib.ConvexIntegration.Library.Diffeo.Integral
import PDEResLib.ConvexIntegration.Library.Diffeo.Oscillation
import PDEResLib.ConvexIntegration.Library.Diffeo.Pullback
import PDEResLib.ConvexIntegration.Library.Diffeo.Sobolev
import PDEResLib.ConvexIntegration.Library.Diffeo.TimeDependent
import PDEResLib.ConvexIntegration.Library.Flow.Smooth
import PDEResLib.ConvexIntegration.Library.Flow.TwoTime
import PDEResLib.ConvexIntegration.Library.Operators.Antidivergence
import PDEResLib.ConvexIntegration.Library.Operators.AntidivergenceParam
import PDEResLib.ConvexIntegration.Library.Operators.BilinearAntidivergence
import PDEResLib.ConvexIntegration.Library.Operators.BilinearAntidivergenceBounds
import PDEResLib.ConvexIntegration.Library.Operators.DirectionalAntidiv
import PDEResLib.ConvexIntegration.Library.Operators.DivergenceAlgebra
import PDEResLib.ConvexIntegration.Library.Operators.FastOscillation
import PDEResLib.ConvexIntegration.Library.Operators.ImprovedHolder
import PDEResLib.ConvexIntegration.Library.Scheme.Convergence
import PDEResLib.ConvexIntegration.Library.Scheme.ExactPreservation
import PDEResLib.ConvexIntegration.Library.Scheme.Iteration
import PDEResLib.ConvexIntegration.Library.Scheme.LimitContinuity
import PDEResLib.ConvexIntegration.Library.Scheme.LimitFunctions
import PDEResLib.ConvexIntegration.Library.Scheme.LimitSobolev
import PDEResLib.ConvexIntegration.Library.Scheme.LimitWeak
import PDEResLib.ConvexIntegration.Library.Scheme.LpScheme
import PDEResLib.ConvexIntegration.Library.Scheme.LpSummable
import PDEResLib.ConvexIntegration.Library.Scheme.ParameterLimits
import PDEResLib.ConvexIntegration.Library.Scheme.StepEstimatesLp
import PDEResLib.ConvexIntegration.Library.Torus.Basic
import PDEResLib.ConvexIntegration.Library.Torus.Calculus
import PDEResLib.ConvexIntegration.Library.Torus.EstimateTools
import PDEResLib.ConvexIntegration.Library.Torus.Integration
import PDEResLib.ConvexIntegration.Library.Torus.LpNorm
import PDEResLib.ConvexIntegration.Library.Torus.LpReal
import PDEResLib.ConvexIntegration.Library.Torus.LpTools
import PDEResLib.ConvexIntegration.Library.Torus.Partition
import PDEResLib.ConvexIntegration.Library.Torus.Primitive
import PDEResLib.ConvexIntegration.Library.Torus.Slices
import PDEResLib.ConvexIntegration.Library.Torus.SmoothNorms
import PDEResLib.ConvexIntegration.Library.Torus.SmoothPowers
import PDEResLib.ConvexIntegration.Library.Transport.CorollaryTools
import PDEResLib.ConvexIntegration.Library.Transport.InitialData
import PDEResLib.ConvexIntegration.Library.Transport.Limit
import PDEResLib.ConvexIntegration.Library.Transport.LpContinuity
import PDEResLib.ConvexIntegration.Library.Transport.SmoothFamilies
import PDEResLib.ConvexIntegration.Library.Transport.SpaceTime
import PDEResLib.ConvexIntegration.Library.Transport.W1p
import PDEResLib.ConvexIntegration.Library.Transport.WeakSolution
import PDEResLib.ConvexIntegration.Library.Transport.TimePartition
import PDEResLib.ConvexIntegration.Library.Transport.DefectCutoff
import PDEResLib.ConvexIntegration.Library.Flow.FlowFamilies
import PDEResLib.ConvexIntegration.Library.Schauder.Basic
import PDEResLib.ConvexIntegration.Library.Schauder.HolderBasic
import PDEResLib.ConvexIntegration.Library.Schauder.Interpolation
import PDEResLib.ConvexIntegration.Library.Schauder.InvLapAux1
import PDEResLib.ConvexIntegration.Library.Schauder.InvLapAux2
import PDEResLib.ConvexIntegration.Library.Schauder.InvLapAux3
import PDEResLib.ConvexIntegration.Library.Schauder.InverseLaplacian
import PDEResLib.ConvexIntegration.Library.Schauder.Operators
import PDEResLib.ConvexIntegration.Library.Schauder.Periodic
import PDEResLib.ConvexIntegration.Library.Schauder.PeriodicAux
import PDEResLib.ConvexIntegration.Library.Schauder.PeriodicAuxLocal
import PDEResLib.ConvexIntegration.Library.Schauder.WholeSpace
import PDEResLib.ConvexIntegration.Library.Schauder.WholeSpaceAux
