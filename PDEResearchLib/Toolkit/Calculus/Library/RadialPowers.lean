import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.SubharmonicFunctions
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.RotationGroup
import PDEResearchLib.Toolkit.ODE.Library.ODEMethods
import PDEResearchLib.Toolkit.Calculus.Library.SteklovAverages

/-!
# Radial powers `|x|^α` and radial integrands

* polar coordinates for radial integrands on `EuclideanSpace ℝ (Fin d)`
  (`integral_fun_norm_eq_polar`, Mathlib's `integral_fun_norm_addHaar` with the sphere area
  written out);
* classical calculus of `|x|^α = (Σᵢ xᵢ²)^{α/2}` on `Fin d → ℝ` off the origin:
  `∂ᵢ|x|^α = α |x|^{α−2} xᵢ` (`RadialPower.fderiv_rpow_apply`) and
  `|∇|x|^α| = |α| |x|^{α−1}` (`RadialPower.sqrt_sum_sq_grad_rpow`);
* polar coordinates on (closed and open) balls of `ℝᵐ`
  (`RadialIntegralClosedBall.integral_closedBall_fun_norm`,
  `RadialDiskIntegral2D.integral_ball_fun_norm_euclidean`) and on disks of `ℝ²` with the constant
  `2π` written out (`integral_ball_fun_norm_eq_polar_two`), and the disk integral of the planar
  Poisson weight `1/√(t² − |y|²)` (`integral_ball_inv_sqrt_sub_sq`); the second moment
  `∫_{B̄(0,R)} |x|² = m |B(0,1)| R^{m+2}/(m+2)` (`integral_closedBall_norm_sq_euclidean`);
* the Laplacian of a radial function `Δ[V(|·|)] = V'' + ((d − 1)/r) V'` on any
  finite-dimensional real inner product space (`Library.laplacian_comp_norm`), with a profile
  `C²` only on `(0, ∞)` (`laplacian_comp_norm_of_contDiffOn_Ioi`), and the planar logarithm
  `Δ log ‖x − c‖ = 0` (`laplacian_log_norm_sub`);
* gradients of radial functions: `‖∇f(x)‖ = ‖Df(x)‖` on any real Hilbert space
  (`RadialStrauss.norm_gradient_eq_norm_fderiv`) and `|∇(U(|·|))(x)| = |U'(|x|)|` off the origin
  (`norm_gradient_comp_norm`), and the gradient itself `∇(h(|·|))(x) = (h'(|x|)/|x|) x`
  (`gradient_comp_norm`).

Adapted from `PDE/FunctionSpaces/SobolevSpace/RadialPowerSobolev.lean`,
`PDE/FunctionSpaces/SobolevSpace/RadialStraussSmooth.lean`,
`PDE/Background/CalculusMeasureTheory/RadialIntegralClosedBall.lean` and
`PDE/Background/CalculusMeasureTheory/RadialDiskIntegral2D.lean`.
-/

namespace Library

/-! ## L72: Radial powers `|x|^α`: derivatives in `ℝᵈ`, polar coordinates for radial integrands -/

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace RadialPower

end RadialPower

end


/-! ### Polar coordinates on balls of `ℝᵐ` and on disks of `ℝ²` -/

section

namespace RadialIntegralClosedBall
open MeasureTheory Set
variable {E : Type*} [NormedAddCommGroup E]

variable [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

end RadialIntegralClosedBall

end

section
open MeasureTheory Set

end

section

namespace RadialDiskIntegral2D
open MeasureTheory Set Real
/-- The plane `ℝ²`. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

end RadialDiskIntegral2D

end

section
open MeasureTheory Set Real

end


/-! ### The Laplacian of a radial function -/

section
open scoped Laplacian RealInnerProductSpace

end

/-! ### Gradients of radial functions -/

section
open MeasureTheory Set Filter Topology Metric

namespace RadialStrauss

end RadialStrauss

end

end Library

namespace Library

section

open MeasureTheory Set Metric

namespace PolarCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

end PolarCoordinates

end

/-! ### Radial profiles and the radial Laplace equation on shells -/

section
open Set Filter Topology
open scoped Laplacian

end

/-! ### Radial profiles and the radial Laplace equation on arbitrary intervals of radii -/

section
open Set Filter Topology

end

section
open Set Filter Topology Matrix HolderSpace
open scoped Laplacian

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology Metric
open scoped Laplacian ContDiff

end

end Library

namespace Library

section
open Set Filter Topology
open scoped Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end

end Library

namespace Library

section
open scoped ContDiff

end

end Library

namespace Library

section
open FormalMultilinearSeries

end

end Library

namespace Library

section
open scoped RealInnerProductSpace

end

end Library

namespace Library

open Set Filter Topology
open scoped Laplacian

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology

variable {d : ℕ+}

namespace RadialPower

end RadialPower

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped Laplacian

end

end Library

namespace Library

open Set Filter Topology Metric
open scoped Laplacian ContDiff RealInnerProductSpace

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Radial profiles of radially symmetric strictly superharmonic functions -/

end Laplace

/-! ### Local integrability of radial powers -/

section
open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

end

end Library

namespace Library

namespace RadialPower

end RadialPower

section
open MeasureTheory Set Metric Real

end

end Library

/-!
### The logarithmic singularity at a point
-/

namespace Library

section
open Set Filter Topology

end

end Library

namespace Library

section

open MeasureTheory Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

end

end Library

namespace Library

/-! ### Singular radial profiles: blow-up at the origin, sublinear growth, a boundary pole -/

section
open Set Filter Topology Metric

end

end Library

namespace Library

/-! ### The coordinate spelling `(x₁² + ⋯ + xₙ²)^α` of the radial power `|x|^{2α}` on `ℝⁿ` -/

section
open scoped Laplacian

namespace RadialPower

variable {n : ℕ}

end RadialPower

end

end Library

namespace Library

open Set Filter Topology MeasureTheory Metric
open scoped Laplacian

namespace SmoothStep

section CutoffDerivatives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end CutoffDerivatives

end SmoothStep

end Library
