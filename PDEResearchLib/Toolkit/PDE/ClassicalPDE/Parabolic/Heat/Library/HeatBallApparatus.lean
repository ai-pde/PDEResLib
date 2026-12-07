import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.OrderClosed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic.FinCases
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheorem
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheoremApparatus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatKernel.Library.HeatKernel
import PDEResearchLib.Toolkit.Calculus.Library.RadialPowers
import PDEResearchLib.Toolkit.Calculus.GraphHausdorffMeasure.Library.HypersurfaceIntegration
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.MeanValueApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.Library.MovingDomains

/-! ## L266: Internal apparatus of the heat-ball mean-value inequality: heat balls, their scaling and time fibres, the Evans field and the moving-ball derivative of the heat-ball average -/

/-!
# Apparatus of the heat-ball mean-value inequality

Everything below serves one theorem, `Library.Heat.IsHeatSubsolutionOn.le_integral_heatBall`
(L183, `Library/Heat/HeatSubsolutions.lean`), Evans' mean-value inequality on heat balls
(§2.3.2, Theorem 3 and Ch. 2, Problem 17(a)). New callers should state and use results with the
L183/L265 vocabulary (`Library.Heat.heatBall`, `Library.Heat.IsC21On`,
`Library.Heat.IsHeatSubsolutionOn`), not with the internal encodings of this file.

This file is a port of the reference heat-ball cone (`PDE/Basics/Heat/HeatBall*.lean`,
`HeatParabolicClassC21*.lean` and their `Background/CalculusMeasureTheory` helpers). It is set in
`ℝⁿ = Library.Heat.E n`, integrals are against the product Lebesgue measure on `E n × ℝ`, and its
encodings are internal:

* `Heat.SpaceTimeFundamentalND.heatKernelExtND α x t` is the heat kernel `heatKernelND α x t`
  extended by `0` to `t ≤ 0`, curried. The uncurried form in the Library is
  `Library.Heat.causalHeatKernelND` (L208).
* `Heat.heatBall_ref x t r = {(y,s) | s ≤ t, Φ(x − y, t − s) ≥ r^{−n}}` uses the extended kernel.
  For `r > 0` it equals `Library.Heat.heatBall` (`Heat.mem_heatBall_iff`).
* `Heat.IsC21On_ref` and `Heat.IsHeatSubsolutionOn_ref` are the conjunction forms on `E n` of the
  L265 structures `Library.Heat.IsC21On` and `Library.Heat.IsHeatSubsolutionOn`; the L183 proof
  assembles them from the structure fields.
* `IsometryTransport.fderiv_comp_linearIsometryEquiv` restates
  `Library.fderiv_comp_linearIsometryEquiv` (L47).
* `Heat.FibreIBP.laplacian_eq_sum_fderiv_fderiv` is the `ℝⁿ` standard-basis form, through
  directional derivatives of `y ↦ Df(y)eᵢ`, of `Library.Laplace.laplacian_eq_sum_fderiv_fderiv`.

The same full names are declared in the unpromoted `Contrib/B55/Ref/` port, so no module may
have both in its imports.

Contents, in dependency order:

* the extended kernel, `Heat.heatBall_ref`, `Heat.heatBallAverage` and the elementary geometry of
  heat balls: membership, measurability, boundedness, closure and compactness;
* the parabolic scaling `Heat.heatBallScale` of the unit heat ball, `Heat.heatBall_eq_image` and
  the change of variables `Heat.setIntegral_heatBall_eq`;
* time fibres: `Heat.heatBallRadius`, `Heat.heatBall_fibre_eq_closedBall` and the Fubini formula
  `Heat.setIntegral_heatBall_eq_integral_fibres`;
* Evans' function `Heat.heatBallPsi` and its calculus (`HeatBallPsiCalculus`,
  `HeatBallRadiusCalculus`);
* the weight `|x − y|²/(t − s)²`: integrability, and its total mass `4` on the unit heat ball
  (`Heat.integral_heatBall_weight`);
* the class `Heat.IsC21On_ref` and its joint differentiability;
* the moving-ball derivative of the average: `Heat.hasDerivAt_integral_heatBallScale` and the
  monotonicity criterion `Heat.le_heatBallAverage_of_evansIdentity`;
* the fibrewise integration by parts on balls (`Heat.FibreIBP`);
* the Evans field and the vanishing of its divergence integral: `Heat.evansDivG`,
  `Heat.evansIdentity_heatBall_of_divG` and `Heat.integral_heatBall_evansDivG`.
-/

/-! ### From `PDE/Basics/Heat/HeatKernelSpaceTimeFundamentalND.lean` -/

namespace Library

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace Heat.SpaceTimeFundamentalND

variable {n : ℕ}

/-- `Φ(x,t) = heatKernelND α x t` for `t > 0`, and `0` for `t ≤ 0` (curried; the Library's
uncurried causal kernel is `Library.Heat.causalHeatKernelND`, L208). -/
noncomputable def heatKernelExtND (α : ℝ) (x : E n) (t : ℝ) : ℝ :=
  if 0 < t then heatKernelND α x t else 0

/-- If `0 < t`, then `heatKernelExtND α x t` equals `heatKernelND α x t`. -/
theorem heatKernelExtND_of_pos (α : ℝ) (x : E n) {t : ℝ} (ht : 0 < t) :
    heatKernelExtND α x t = heatKernelND α x t := if_pos ht

/-- If `t ≤ 0`, then `heatKernelExtND α x t` vanishes. -/
theorem heatKernelExtND_of_nonpos (α : ℝ) (x : E n) {t : ℝ} (ht : t ≤ 0) :
    heatKernelExtND α x t = 0 := if_neg (not_lt.mpr ht)

end Heat.SpaceTimeFundamentalND

end Library

/-! ### From `PDE/Basics/Heat/HeatBall.lean` -/

namespace Library

open Set MeasureTheory
open Heat.SpaceTimeFundamentalND (heatKernelExtND heatKernelExtND_of_pos heatKernelExtND_of_nonpos)

namespace Heat

variable {n : ℕ}

/-- **Evans' heat ball** `E(x,t;r) = {(y,s) | s ≤ t, Φ(x − y, t − s) ≥ 1/rⁿ}`, with `Φ` the
fundamental solution of the heat equation extended by `0` to `t ≤ 0`.
Internal form of the apparatus; for `r > 0` it is `Library.Heat.heatBall` (L183), the set callers
should use (`mem_heatBall_iff`). -/
def heatBall_ref (x : E n) (t r : ℝ) : Set (E n × ℝ) :=
  {p | p.2 ≤ t ∧ 1 / r ^ n ≤ heatKernelExtND 1 (x - p.1) (t - p.2)}

/-- The weighted heat-ball average
`(1/(4rⁿ)) ∬_{E(x,t;r)} v(y,s) |x − y|²/(t − s)² dy ds` (Lebesgue measure on `ℝⁿ × ℝ`). -/
noncomputable def heatBallAverage (v : E n → ℝ → ℝ) (x : E n) (t r : ℝ) : ℝ :=
  (1 / (4 * r ^ n)) * ∫ p in heatBall_ref x t r, v p.1 p.2 * (‖x - p.1‖ ^ 2 / (t - p.2) ^ 2)

variable {x : E n} {t r : ℝ}

end Heat

end Library

/-! ### From `PDE/Basics/Heat/HeatBallScaling.lean` -/

namespace Library

open Set MeasureTheory

namespace Heat

variable {n : ℕ}

/-- The linear part of `heatBallScale`, `(y,s) ↦ (r y, r² s)`. -/
noncomputable def heatBallScaleCLM (n : ℕ) (r : ℝ) : E n × ℝ →L[ℝ] E n × ℝ :=
  (r • ContinuousLinearMap.id ℝ (E n)).prodMap (r ^ 2 • ContinuousLinearMap.id ℝ ℝ)

variable {x : E n} {t r : ℝ}

/-- **Evans' weight** `ψ(y,s) = −(n/2) log(4π(t−s)) − |x−y|²/(4(t−s)) + n log r` in coordinates
centred at `(x,t)`; `E(x,t;r) = {(y,s) | s < t, ψ(y,s) ≥ 0}` and `ψ = 0` on the lateral boundary
(Evans §2.3.2, proof of Theorem 3). -/
noncomputable def heatBallPsi (x : E n) (t r : ℝ) (p : E n × ℝ) : ℝ :=
  -((n : ℝ) / 2) * Real.log (4 * Real.pi * (t - p.2)) - ‖x - p.1‖ ^ 2 / (4 * (t - p.2)) +
    n * Real.log r

end Heat

end Library

/-! ### From `PDE/Basics/Heat/HeatBallFubini.lean` -/

namespace Library

open Set MeasureTheory
open scoped ENNReal

namespace Heat

variable {n : ℕ} {x : E n} {t r : ℝ}

end Heat

end Library

/-! ### From `PDE/Basics/Heat/HeatBallAverageContinuity.lean` -/

namespace Library

open Set MeasureTheory Filter Topology

namespace Heat

variable {n : ℕ} {x : E n} {t r : ℝ}

variable {U : Set (E n)} {T : ℝ} {v : E n → ℝ → ℝ}

end Heat

end Library

/-! ### From `PDE/Basics/Heat/HeatBallPsiCalculus.lean` -/

namespace Library

open Set MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace Heat

variable {n : ℕ} {x : E n} {t r : ℝ}

end Heat

end Library

/-! ### From `PDE/Background/CalculusMeasureTheory/UnitBallVolumeSphereArea.lean` -/

namespace Library

open MeasureTheory Real

namespace UnitSphereArea

end UnitSphereArea

end Library

/-! ### From `PDE/Basics/Heat/HeatBallWeightConstant.lean` -/

namespace Library

open Set MeasureTheory
open scoped ENNReal

namespace Heat

variable {n : ℕ}

end Heat

end Library

/-! ### From `PDE/Basics/Heat/HeatBallWeightBounds.lean` -/

namespace Library

open Set MeasureTheory

namespace Heat

variable {n : ℕ}

end Heat

end Library

/-! ### From `PDE/Basics/Heat/HeatParabolicClassC21.lean` -/

namespace Library

open Set InnerProductSpace
open scoped Laplacian

namespace Heat

variable {n : ℕ}

/-- **Evans' class `C²₁(U_T)`** on `U_T = U × (0,T]`: `u`, `D_x u`, `D²_x u`, `u_t` exist and are
continuous on `U_T`, the time derivative being one-sided (within `Iic T`) at the top `t = T`.
Internal conjunction form of the apparatus; callers use the structure `Library.Heat.IsC21On` (L265). -/
def IsC21On_ref (U : Set (E n)) (T : ℝ) (u : E n → ℝ → ℝ) : Prop :=
  (∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => u y t) x) ∧
  (∀ x ∈ U, ∀ t ∈ Ioc 0 T, DifferentiableWithinAt ℝ (u x) (Iic T) t) ∧
  ContinuousOn (fun p : E n × ℝ => u p.1 p.2) (U ×ˢ Ioc 0 T) ∧
  ContinuousOn (fun p : E n × ℝ => fderiv ℝ (fun y => u y p.2) p.1) (U ×ˢ Ioc 0 T) ∧
  ContinuousOn (fun p : E n × ℝ => fderiv ℝ (fderiv ℝ (fun y => u y p.2)) p.1) (U ×ˢ Ioc 0 T) ∧
  ContinuousOn (fun p : E n × ℝ => derivWithin (u p.1) (Iic T) p.2) (U ×ˢ Ioc 0 T)

/-- `v ∈ C²₁(U_T)` is a **subsolution** of the heat equation: `v_t − Δv ≤ 0` in `U_T`.
Internal conjunction form of the apparatus; callers use `Library.Heat.IsHeatSubsolutionOn` (L265). -/
def IsHeatSubsolutionOn_ref (U : Set (E n)) (T : ℝ) (v : E n → ℝ → ℝ) : Prop :=
  IsC21On_ref U T v ∧
    ∀ x ∈ U, ∀ t ∈ Ioc 0 T, derivWithin (v x) (Iic T) t - Δ (fun y => v y t) x ≤ 0

namespace IsC21On_ref

variable {U : Set (E n)} {T : ℝ} {u : E n → ℝ → ℝ}

end IsC21On_ref

namespace IsHeatSubsolutionOn_ref

variable {U : Set (E n)} {T : ℝ} {v : E n → ℝ → ℝ}

end IsHeatSubsolutionOn_ref

end Heat

end Library

/-! ### From `PDE/Basics/Heat/HeatParabolicClassC21Joint.lean` -/

namespace Library

open Set Filter Topology

namespace Heat

variable {n : ℕ} {U : Set (E n)} {T : ℝ} {u : E n → ℝ → ℝ}

namespace IsC21On_ref

end IsC21On_ref

end Heat

end Library

/-! ### From `PDE/Basics/Heat/HeatGradientSquareSubsolutionC21.lean` -/

namespace Library

open Set InnerProductSpace Filter Topology
open scoped Laplacian

namespace Heat

variable {n : ℕ} {U : Set (E n)} {T : ℝ}

end Heat

end Library

/-! ### From `PDE/Basics/Heat/HeatBallDerivative.lean` -/

namespace Library

open Set MeasureTheory Filter Topology InnerProductSpace
open scoped Laplacian

namespace Heat

variable {n : ℕ} {U : Set (E n)} {T : ℝ} {v : E n → ℝ → ℝ} {x : E n} {t r : ℝ}

end Heat

end Library

/-! ### From `PDE/Background/CalculusMeasureTheory/EuclideanLineCoordinateDerivatives.lean` -/

namespace Library

open scoped ContDiff

namespace EuclideanLine

/-- The real Euclidean space of dimension `1`. -/
local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-- The coordinate projection `x ↦ x 0` of `ℝ¹`, as a continuous linear map. -/
noncomputable def coordProj : E1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)

/-- `coordProj x` equals `x 0`. -/
@[simp] theorem coordProj_apply (x : E1) : coordProj x = x 0 := rfl

end EuclideanLine

end Library

/-! ### From `PDE/Background/CalculusMeasureTheory/LinearIsometryTransport.lean` -/

namespace Library

open InnerProductSpace MeasureTheory
open scoped Laplacian

namespace IsometryTransport

section Calculus

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Image of a ball under a linear isometry equivalence. -/
theorem image_ball (A : E ≃ₗᵢ[ℝ] F) (x : E) (r : ℝ) :
    A '' Metric.ball x r = Metric.ball (A x) r :=
  A.toIsometryEquiv.image_ball x r

end Calculus

section Integral

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

end Integral

end IsometryTransport

end Library

/-! ### From `PDE/Background/CalculusMeasureTheory/BallIntegrationByParts.lean` -/

namespace Library

namespace GeneralizedDivergenceStandalone.BallND

open MeasureTheory Set
open scoped RealInnerProductSpace

variable {m : ℕ}

end GeneralizedDivergenceStandalone.BallND

end Library

/-! ### From `PDE/Basics/Heat/HeatBallFibreIBP.lean` -/

namespace Library

open MeasureTheory Set Metric InnerProductSpace
open scoped RealInnerProductSpace Laplacian

namespace Heat.FibreIBP

open GeneralizedDivergenceStandalone

section Succ

variable {m : ℕ}

end Succ

section DimOne

open Laplace.LiouvilleEuclidean Laplace.BallEuclidean EuclideanLine

/-- The real Euclidean space of dimension `1`. -/
local notation "E1" => EuclideanSpace ℝ (Fin 1)

end DimOne

variable {n : ℕ}

end Heat.FibreIBP

end Library

/-! ### From `PDE/Basics/Heat/HeatBallEvansReduction.lean` -/

namespace Library

open Set MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace Laplacian ContDiff

namespace Heat

variable {n : ℕ} {U : Set (E n)} {T : ℝ} {v : E n → ℝ → ℝ} {x : E n} {t ρ : ℝ}

end Heat

end Library

/-! ### From `PDE/Basics/Heat/HeatBallRadiusCalculus.lean` -/

namespace Library

open Set MeasureTheory

namespace Heat

variable {n : ℕ} {x : E n} {t ρ : ℝ}

end Heat

end Library

/-! ### From `PDE/Basics/Heat/HeatBallEvansField.lean` -/

namespace Library

open Set MeasureTheory Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace Heat

variable {n : ℕ} {U : Set (E n)} {T : ℝ} {v : E n → ℝ → ℝ} {x : E n} {t ρ : ℝ}

end Heat

end Library

/-! ### From `PDE/Basics/Heat/HeatBallEvansDivGVanishes.lean` -/

namespace Library

open Set MeasureTheory Filter Topology

namespace Heat

variable {n : ℕ} {U : Set (E n)} {T : ℝ} {v : E n → ℝ → ℝ} {x : E n} {t ρ : ℝ}

end Heat

end Library
