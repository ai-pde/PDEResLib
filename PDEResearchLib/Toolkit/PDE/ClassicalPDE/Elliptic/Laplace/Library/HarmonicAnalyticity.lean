import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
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
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheoremApparatus
import PDEResearchLib.Toolkit.Calculus.GraphHausdorffMeasure.Library.HypersurfaceIntegration
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.MeanValueApparatus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatKernel.Library.HeatKernel
import PDEResearchLib.Toolkit.Calculus.Library.RealAnalyticFunctions

/-! ## L139: Harmonic functions on the model space `EN m`: mean value property, gradient and Cauchy estimates, Liouville, real analyticity, the Schwarz reflection principle -/

/-!
# Harmonic functions in every dimension: estimates, analyticity, reflection

On the model space `EN m = WithLp 2 (EM m × ℝ)` of `ℝ^{m+1}` (`0 < m`, Laplacian of
`GeneralizedDivergenceStandalone`, see L4/L54):

* `BallND.divergence_theorem_ball` — the divergence theorem on a ball, flux through the sphere;
* `MeanValueND.mean_value_ball` — the mean value property on balls; conversely
  `MeanValueND.laplacian_eq_zero_of_mean_value` and
  `MeanValueSmoothND.harmonic_of_sphere_mean_value` (a continuous function with the spherical
  mean value property is `C^∞` and harmonic);
* `HarmonicND.fderiv_apply_mean_value_ball`, `HarmonicND.norm_gradient_le_sup` — the mean value
  property for derivatives and the interior gradient estimate;
  `HarmonicND.liouville_bounded` — bounded harmonic functions on `EN m` are constant;
* `HarmonicND.norm_iteratedFDeriv_le_factorial`, `HarmonicND.analyticAt_of_harmonic` — Cauchy
  estimates for all derivatives and real analyticity;
  `Laplace.AnalyticEuclidean.analyticOnNhd_of_harmonic` on `EuclideanSpace ℝ (Fin n)`, every `n`;
* `ReflectionND.oddExt_harmonic` — the Schwarz reflection principle across `{x_n = 0}`;
  `ReflectionND.eq_zero_of_bounded_harmonic_halfSpace` — the half-space Liouville theorem.

The coordinate-free forms on any finite-dimensional inner product space are in L142
(`Library.Elliptic.HarmonicReflection`).

Adapted from the reference modules `PDE/Background/CalculusMeasureTheory/BallBoundaryND.lean` and
`PDE/Basics/Laplace/{MeanValuePropertyND, MeanValueSmoothnessND, HarmonicEstimatesND,
HarmonicAnalyticityND, ReflectionPrincipleND}.lean`.
-/

section

namespace Library
open RefRoot

namespace GeneralizedDivergenceStandalone
namespace BallND
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
variable {m : ℕ}

end BallND
end GeneralizedDivergenceStandalone

end Library

end

section

namespace Library
open RefRoot

namespace GeneralizedDivergenceStandalone
namespace MeanValueND
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal Pointwise
variable {m : ℕ}

end MeanValueND
end GeneralizedDivergenceStandalone

end Library

end

section

namespace Library
open RefRoot

namespace GeneralizedDivergenceStandalone
namespace MeanValueSmoothND
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal Convolution ContDiff
variable {m : ℕ}

end MeanValueSmoothND
end GeneralizedDivergenceStandalone

end Library

end

section

namespace Library
open RefRoot

namespace GeneralizedDivergenceStandalone
namespace HarmonicND
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
variable {m : ℕ}
/-- **Basis expansion of the Laplacian**: `Δu(x) = Σᵢ D²u(x)[eᵢ, eᵢ]` for the standard
orthonormal basis `eᵢ` of `EN m` (unconditional, via the bridge to Mathlib's `Δ`). -/
theorem laplacian_eq_sum_fderiv2 (u : EN m → ℝ) (x : EN m) :
    laplacian u x = ∑ i, fderiv ℝ (fderiv ℝ u) x (stdOrthonormalBasis ℝ (EN m) i)
      (stdOrthonormalBasis ℝ (EN m) i) := by
  rw [Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  rfl

end HarmonicND
end GeneralizedDivergenceStandalone

end Library

end

section

namespace Library
open RefRoot

open MeasureTheory Set Filter Topology
open scoped ContDiff Nat
namespace GeneralizedDivergenceStandalone
namespace HarmonicND
variable {m : ℕ}

end HarmonicND
end GeneralizedDivergenceStandalone
namespace Laplace.AnalyticEuclidean
open InnerProductSpace GeneralizedDivergenceStandalone
open scoped Laplacian

end Laplace.AnalyticEuclidean

end Library

end

section

namespace Library
open RefRoot

namespace GeneralizedDivergenceStandalone
namespace ReflectionND
open MeasureTheory Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal Laplacian ContDiff Convolution
variable {m : ℕ}

/-- The reflection `(x', x_n) ↦ (x', −x_n)` across the hyperplane `{x_n = 0}`, as a linear
isometry of `EN m`. -/
noncomputable def reflect : EN m ≃ₗᵢ[ℝ] EN m :=
  LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ (EM m))
    (LinearIsometryEquiv.neg ℝ)

/-- `reflect x` equals `WithLp.toLp 2 (x.fst, -x.snd)`. -/
lemma reflect_apply (x : EN m) : reflect x = WithLp.toLp 2 (x.fst, -x.snd) := by
  rw [reflect, LinearIsometryEquiv.withLpProdCongr_apply]
  rfl

/-- `(reflect x).snd` equals `-x.snd`. -/
@[simp] lemma reflect_snd (x : EN m) : (reflect x).snd = -x.snd := by
  rw [reflect_apply]; rfl

/-- `reflect` is an involution. -/
@[simp] lemma reflect_reflect (x : EN m) : reflect (reflect x) = x := by
  rw [reflect_apply, reflect_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, neg_neg]
  rfl

/-- The vertical unit vector `e_n = (0, 1)`. -/
noncomputable def vert : EN m := WithLp.toLp 2 ((0 : EM m), (1 : ℝ))

/-- `(vert : EN m).snd` equals one. -/
@[simp] lemma vert_snd : (vert : EN m).snd = 1 := rfl

/-- The last coordinate as a continuous linear map has derivative `sndL`. -/
lemma hasFDerivAt_snd (y : EN m) :
    HasFDerivAt (fun x : EN m => x.snd) (WithLp.sndL 2 ℝ (EM m) ℝ) y :=
  (WithLp.sndL 2 ℝ (EM m) ℝ).hasFDerivAt

end ReflectionND
end GeneralizedDivergenceStandalone

end Library

end
