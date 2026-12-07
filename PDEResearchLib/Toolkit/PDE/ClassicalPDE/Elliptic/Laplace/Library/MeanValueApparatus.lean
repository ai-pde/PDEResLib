import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
import Mathlib.Topology.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.CompletePartialOrder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Average
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.HilbertSpaces
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.Calculus.Library.SmoothCutoff
import PDEResearchLib.Toolkit.Calculus.Library.UniformLimits
import PDEResearchLib.Toolkit.FunctionSpaces.Holder.Library.HolderSpaces
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheoremApparatus
import PDEResearchLib.Toolkit.Calculus.GraphHausdorffMeasure.Library.HypersurfaceIntegration
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus

/-! ## L54: Internal apparatus of the Laplace-equation results: spherical means, mean-value properties, sub-mean-value inequalities, harmonic estimates, the ball representation formula -/

/-!
# Internal apparatus: spherical means and mean-value properties

Reference proofs behind L49, ported from `PDE/Basics/Laplace/*` (`MeanValuePropertyND`,
`SphericalMeanDerivativeAllDimensions`, `HarmonicIffMeanValueEuclidean`,
`SubharmonicMeanValueEuclidean`, `SubharmonicSphereMeanAllDimensions`, `RepresentationFormulaND`,
…): the spherical mean `MeanValueND.sphericalMean` and its derivative, mean-value property and its
converse, sub-mean-value inequalities on balls and spheres in every dimension, strong maximum
principles, harmonic estimates, and the Green representation formula on balls.
-/

section

/-! Ported from reference `PDE/Basics/Laplace/MeanValuePropertyND.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# The mean value property for harmonic functions in every dimension

This module proves the spherical and solid mean value properties for harmonic
functions on the divergence-theorem model space `EN m = WithLp 2 (EM m × ℝ)`
(Euclidean `ℝ^{m+1}`, `0 < m`), together with the sub-mean-value inequalities for
subharmonic functions and the converse (a `C²` function with the spherical mean value
property on small spheres is harmonic).

Throughout, `μHE[m]` is Mathlib's `m`-dimensional Euclidean Hausdorff measure (the surface
measure on spheres) and `laplacian = div ∘ gradient` is the Laplacian of
`GeneralizedDivergenceStandalone`; the headline theorems are also restated with Mathlib's `Δ`
through `Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib`.

Main results (`x₀ : EN m`, `O` open, `Metric.closedBall x₀ R ⊆ O`, `u ∈ C²(O)`):

* `MeanValueND.sphereMeasure_pos`, `MeanValueND.muHE_sphere_eq` — positivity and the scaling
  law `μHE[m] (sphere x₀ r) = ofReal (r ^ m) * μHE[m] (sphere 0 1)`;
* `MeanValueND.hasDerivAt_sphericalMean`, `MeanValueND.deriv_sphericalMean_eq` — the spherical
  mean `ψ(r) = ∫_{S¹} u(x₀ + rω) dσ(ω)` is differentiable with `ψ'(r) = r^{-m} ∫_{B_r} Δu`;
* `MeanValueND.mean_value_sphere`, `MeanValueND.mean_value_ball` — the mean value property
  for harmonic functions;
* `MeanValueND.subharmonic_le_sphere_average_ref`, `MeanValueND.subharmonic_le_ball_average_ref`,
  `MeanValueND.sphericalMean_mono_of_subharmonic` — the sub-mean-value inequalities;
* `MeanValueND.laplacian_eq_zero_of_mean_value` — the converse;
* `MeanValueND.mean_value_sphere_mathlib`, `MeanValueND.mean_value_ball_mathlib`,
  `MeanValueND.mathlibLaplacian_eq_zero_of_mean_value` — the same with Mathlib's `Δ`.
-/

namespace GeneralizedDivergenceStandalone

namespace MeanValueND

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal Pointwise

variable {m : ℕ}

/-- Spheres are measurable.
Reference: `GeneralizedDivergenceStandalone.MeanValueND.measurableSet_sphere'` (`PDE/Basics/Laplace/MeanValuePropertyND.lean`). -/
lemma measurableSet_sphere' (x₀ : EN m) (r : ℝ) : MeasurableSet (Metric.sphere x₀ r) :=
  Metric.isClosed_sphere.measurableSet

/-! ### The dilation `ω ↦ x₀ + r • ω` and the surface measure of spheres -/

/-- The surface measure `μHE[m] (sphere x₀ r)` of a sphere, as a real number.
Reference: `GeneralizedDivergenceStandalone.MeanValueND.sphereMeasure` (`PDE/Basics/Laplace/MeanValuePropertyND.lean`). -/
noncomputable def sphereMeasure (x₀ : EN m) (r : ℝ) : ℝ := (μHE[m] (Metric.sphere x₀ r)).toReal

/-- The dilation maps the unit sphere onto `sphere x₀ r`.
Reference: `GeneralizedDivergenceStandalone.MeanValueND.image_dil_sphere` (`PDE/Basics/Laplace/MeanValuePropertyND.lean`). -/
lemma image_dil_sphere (x₀ : EN m) {r : ℝ} (hr : 0 < r) :
    (fun ω : EN m => x₀ + r • ω) '' Metric.sphere (0 : EN m) 1 = Metric.sphere x₀ r := by
  ext y
  constructor
  · rintro ⟨ω, hω, rfl⟩
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, mem_sphere_zero_iff_norm.mp hω, mul_one]
  · intro hy
    refine ⟨r⁻¹ • (y - x₀), ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
        ← dist_eq_norm, Metric.mem_sphere.mp hy, inv_mul_cancel₀ hr.ne']
    · show x₀ + r • r⁻¹ • (y - x₀) = y
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

/-- The surface measure scales like `r ^ m` under the dilation `ω ↦ x₀ + r • ω`.
Reference: `GeneralizedDivergenceStandalone.MeanValueND.muHE_image_dil` (`PDE/Basics/Laplace/MeanValuePropertyND.lean`). -/
lemma muHE_image_dil (x₀ : EN m) {r : ℝ} (hr : r ≠ 0) (S : Set (EN m)) :
    μHE[m] ((fun ω : EN m => x₀ + r • ω) '' S) = (‖r‖₊ : ℝ≥0∞) ^ m * μHE[m] S := by
  have h1 : (fun ω : EN m => x₀ + r • ω) '' S = (fun y : EN m => x₀ + y) '' (r • S) := by
    rw [← Set.image_smul, Set.image_image]
  have h2 : μHE[m] ((fun y : EN m => x₀ + y) '' (r • S)) = μHE[m] (r • S) :=
    (isometry_vadd (EN m) x₀).euclideanHausdorffMeasure_image (r • S)
  rw [h1, h2, Measure.euclideanHausdorffMeasure_smul₀ m hr, ENNReal.smul_def, smul_eq_mul,
    ENNReal.coe_pow]

/-- Surjectivity of the dilation (`r ≠ 0`).
Reference: `GeneralizedDivergenceStandalone.MeanValueND.dil_surjective` (`PDE/Basics/Laplace/MeanValuePropertyND.lean`). -/
lemma dil_surjective (x₀ : EN m) {r : ℝ} (hr : r ≠ 0) :
    Function.Surjective (fun ω : EN m => x₀ + r • ω) := fun y =>
  ⟨r⁻¹ • (y - x₀), by
    show x₀ + r • r⁻¹ • (y - x₀) = y
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul, add_sub_cancel]⟩

/-- The dilation is a measurable embedding (it is a homeomorphism).
Reference: `GeneralizedDivergenceStandalone.MeanValueND.measurableEmbedding_dil` (`PDE/Basics/Laplace/MeanValuePropertyND.lean`). -/
lemma measurableEmbedding_dil (x₀ : EN m) {r : ℝ} (hr : r ≠ 0) :
    MeasurableEmbedding (fun ω : EN m => x₀ + r • ω) := by
  exact (measurableEmbedding_addLeft x₀).comp (measurableEmbedding_const_smul₀ hr)

/-- The dilation pushes `‖r‖₊ ^ m • μHE[m]` forward to `μHE[m]`.
Reference: `GeneralizedDivergenceStandalone.MeanValueND.measurePreserving_dil` (`PDE/Basics/Laplace/MeanValuePropertyND.lean`). -/
lemma measurePreserving_dil (x₀ : EN m) {r : ℝ} (hr : r ≠ 0) :
    MeasurePreserving (fun ω : EN m => x₀ + r • ω)
      (((‖r‖₊ : ℝ≥0∞) ^ m) • (μHE[m] : Measure (EN m))) μHE[m] := by
  have hmeas : Measurable (fun ω : EN m => x₀ + r • ω) :=
    (measurableEmbedding_dil x₀ hr).measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.smul_apply, smul_eq_mul, ← muHE_image_dil x₀ hr,
    Set.image_preimage_eq _ (dil_surjective x₀ hr)]

/-- [tbnode: ref:6ddfb4bc14364998ade4bda5] **Change of variables on spheres**:
`∫_{S(x₀,r)} f dσ = r^m ∫_{S(0,1)} f(x₀ + rω) dσ(ω)`.
Reference: `GeneralizedDivergenceStandalone.MeanValueND.integral_sphere_dil` (`PDE/Basics/Laplace/MeanValuePropertyND.lean`). -/
theorem integral_sphere_dil (x₀ : EN m) {r : ℝ} (hr : 0 < r) (f : EN m → ℝ) :
    ∫ x in Metric.sphere x₀ r, f x ∂μHE[m]
      = r ^ m * ∫ ω in Metric.sphere (0 : EN m) 1, f (x₀ + r • ω) ∂μHE[m] := by
  rw [← image_dil_sphere x₀ hr,
    (measurePreserving_dil x₀ hr.ne').setIntegral_image_emb (measurableEmbedding_dil x₀ hr.ne') f,
    Measure.restrict_smul, integral_smul_measure, smul_eq_mul, ENNReal.toReal_pow,
    ENNReal.coe_toReal, coe_nnnorm, Real.norm_of_nonneg hr.le]

/-- [tbnode: ref:5dbc01d3722445eeb0d5975d] Spheres have finite surface measure.
Reference: `GeneralizedDivergenceStandalone.MeanValueND.muHE_sphere_lt_top` (`PDE/Basics/Laplace/MeanValuePropertyND.lean`). -/
theorem muHE_sphere_lt_top (hm : 0 < m) (x₀ : EN m) {r : ℝ} (hr : 0 < r) :
    μHE[m] (Metric.sphere x₀ r) < ⊤ := by
  have h := measure_frontier_lt_top hm Metric.isOpen_ball Metric.isBounded_ball
    (BallND.hasC1Boundary_ball_EN x₀ hr)
  rwa [frontier_ball x₀ hr.ne'] at h

/-- Finite measure instance for `μHE[m]` restricted to a sphere.
Reference: `GeneralizedDivergenceStandalone.MeanValueND.isFiniteMeasure_restrict_sphere` (`PDE/Basics/Laplace/MeanValuePropertyND.lean`). -/
theorem isFiniteMeasure_restrict_sphere (hm : 0 < m) (x₀ : EN m) {r : ℝ} (hr : 0 < r) :
    IsFiniteMeasure ((μHE[m] : Measure (EN m)).restrict (Metric.sphere x₀ r)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact muHE_sphere_lt_top hm x₀ hr

/-- A function continuous on a sphere is `μHE[m]`-integrable on it.
Reference: `GeneralizedDivergenceStandalone.MeanValueND.integrableOn_sphere_of_continuousOn` (`PDE/Basics/Laplace/MeanValuePropertyND.lean`). -/
theorem integrableOn_sphere_of_continuousOn (hm : 0 < m) (x₀ : EN m) {r : ℝ} (hr : 0 < r)
    {f : EN m → ℝ} (hf : ContinuousOn f (Metric.sphere x₀ r)) :
    IntegrableOn f (Metric.sphere x₀ r) μHE[m] := by
  haveI := isFiniteMeasure_restrict_sphere hm x₀ hr
  obtain ⟨C, hC⟩ := (isCompact_sphere x₀ r).exists_bound_of_continuousOn hf
  refine (integrable_const C).mono' (hf.aestronglyMeasurable (measurableSet_sphere' x₀ r)) ?_
  exact ae_restrict_of_forall_mem (measurableSet_sphere' x₀ r) fun x hx => hC x hx

/-- The dimension of `EN m` is `m + 1`.
Reference: `GeneralizedDivergenceStandalone.MeanValueND.finrank_EN` (`PDE/Basics/Laplace/MeanValuePropertyND.lean`). -/
lemma finrank_EN : Module.finrank ℝ (EN m) = m + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (EM m × ℝ)).finrank_eq, Module.finrank_prod,
    finrank_euclideanSpace_fin, Module.finrank_self]

/-- `div (x ↦ x − x₀) = m + 1`.
Reference: `GeneralizedDivergenceStandalone.MeanValueND.div_sub_const` (`PDE/Basics/Laplace/MeanValuePropertyND.lean`). -/
lemma div_sub_const (x₀ x : EN m) : div (fun y : EN m => y - x₀) x = (m : ℝ) + 1 := by
  unfold div
  rw [fderiv_sub_const, fderiv_fun_id]
  simp only [ContinuousLinearMap.coe_id', id_eq]
  have h : ∀ i, ⟪stdOrthonormalBasis ℝ (EN m) i, stdOrthonormalBasis ℝ (EN m) i⟫ = (1 : ℝ) :=
    fun i => (stdOrthonormalBasis ℝ (EN m)).orthonormal.1 i |> fun h => by
      rw [real_inner_self_eq_norm_sq, h, one_pow]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, finrank_EN, nsmul_eq_mul,
    mul_one, Nat.cast_add, Nat.cast_one]

/-! ### The spherical mean and its derivative -/

/-! ### The mean value property -/

/-! ### The converse: the mean value property forces harmonicity -/

section MathlibLaplacian

open InnerProductSpace
open scoped Laplacian

end MathlibLaplacian

end MeanValueND

end GeneralizedDivergenceStandalone


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/HarmonicEstimatesND.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# Consequences of the mean value property for harmonic functions in every dimension

This module collects the classical consequences of the mean value property
(`MeanValueND.mean_value_ball`) for harmonic functions on the divergence-theorem model space
`EN m = WithLp 2 (EM m × ℝ)` of `ℝ^{m+1}` (`0 < m`), with `laplacian = div ∘ gradient` the Laplacian
of `GeneralizedDivergenceStandalone`.

Main results (`u : EN m → ℝ`):

* `HarmonicND.laplacian_fderiv_apply`, `HarmonicND.laplacian_fderiv_eq_zero` — for `C³` `u`,
  `Δ(∂_w u) = ∂_w(Δu)`; in particular directional derivatives of harmonic functions are harmonic;
* `HarmonicND.fderiv_apply_mean_value_ball` — the mean value property for `∂_w u`,
  `∂_w u(x₀) = (1/|B_r|) ∫_{B(x₀,r)} ∂_w u`, for `u ∈ C²` harmonic (by differentiating the
  mean value property of `u` under the integral sign);
* `HarmonicND.fderiv_apply_bound_sup`, `HarmonicND.norm_gradient_le_sup` — the **interior
  gradient estimate** `|∂_w u(x₀)| ≤ ((m+1)/r) · sup_{B̄(x₀,r)} |u| · ‖w‖` (Evans §2.2.3c, `k = 1`);
* `HarmonicND.norm_gradient_le_integral` — its `L¹` form
  `‖∇u(x₀)‖ ≤ (2^{m+2} (m+1) / (α r^{m+2})) ∫_{B(x₀,r)} |u|`, `α = |B(0,1)|`;
* `HarmonicND.liouville_bounded` — **Liouville**: a bounded harmonic function on `EN m` is
  constant; `HarmonicND.eq_zero_of_integrable`, `HarmonicND.eq_zero_of_memLp_two` — an `L¹` or
  `L²` harmonic function on `EN m` vanishes identically;
* `HarmonicND.le_of_mean_value_of_ball_subset`, `HarmonicND.harnack_half_ball`,
  `HarmonicND.harnack_half_ball_of_harmonic` — **Harnack** inequalities for nonnegative functions
  with the mean value property: `u(x) ≤ 2^{m+1} u(x₀)` for `x ∈ B(x₀, R/2)`;
* `HarmonicND.liouville_of_sublinear` — Liouville for sublinear growth `|u(x)| ≤ φ(‖x‖)`,
  `φ(R)/R → 0`;
* `HarmonicND.iteratedFDeriv_eq_zero_of_polynomial_growth`,
  `HarmonicND.exists_mvPolynomial_of_polynomial_growth` — a smooth harmonic function with
  `|u(x)| ≤ C (1 + ‖x‖)^k` has `D^{k+1} u ≡ 0` and is a polynomial of degree `≤ k`;
* `HarmonicND.strong_maximum_principle`, `HarmonicND.strong_minimum_principle` — the **strong
  maximum principle** on connected open sets, via local constancy on balls
  (`HarmonicND.eqOn_ball_of_le`) and connectedness;
* `*_mathlib` — restatements of the headline results with Mathlib's `Δ`.
-/

namespace GeneralizedDivergenceStandalone

namespace HarmonicND

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {m : ℕ}

/-! ### The Laplacian as a sum of second directional derivatives -/

/-! ### The mean value property for derivatives -/

/-! ### The strong maximum principle via the mean value property -/

/-! ### Harmonic functions against radial weights -/

end HarmonicND

end GeneralizedDivergenceStandalone


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/GreenFirstIdentityBallEuclidean.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# Integration by parts on Euclidean balls: `∫_{B_R} u Δu = −∫_{B_R} |∇u|² + ∫_{∂B_R} u ∂_ν u`

Green's first identity with `p = q = u` on the ball `B_R(0) ⊆ ℝⁿ`, in the standard model
`EuclideanSpace ℝ (Fin n)` with Mathlib's Laplacian `Δ`, together with the bound of the boundary
flux by `sup_{|x| = R} |u| |∇u|` times the surface area of the sphere.

* `n = m + 1 ≥ 2`: `Laplace.BallEuclidean.integral_mul_laplacian_ball_succ` transports the library
  identity `BallND.green_first_identity_ball` (model `EN m` of the divergence theorem) along the
  linear isometry `enEquiv m : EN m ≃ₗᵢ ℝ^{m+1}`; the boundary integral is over the sphere of
  `EN m` against the `m`-dimensional Hausdorff measure `μHE[m]`, and
  `abs_flux_sphere_le` bounds it by `C · R^m · |∂B_1|` when `|u| |∇u| ≤ C` on `|x| = R`
  (`MeanValueND.muHE_sphere_eq`).
* `n = 1`: `integral_mul_laplacian_ball_dim_one` is the one-dimensional integration by parts
  `∫_{-R}^{R} g g'' = [g g']_{-R}^{R} − ∫_{-R}^{R} g'²`, `g = u ∘ coordCLM`, with the ball
  `B_R(0) ⊆ ℝ¹` transported to `(−R, R)` along the measure-preserving coordinate `x ↦ x 0`
  (`setIntegral_ball_eq_intervalIntegral`); the "surface area" of `∂B_R = {±R}` is `2`.
* All `n ≥ 1`: `exists_const_integral_mul_laplacian_ball_le` — there is `A ≥ 0` (the surface
  area of the unit sphere) such that for every `R > 0`, `u ∈ C²` and `C` with
  `|u| ‖∇u‖ ≤ C` on `|x| = R`,
  `∫_{B_R} u Δu ≤ −∫_{B_R} ‖∇u‖² + A R^{n-1} C`.

This is the spatial integration by parts of the energy identity on `B_R × (0,T)` for the heat
equation on `ℝⁿ` ("integrate by parts as in the bounded-domain case on `B_R(0)` and let `R → ∞`").
-/

open MeasureTheory Set Metric InnerProductSpace Filter
open scoped RealInnerProductSpace Laplacian
open GeneralizedDivergenceStandalone

namespace Laplace.BallEuclidean

/-! ### Dimension `n = m + 1 ≥ 2`: transport of Green's first identity -/

/-! ### Dimension `n = 1`: integration by parts on `(−R, R)` -/

section DimOne

open Laplace.LiouvilleEuclidean EuclideanLine

/-- The real Euclidean space of dimension `1`. -/
local notation "E1" => EuclideanSpace ℝ (Fin 1)

end DimOne

/-! ### All dimensions `n ≥ 1` -/

end Laplace.BallEuclidean


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/MeanValueBallEuclidean.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# The ball mean value property on `EuclideanSpace ℝ (Fin n)`, every dimension

The library's solid mean value property for harmonic functions
(`MeanValueND.mean_value_ball_mathlib`) lives on the divergence-theorem model
`EN m = WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)` of `ℝ^{m+1}`, `m ≥ 1`. This module states it on
the standard model `EuclideanSpace ℝ (Fin n)` with Mathlib's Laplacian `Δ`, for a `C²` function
harmonic on the whole space and **every** dimension `n`:

* `volume_ball_dim_one`, `setIntegral_ball_dim_one`: on `ℝ¹` the ball `B(x,r)` is the interval
  `(x₀ − r, x₀ + r)` of the coordinate, of length `2r`, and ball integrals are interval integrals;
* `mean_value_ball_dim_one`: `n = 1`, where harmonic functions are affine, `u(y) = a + c y₀`, and
  `∫_{x₀−r}^{x₀+r} (a + c t) dt = 2r (a + c x₀)`;
* `mean_value_ball_dim_zero`: `n = 0` (the one-point space);
* `mean_value_ball_succ`: `n = m + 1 ≥ 2`, transported from `EN m` along the linear isometry
  `EuclideanModel.enEquiv m`;
* `mean_value_ball_euclidean`: **`u(x) = (1/|B(x,r)|) ∫_{B(x,r)} u`** for every `n`;
* `abs_mul_volume_le_integral_abs_euclidean`: the resulting bound `|u(x)| |B(x,r)| ≤ ∫_{B(x,r)} |u|`;
* `abs_le_div_volume_unitBall_of_integral_ball_le_euclidean`: if `∫_{B(x,1)} |u| ≤ C` for all
  `x`, then `|u(x)| ≤ C / |B(0,1)|` — `u` is bounded (every `n`; the case `n ≥ 2` is
  `Laplace.LiouvilleEuclidean.abs_le_div_volume_unitBall_of_integral_ball_le_succ`).
-/

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped Laplacian

namespace Laplace.MeanValueEuclidean

open GeneralizedDivergenceStandalone Laplace.LiouvilleEuclidean Laplace.BallEuclidean

/-! ### Dimension one -/

section DimOne

/-- The real Euclidean space of dimension `1`. -/
local notation "E1" => EuclideanSpace ℝ (Fin 1)

end DimOne

/-! ### Dimension zero -/

/-! ### Dimension `m + 1 ≥ 2`: transport from `EN m` -/

/-! ### Every dimension -/

end Laplace.MeanValueEuclidean


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/SubharmonicMeanValueND.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# Subharmonic functions in every dimension: maximum principles and Bochner-type identities

This module continues `Basics.Laplace.MeanValuePropertyND` on the divergence-theorem model
space `EN m = WithLp 2 (EM m × ℝ)` of `ℝ^{m+1}` (`0 < m`), with `laplacian = div ∘ gradient` the
Laplacian of `GeneralizedDivergenceStandalone`. A `C²` function `u` on an open set `O` is
*subharmonic* when `0 ≤ laplacian u` on `O`.

Main results:

* `SubharmonicND.subharmonic_le_ball_average_of_ball_subset` — the sub-mean-value inequality
  `u(x₀) ≤ ⨍_{B(x₀,r)} u` when only the *open* ball lies in `O` and `u` is continuous on the
  closed ball;
* `SubharmonicND.eqOn_ball_of_le_of_eq` — local rigidity: a subharmonic `u ≤ M` with `u(x₀) = M`
  is `≡ M` on every ball `B(x₀,r)` with `closedBall x₀ r ⊆ O`;
* `SubharmonicND.eq_of_le_of_eq_of_isPreconnected` — the **strong maximum principle** on a
  connected open set;
* `SubharmonicND.exists_frontier_isMaxOn`, `SubharmonicND.sSup_image_closure_eq_sSup_image_frontier`
  — the **weak maximum principle** `max_Ū u = max_{∂U} u` on a bounded open set, for
  `u ∈ C²(U) ∩ C(Ū)` (proved from the sub-mean-value inequality, not from the second-derivative test);
* `SubharmonicND.laplacian_comp_ref`, `SubharmonicND.laplacian_comp_nonneg_of_convexOn` — the chain
  rule `Δ(φ ∘ u) = φ''(u) ‖∇u‖² + φ'(u) Δu` and *convex functions of harmonic functions are
  subharmonic*;
* `SubharmonicND.laplacian_sum`, `SubharmonicND.laplacian_sq` — linearity of `Δ` and
  `Δ(f²) = 2‖∇f‖² + 2 f Δf`;
* `SubharmonicND.laplacian_norm_sq_gradient` — the **Bochner-type identity**
  `Δ‖∇u‖² = 2 Σᵢⱼ (∂ᵢ∂ⱼu)² + 2 ⟪∇u, ∇Δu⟫` for `C³` `u`, and
  `SubharmonicND.laplacian_norm_sq_gradient_nonneg` — `‖∇u‖²` is subharmonic for harmonic `u`;
* `SubharmonicND.integral_ball_eq_smul_unitBall` — the scaling law
  `∫_{B(x₀,r)} f = r^{m+1} ∫_{B(0,1)} f(x₀ + r z) dz`, and
  `SubharmonicND.hasDerivAt_normalized_sphericalMean` — the derivative of the normalized spherical
  mean in the form `M'(r) = (r/n) ⨍_{B(0,1)} Δu(x₀ + r z) dz`, `n = m + 1`.
-/

namespace GeneralizedDivergenceStandalone

namespace SubharmonicND

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {m : ℕ}

/-! ### The sub-mean-value inequality for open balls -/

end SubharmonicND

end GeneralizedDivergenceStandalone


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/SubharmonicMeanValueEuclidean.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# The sub-mean-value inequality on `EuclideanSpace ℝ (Fin n)`, every dimension

Blueprint topic: `pde_latex/PDE/Basics/Laplace/LaplaceMeanValue.tex` (mean value property and
sub-mean-value inequality).

The library's sub-mean-value inequality for `C²` subharmonic functions
(`MeanValueND.subharmonic_le_ball_average_mathlib`: spherical means are nondecreasing because
`M'(ρ) = (1/(nα_n ρ^{n-1})) ∫_{B(x,ρ)} Δu ≥ 0` by the divergence theorem, then polar integration)
lives on the divergence-theorem model `EN m = ℝᵐ × ℝ` of `ℝ^{m+1}`, `m ≥ 1`. This module states it
on the standard model `EuclideanSpace ℝ (Fin n)` with Mathlib's Laplacian `Δ`, for a function
`u ∈ C²(Ω)` with `Δu ≥ 0` on an open set `Ω`, every dimension `n`, and every ball `B(x,r) ⋐ Ω`.

* One-dimensional calculus (`ℝ`): `monotoneOn_deriv_of_deriv_deriv_nonneg` (`f'' ≥ 0` on an open
  set forces `f'` nondecreasing on convex subsets), the two-point "spherical" mean
  `symmetricMean f a ρ = (f(a+ρ) + f(a−ρ))/2` with `hasDerivAt_symmetricMean`,
  `symmetricMean_monotoneOn` (`M' = (f'(a+ρ) − f'(a−ρ))/2 ≥ 0`), the polar formula
  `integral_eq_two_mul_integral_symmetricMean` (`∫_{a−r}^{a+r} f = 2 ∫_0^r M`), and the resulting
  `two_mul_le_integral_of_deriv_deriv_nonneg` (`2r f(a) ≤ ∫_{a−r}^{a+r} f`);
* `subharmonic_le_ball_average_dim_one`: `n = 1`, via the coordinate `coordCLM`;
* `subharmonic_le_ball_average_succ`: `n = m + 1 ≥ 2`, transported from `EN m` along the linear
  isometry `EuclideanModel.enEquiv m`;
* `subharmonic_le_ball_average_euclidean`: **`u(x) ≤ (1/|B(x,r)|) ∫_{B(x,r)} u`** for every `n`,
  every open `Ω`, every `u ∈ C²(Ω)` with `Δu ≥ 0` on `Ω` and every `B̄(x,r) ⊆ Ω`.
-/

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped Laplacian

namespace Laplace.MeanValueEuclidean

open GeneralizedDivergenceStandalone Laplace.LiouvilleEuclidean Laplace.LogGradientEuclidean

/-! ### One-dimensional calculus: `f'' ≥ 0` and symmetric means -/

section OneDim

/-- The two-point ("spherical" in dimension one) mean of `f` around `a`:
`M(ρ) = (f(a+ρ) + f(a−ρ)) / 2`.
Reference: `Laplace.MeanValueEuclidean.symmetricMean` (`PDE/Basics/Laplace/SubharmonicMeanValueEuclidean.lean`). -/
noncomputable def symmetricMean (f : ℝ → ℝ) (a ρ : ℝ) : ℝ := (f (a + ρ) + f (a - ρ)) / 2

/-- Reference: `Laplace.MeanValueEuclidean.symmetricMean_zero` (`PDE/Basics/Laplace/SubharmonicMeanValueEuclidean.lean`). -/
@[simp] theorem symmetricMean_zero (f : ℝ → ℝ) (a : ℝ) : symmetricMean f a 0 = f a := by
  simp [symmetricMean]

end OneDim

/-! ### Dimension one -/

section DimOne

/-- The real Euclidean space of dimension `1`. -/
local notation "E1" => EuclideanSpace ℝ (Fin 1)

end DimOne

/-! ### Dimension `m + 1 ≥ 2`: transport from `EN m` -/

section Succ

variable {m : ℕ}

end Succ

/-! ### Every dimension -/

end Laplace.MeanValueEuclidean


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/ConvexCompositionSubharmonicEuclidean.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# Convex functions of harmonic functions are subharmonic; the `L²` Liouville theorem via `u²`

Blueprint topic: `pde_latex/PDE/Basics/Laplace/LaplaceMeanValue.tex` (sub-mean-value inequality
and its consequences).

On the standard model `EuclideanSpace ℝ (Fin n)` with Mathlib's Laplacian `Δ`, for every
dimension `n`:

* `contDiffOn_comp_real`: `F ∈ C²(ℝ)`, `u ∈ C²(U)` ⟹ `F ∘ u ∈ C²(U)`;
* `laplacian_comp_mathlib`: the **chain rule** `Δ(F ∘ u)(x) = F''(u x) |∇u(x)|² + F'(u x) Δu(x)`
  (Mathlib-`Δ` form of `Laplace.laplacian_comp_ref`);
* `laplacian_comp_nonneg_of_convexOn_mathlib` / `neg_laplacian_comp_nonpos_of_convexOn_ref`: if `u` is
  harmonic on an open set `U` and `F` is convex, then `Δ(F ∘ u) = F''(u)|∇u|² ≥ 0` on `U`, i.e.
  `F ∘ u` is subharmonic (`−Δ(F ∘ u) ≤ 0`);
* `laplacian_sq_nonneg_of_harmonic`: the special case `F(s) = s²`: `u²` is subharmonic;
* `sq_mul_volume_ball_le_integral_sq`: for `u ∈ C²(ℝⁿ) ∩ L²(ℝⁿ)` harmonic,
  `u(x₀)² |B_r(x₀)| ≤ ∫_{B_r(x₀)} u² ≤ ‖u‖²_{L²}` (sub-mean-value inequality for `u²`);
* `eq_zero_of_memLp_two_of_sq_subharmonic` (`n ≥ 1`): hence `u(x₀)² ≤ ‖u‖²_{L²} / (ω_n rⁿ) → 0`
  as `r → ∞`, so `u ≡ 0`.

The last two results give the textbook route "`u²` subharmonic + solid sub-mean-value
inequality" to the `L²` Liouville theorem, complementing the Cauchy–Schwarz route of
`Laplace.HarmonicL2Euclidean.eq_zero_of_memLp_two`.
-/

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped Laplacian

namespace Laplace.ConvexCompositionEuclidean

variable {n : ℕ}

end Laplace.ConvexCompositionEuclidean


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/GreenDirichletOneDimensional.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library

/-!
# Green's first identity with Dirichlet data on a bounded interval of the line `ℝ¹`

The divergence-theorem framework (`GeneralizedDivergenceStandalone`, model `EN m` of `ℝ^{m+1}`)
proves Green's identities for `m ≥ 1` only. This module supplies the missing one-dimensional case
`m = 0` (`ℝ¹ = EN 0`), so that energy arguments for the Dirichlet heat equation on "a bounded
domain in `ℝⁿ`" cover every `n ≥ 1`:

    ∫_Ω w Δw = −∫_Ω |∇w|²      for `w ∈ C²(Ō)`, `w = 0` on `∂Ω`,

for `Ω ⊂ EN 0` a bounded open interval (`Laplace.GreenOneDim.integral_mul_laplacian_of_dirichlet`).
The proof transports everything along the linear isometry `lineEquiv : EN 0 ≃ₗᵢ[ℝ] ℝ`
(`Δw = W''`, `|∇w| = |W'|` for the profile `W = w ∘ lineEquiv⁻¹`, Lebesgue measure is preserved),
identifies the image of `Ω` with the open interval `(inf, sup)` (`IsOpen.eq_Ioo_sInf_sSup`), and
integrates by parts on `[a,b]` (`intervalIntegral.integral_mul_deriv_eq_deriv_mul`), where the
boundary term `[W W']ₐᵇ` vanishes because `W(a) = W(b) = 0`.
-/

open MeasureTheory Set Bornology InnerProductSpace
open scoped RealInnerProductSpace Laplacian
open GeneralizedDivergenceStandalone

namespace Laplace.GreenOneDim

/-! ### Bounded open connected subsets of `ℝ` are open intervals -/

/-! ### Green's identity with Dirichlet data on the line -/

end Laplace.GreenOneDim


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/MeanValueSmoothnessND.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# Continuous functions with the mean value property are smooth and harmonic

On the divergence-theorem model space `EN m = WithLp 2 (EM m × ℝ)` of `ℝ^{m+1}` (`0 < m`) we prove
that a *continuous* function `u` on an open set `Ω` satisfying the mean value property (on spheres,
or on balls) is `C^∞` and harmonic (`laplacian u = 0`, with `laplacian = div ∘ gradient` of
`GeneralizedDivergenceStandalone`).

The proof mollifies with the **radial kernel** `η_ε(y) = f(‖y‖²)`, `f` a one-dimensional
`ContDiffBump`: by polar integration (`MeanValueND.integral_ball_eq_polar`) and the spherical mean
value property, `(η_ε ⋆ u)(x) = u(x) ∫ η_ε` near every point, and the convolution is smooth by
Mathlib's `HasCompactSupport.contDiff_convolution_left`. Harmonicity then follows from
`MeanValueND.laplacian_eq_zero_of_mean_value`.

Main results:

* `MeanValueSmoothND.continuousOn_sphericalMean_of_continuousOn` — continuity in the radius of
  the spherical mean of a continuous function;
* `MeanValueSmoothND.sphere_mean_value_of_ball_mean_value` — the solid mean value property for all
  small radii implies the spherical one (differentiate `∫_{B_r} u = |B_r| u(x)` in `r`);
* `MeanValueSmoothND.radialKernel`, `MeanValueSmoothND.integral_radialKernel_mul_eq` — the radial
  kernel and the identity `∫_{B(x,ε)} η_ε(x − t) u(t) dt = u(x) ∫_{B(x,ε)} η_ε(x − t) dt`;
* `MeanValueSmoothND.contDiffOn_of_sphere_mean_value` — **smoothness**;
* `MeanValueSmoothND.harmonic_of_sphere_mean_value`, `MeanValueSmoothND.harmonic_of_ball_mean_value`
  — continuous functions with the mean value property are `C^∞` and harmonic;
* `MeanValueSmoothND.contDiffOn_of_harmonic_ref` — **interior regularity**: a `C²` harmonic function
  is `C^∞`.
-/

namespace GeneralizedDivergenceStandalone

namespace MeanValueSmoothND

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal Convolution ContDiff

variable {m : ℕ}

/-! ### Continuity of spherical means -/

/-- The one-dimensional bump with `f = 1` on `[-ε²/2, ε²/2]` and `f = 0` outside `(-ε², ε²)`.
Reference: `GeneralizedDivergenceStandalone.MeanValueSmoothND.radialBump` (`PDE/Basics/Laplace/MeanValueSmoothnessND.lean`). -/
noncomputable def radialBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : ℝ) :=
  ⟨ε ^ 2 / 2, ε ^ 2, by positivity, by nlinarith⟩

/-- The **radial kernel** `η_ε(y) = f(‖y‖²)`: smooth, nonnegative, radial, supported in
`closedBall 0 ε`, equal to `1` on `closedBall 0 (ε/2)`.
Reference: `GeneralizedDivergenceStandalone.MeanValueSmoothND.radialKernel` (`PDE/Basics/Laplace/MeanValueSmoothnessND.lean`). -/
noncomputable def radialKernel (ε : ℝ) (hε : 0 < ε) (y : EN m) : ℝ := radialBump ε hε (‖y‖ ^ 2)

/-! ### Smoothness and harmonicity -/

end MeanValueSmoothND

end GeneralizedDivergenceStandalone


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/HarmonicLineOneDimensional.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# Harmonic functions on the line `ℝ¹ = EN 0` and dimension-free mean value inputs

The mean value theory of the library (`MeanValueND`, `MeanValueSmoothND`, `HarmonicSeqND`,
`WeylL1loc`) is stated on the model space `EN m = ℝ^{m+1}` under the hypothesis `0 < m`
(`n ≥ 2`, polar coordinates and surface measure of spheres). This module supplies the missing
one-dimensional case `m = 0` of the two inputs needed for *distribution limits of harmonic
functions* (`HarmonicDistributionLimitND`), and packages dimension-free versions valid for every
`m`:

* on the line, a `C²` function with `Δw = 0` on an open set containing the ball `B(x, δ)` is
  affine there: `w t = w x + b (e t − e x)` with `e = lineEquiv : EN 0 ≃ₗᵢ[ℝ] ℝ`
  (`HarmonicLine.exists_affine_on_ball`; `Δw = W''` for the profile `W = w ∘ e⁻¹`);
* **mean value property with a radial weight** on the line:
  `∫ η_δ(x − t) w(t) dt = w(x) ∫ η_δ` (`HarmonicLine.integral_radialKernel_mul_of_harmonic_line`),
  because the affine part integrates to zero against the even kernel `η_δ`;
* **locally uniform limits of harmonic functions on the line are harmonic** (and `C^∞`):
  the limit is affine on every ball on which the approximants are affine, since the
  coefficients converge (`HarmonicLine.harmonic_of_tendstoLocallyUniformlyOn_line`);
* the dimension-free statements `HarmonicLine.integral_radialKernel_mul_of_harmonic_all` and
  `HarmonicLine.harmonic_of_tendstoLocallyUniformlyOn_all` (all `m`, by cases on `m`).
-/

namespace GeneralizedDivergenceStandalone

namespace HarmonicLine

open MeasureTheory Set Filter Topology
open scoped ContDiff
open Laplace.GreenOneDim

/-! ### Harmonic functions on the line are locally affine -/

/-! ### Mean value property with a radial weight on the line -/

end HarmonicLine

end GeneralizedDivergenceStandalone


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/SphericalMeanRadialSourceLine.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# Spherical means of solutions of `Δu = |x|^k`: the line `ℝ¹ = EN 0` and all dimensions

`Basics.Laplace.SphericalMeanRadialSource` computes the spherical mean of a `C²` solution of
`Δu = ‖x‖^k` on `EN m = ℝ^{m+1}` under `0 < m` (`n ≥ 2`, polar coordinates). This module supplies
the **one-dimensional case** `m = 0` and packages **dimension-free** statements valid for every
`m : ℕ` (every `n ≥ 1`), following the pattern of `HarmonicLineOneDimensional`.

On the line the sphere `∂B(0,r) = {r v, −r v}` (`v = lineVec` the unit vector) carries the
`0`-dimensional Euclidean Hausdorff measure `μHE[0] = μH[0]`, i.e. counting measure, so
`σ₀ = |∂B(0,1)| = 2` and `∫_{∂B(0,r)} u dσ = u(rv) + u(−rv)`. For a `C²` profile `F` with
`F'' = |s|^k` two applications of the fundamental theorem of calculus to `G(s) = F(s) + F(−s)`
(`G'(0) = 0`, `G'' = 2|s|^k`) give `F(r) + F(−r) = 2F(0) + 2 r^{k+2}/((k+1)(k+2))`, which is the
`m = 0` instance of the general formula `ψ(r) = σ (u(0) + r^{k+2}/((k+1+m)(k+2)))`.

Main declarations:
* line geometry/measure: `sphere_zero_line_eq`, `muHE_zero_sphere`, `sphereMeasure_line`,
  `integral_sphere_line`, `sphericalMean_line`;
* ODE: `add_neg_eq_of_deriv_deriv_eq_abs_rpow`;
* `sphericalMean_eq_of_laplacian_eq_norm_rpow_line`, `exists_mem_sphere_abs_sphericalMean_le_line`;
* dimension-free: `sphereMeasure_unit_pos_all`, `sphericalMean_eq_of_laplacian_eq_norm_rpow_all`,
  `exists_mem_sphere_abs_sphericalMean_le_all`, `integral_sphere_div_eq_of_laplacian_eq_norm_rpow_all`;
* growth obstruction: `not_forall_abs_le_of_exists_norm_eq_abs_le` (abstract),
  `not_forall_abs_le_of_laplacian_eq_norm_rpow_all` (bound `C(1 + |x|^β)`),
  `not_forall_abs_le_one_add_norm_rpow_of_laplacian_eq_norm_rpow_all` (bound `C(1 + |x|)^ε`),
  with the elementary bridge `one_add_rpow_le_two_rpow_mul`.
-/

namespace Laplace.RadialSourceND

open MeasureTheory Set Filter Topology
open GeneralizedDivergenceStandalone GeneralizedDivergenceStandalone.MeanValueND
open Laplace.GreenOneDim

/-! ### Spheres and their surface measure on the line `EN 0` -/

end Laplace.RadialSourceND


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/SuperharmonicMinimumPrincipleEuclidean.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# Minimum principles for superharmonic functions on `EuclideanSpace ℝ (Fin n)` via mean values

Blueprint topics: `pde_latex/PDE/Basics/Laplace/LaplaceMeanValue.tex` (sub/super-mean-value
inequality) and `pde_latex/PDE/Basics/Laplace/LaplaceMaximumPrinciple.tex` (weak and strong
maximum principles through the mean value property).

On `ℝⁿ = EuclideanSpace ℝ (Fin n)` with Mathlib's Laplacian `Δ`, for `C²` functions on an open set
`U`, this module records the mean-value route to the maximum/minimum principles (the route of
Evans §2.2.3 and of the UMD August 2010 qualifying exam, Problem 1):

* `ball_ae_eq_closedBall_euclidean`, `closedBall_average_eq_ball_average_euclidean`: the average
  over the closed ball `B̄(x,r)` equals the average over the open ball `B(x,r)` (the sphere is
  Lebesgue-null), every `n`;
* `superharmonic_closedBall_average_le_euclidean` / `subharmonic_le_closedBall_average_euclidean`:
  **the super/sub-mean-value inequality on closed balls** `u(x) ≥ (1/|B̄(x,r)|) ∫_{B̄(x,r)} u`
  (resp. `≤`) for every closed ball `B̄(x,r) ⊆ U`, `r > 0`;
* `subharmonic_local_submean_euclidean`, `neg_local_submean_of_superharmonic_euclidean`: the local
  sub-mean-value property consumed by the measure-theoretic `SubMean` machinery;
* `subharmonic_strong_maximum_principle_euclidean` /
  `superharmonic_strong_minimum_principle_euclidean`: **strong maximum/minimum principle** on an
  open connected set: an interior maximiser (minimiser) over `U` forces `u` to be constant
  (the set `{u = min}` is open by the mean-value rigidity and closed by continuity);
* `subharmonic_exists_frontier_isMaxOn_euclidean` /
  `superharmonic_exists_frontier_isMinOn_euclidean`: **weak maximum/minimum principle**, `n ≥ 1`,
  `U` bounded open nonempty, `u ∈ C(Ū) ∩ C²(U)`: the extremum over `Ū` is attained on `∂U`;
* `subharmonic_sSup_closure_eq_sSup_frontier_euclidean` /
  `superharmonic_sInf_closure_eq_sInf_frontier_euclidean`: the same as `max_Ū u = max_∂U u`,
  `min_Ū u = min_∂U u`.
-/

open MeasureTheory Set InnerProductSpace
open scoped Laplacian

namespace Laplace.MeanValueEuclidean

/-! ### Averages over open and closed balls agree -/

end Laplace.MeanValueEuclidean


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/HarmonicMeanValueStrongMaximumEuclidean.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# Mean value property and strong maximum principle for harmonic functions on
`EuclideanSpace ℝ (Fin n)`, every dimension `n ≥ 1`

Blueprint topics: `pde_latex/PDE/Basics/Laplace/LaplaceMeanValue.tex` (mean value property) and
`pde_latex/PDE/Basics/Laplace/LaplaceMaximumPrinciple.tex` (strong maximum principle through the
mean value property).

The textbook statements for `w ∈ C²(Ω)` harmonic (`Δw = 0`, Mathlib's Laplacian) on an open set
`Ω ⊆ ℝⁿ = EuclideanSpace ℝ (Fin n)`:

* **Mean value property**: for every closed ball `B̄(x,r) ⊆ Ω`, `r > 0`,
  `w(x) = (1/|∂B(x,r)|) ∫_{∂B(x,r)} w dS = (1/|B(x,r)|) ∫_{B(x,r)} w dy`, with `dS = μHE[n−1]` the
  `(n−1)`-dimensional Euclidean Hausdorff (surface) measure and `|∂B(x,r)| = μHE[n−1](∂B(x,r))`;
* **Strong maximum principle**: if `Ω` is connected and `w` attains its supremum or its infimum
  over `Ω` at a point of `Ω`, then `w` is constant on `Ω`;
* the **mean value property implies the strong maximum principle**: the same conclusion holds for
  every `v ∈ C(Ω)` that equals its solid average over every closed ball `B̄(x,r) ⊆ Ω`
  (`A = {v = M}` is relatively closed by continuity and open since `0 = ⨍_{B(x,r)} (M − v)` with
  `M − v ≥ 0` continuous forces `v ≡ M` on `B(x,r)`; connectedness gives `A = Ω`).

The library proves the spherical mean value property on the divergence-theorem model
`EN m = ℝᵐ × ℝ` of `ℝ^{m+1}` in every dimension (`MeanValueLine.mean_value_sphere_all_mathlib`),
and the solid one directly on `EuclideanSpace` (`MeanValueEuclidean.harmonic_eq_ball_average_euclidean`).
This module transports the spherical statement along the linear isometry `EuclideanModel.enEquiv m`
for spheres with **arbitrary centre** (the existing transport `setIntegral_sphere_enEquiv` is for
spheres centred at `0`) and bundles the textbook statements:

* `IsometryTransport.setIntegral_sphere_euclideanHausdorffMeasure_center`,
  `IsometryTransport.euclideanHausdorffMeasure_sphere_center` — surface integrals and surface
  measures of spheres `∂B(A x, r)` transport along a linear isometry equivalence `A`;
* `EuclideanModel.setIntegral_sphere_enEquiv_center`, `EuclideanModel.muHE_sphere_enEquiv_center` —
  the specialisation to `enEquiv m`;
* `MeanValueEuclidean.mean_value_sphere_succ_euclidean`, `MeanValueEuclidean.mean_value_sphere_euclidean`
  — **spherical mean value property** on `ℝ^{m+1}` (every `m`) and on `ℝⁿ`, `n ≥ 1`, with
  `σ = μHE[n − 1]`;
* `HarmonicEuclidean.mean_value_property` — both forms of the mean value property, `n ≥ 1`;
* `HarmonicEuclidean.strong_maximum_principle_of_mean_value`,
  `HarmonicEuclidean.strong_minimum_principle_of_mean_value`,
  `HarmonicEuclidean.exists_const_of_mean_value_of_isMaxOn_or_isMinOn` — the strong
  maximum/minimum principle for continuous functions with the solid mean value property on a
  connected open set (the textbook argument, via `SubMean.strong_maximum_principle_of_local_submean`);
* `HarmonicEuclidean.exists_const_of_isMaxOn_or_isMinOn` — the **strong maximum principle for
  harmonic functions** in the "supremum or infimum attained inside ⟹ constant" form, derived from
  the solid mean value property through the previous item.
-/

open MeasureTheory Set Metric InnerProductSpace
open scoped Laplacian

/-! ### Spheres with arbitrary centre transport along linear isometries -/

namespace IsometryTransport

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Surface integrals over spheres with arbitrary centre transport along linear isometries**:
`∫_{∂B(A x, r) ⊂ F} g dμHE[d] = ∫_{∂B(x, r) ⊂ E} g ∘ A dμHE[d]`.
Reference: `IsometryTransport.setIntegral_sphere_euclideanHausdorffMeasure_center` (`PDE/Basics/Laplace/HarmonicMeanValueStrongMaximumEuclidean.lean`). -/
theorem setIntegral_sphere_euclideanHausdorffMeasure_center (A : E ≃ₗᵢ[ℝ] F) (d : ℕ) (g : F → G)
    (x : E) (r : ℝ) :
    ∫ y in sphere (A x) r, g y ∂μHE[d] = ∫ z in sphere x r, g (A z) ∂μHE[d] := by
  rw [← setIntegral_image_euclideanHausdorffMeasure A d g, A.image_sphere]

end IsometryTransport

namespace GeneralizedDivergenceStandalone.EuclideanModel

variable {m : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Surface integrals over `∂B(x,r) ⊂ ℝ^{m+1}` transport along `enEquiv`** (arbitrary centre):
`∫_{∂B(x,r)} g dμHE[m] = ∫_{∂B(enEquiv⁻¹ x, r) ⊂ EN m} g ∘ enEquiv dμHE[m]`.
Reference: `GeneralizedDivergenceStandalone.EuclideanModel.setIntegral_sphere_enEquiv_center` (`PDE/Basics/Laplace/HarmonicMeanValueStrongMaximumEuclidean.lean`). -/
theorem setIntegral_sphere_enEquiv_center (g : EuclideanSpace ℝ (Fin (m + 1)) → G)
    (x : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ) :
    ∫ y in sphere x r, g y ∂μHE[m] =
      ∫ z in sphere ((enEquiv m).symm x) r, g (enEquiv m z) ∂μHE[m] := by
  have h := IsometryTransport.setIntegral_sphere_euclideanHausdorffMeasure_center (enEquiv m) m g
    ((enEquiv m).symm x) r
  rwa [(enEquiv m).apply_symm_apply] at h

end GeneralizedDivergenceStandalone.EuclideanModel

/-! ### The spherical mean value property on `EuclideanSpace ℝ (Fin n)` -/

/-! ### Textbook statements: mean value property and strong maximum principle -/



end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/SphericalMeanDerivativeAllDimensions.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# The derivative of the spherical mean and the strict maximum principle, all dimensions `n ≥ 1`

On the divergence-theorem model `EN m = WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)` of `ℝⁿ`,
`n = m + 1`, the library proves the **spherical-mean differentiation identity**

    d/dρ ( ρ^{1−n} ∫_{∂B(x,ρ)} φ dS ) = ρ^{1−n} ∫_{B(x,ρ)} Δφ dy,    i.e.
    ρ^{n−1} d/dρ ( ρ^{1−n} ∫_{∂B(x,ρ)} φ dS ) = ∫_{B(x,ρ)} Δφ dy,

for `φ ∈ C²` on a neighbourhood of `B̄(x,ρ)`, under `0 < m` (`n ≥ 2`,
`MeanValueND.hasDerivAt_sphericalMean` + `MeanValueND.deriv_sphericalMean_eq`), and derives from
it the strict sub-mean-value inequality for `Δu > 0` (`SubharmonicND.lt_sphericalMean_of_laplacian_pos`).

This module removes the dimension restriction. On the line `EN 0 = ℝ¹` the sphere
`∂B(x,ρ) = {x + ρv, x − ρv}` (`v = lineVec`) carries the counting measure `μHE[0]`, so the
(unnormalised) spherical mean is `ψ(ρ) = u(x + ρv) + u(x − ρv)`; its derivative
`u'(x + ρv)·v − u'(x − ρv)·v` equals `∫_{B(x,ρ)} Δu` by the fundamental theorem of calculus
(`Δu = W''` for the profile `W = u ∘ lineEquiv⁻¹`). Combining both cases gives dimension-free
statements (every `m : ℕ`, i.e. every `n ≥ 1`):

* `hasDerivAt_sphericalMean_all`, `hasDerivAt_sphere_integral_div_pow`,
  `pow_mul_deriv_sphere_integral_div_pow` — the differentiation identity (`HasDerivAt` form and the
  textbook form `r^{n−1} ∂_r(r^{1−n} ∫_{∂B(x,r)} φ dS) = ∫_{B(x,r)} Δφ`);
* `integral_ball_laplacian_pos`, `lt_sphericalMean_of_laplacian_pos_all` — for `Δu > 0`, the
  spherical mean is strictly increasing, hence `u(x₀) |∂B(0,1)| < ψ(r)`;
* `sphericalMean_le_of_forall_le`, `exists_lt_of_laplacian_pos` — a strictly subharmonic function
  has no interior maximum;
* `isMaxOn_mem_frontier_of_laplacian_pos`, `exists_frontier_isMaxOn_of_laplacian_pos`,
  `sSup_image_closure_eq_sSup_image_frontier_of_laplacian_pos` — the strict weak maximum
  principle `max_Ω̄ u = max_∂Ω u`, attained on `∂Ω` only;
* `false_of_laplacian_sq_pos_of_frontier_eq_zero` — no `u ∈ C²(Ω) ∩ C(Ω̄)` has `Δ(u²) > 0` in `Ω`
  and `u = 0` on `∂Ω`;
* finite surface measure / integrability on spheres in every dimension
  (`muHE_sphere_lt_top_all`, `integrableOn_sphere_of_continuousOn_all`, `sphereMeasure_pos_all`);
* `section MathlibLaplacian`: the same statements with Mathlib's `Δ`.
-/

open MeasureTheory Set Filter Topology
open GeneralizedDivergenceStandalone GeneralizedDivergenceStandalone.MeanValueND
open Laplace.GreenOneDim Laplace.RadialSourceND

namespace Laplace.SphericalMeanND

/-! ### The line `EN 0`: two-point spheres -/

/-! ### Surface measure of spheres, every dimension -/

variable {m : ℕ}

/-! ### Strictly subharmonic functions: strict sub-mean-value inequality, no interior maximum -/

end Laplace.SphericalMeanND


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/HarmonicIffMeanValueEuclidean.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# Harmonic ⇔ mean value property for `C²` functions on `EuclideanSpace ℝ (Fin n)`, `n ≥ 1`

Blueprint topic: `pde_latex/PDE/Basics/Laplace/LaplaceMeanValue.tex`.

For `Ω ⊆ ℝⁿ` open and `u ∈ C²(Ω)` (Mathlib's Laplacian `Δ`), the following are equivalent:

* `Δu = 0` in `Ω`;
* **spherical mean value property**: `u(x) = (1/|∂B(x,r)|) ∫_{∂B(x,r)} u dσ` for every closed ball
  `B̄(x,r) ⊆ Ω`, `r > 0` (`σ = μHE[n−1]`);
* **solid mean value property**: `u(x) = (1/|B(x,r)|) ∫_{B(x,r)} u dy` for every such ball.

The direction "harmonic ⇒ mean value property" is `Laplace.HarmonicEuclidean.mean_value_property`.
This module supplies the **converse** in every dimension `n ≥ 1`, following the classical route
(the one the library already uses for `n ≥ 2`): if `Δu(x₀) ≠ 0`, say `Δu(x₀) > 0`, then `Δu > 0`
on a small ball by continuity, so the spherical mean `ψ(r) = ∫_{∂B(0,1)} u(x₀ + rω) dσ` is strictly
increasing there (`ψ'(r) = r^{1−n} ∫_{B(x₀,r)} Δu > 0`, the divergence theorem) and cannot equal
`ψ(0) = u(x₀) |∂B(0,1)|`, contradicting the mean value property; the case `Δu(x₀) < 0` is the same
for `−u`. The solid form is reduced to the spherical one by polar coordinates
(`∫_{B(x,s)} u = ∫₀^s ∫_{∂B(x,ρ)} u dσ dρ`: differentiating `∫_{B(x,s)} u = |B(x,s)| u(x)` in `s`
gives `∫_{∂B(x,r)} u dσ = |∂B(x,r)| u(x)`).

The analysis is carried out on the divergence-theorem model `EN m = ℝᵐ × ℝ` of `ℝ^{m+1}` for
**every** `m` (the library's spherical-mean calculus of `SphericalMeanDerivativeAllDimensions`
covers `m = 0`; the polar formula and the surface/volume relation on the line are supplied here),
and transported to `EuclideanSpace ℝ (Fin (m+1))` along the linear isometry `enEquiv m`.

Main declarations:

* `GeneralizedDivergenceStandalone.MeanValueConverseAll.laplacian_eq_zero_of_sphere_mean_value_all`
  (and `_mathlib`): the spherical converse on `EN m`, every `m`;
* `GeneralizedDivergenceStandalone.MeanValueConverseAll.integral_ball_eq_polar_all`,
  `volume_ball_eq_sphereMeasure_all`, `sphere_mean_value_of_ball_mean_value_all`,
  `laplacian_eq_zero_of_ball_mean_value_all_mathlib`: polar coordinates and the solid converse on
  `EN m`, every `m`;
* `GeneralizedDivergenceStandalone.EuclideanModel.setIntegral_ball_enEquiv_center`,
  `volume_ball_enEquiv_center`: ball integrals/volumes with arbitrary centre transport along
  `enEquiv`;
* `Laplace.HarmonicEuclidean.laplacian_eq_zero_of_sphere_mean_value`,
  `Laplace.HarmonicEuclidean.laplacian_eq_zero_of_ball_mean_value`: the converses on `ℝⁿ`, `n ≥ 1`;
* `Laplace.HarmonicEuclidean.harmonic_iff_sphere_mean_value`,
  `Laplace.HarmonicEuclidean.harmonic_iff_ball_mean_value`,
  `Laplace.HarmonicEuclidean.harmonic_iff_mean_value`: the textbook equivalences.
-/

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped Laplacian

/-! ### The converse mean value theorem on the model `EN m`, every `m` -/

namespace GeneralizedDivergenceStandalone

namespace MeanValueConverseAll

open MeanValueND Laplace.SphericalMeanND Laplace.GreenOneDim Laplace.RadialSourceND

variable {m : ℕ}

/-! ### Polar coordinates on the line and in every dimension -/

end MeanValueConverseAll

/-! ### Balls with arbitrary centre transport along `enEquiv` -/

namespace EuclideanModel

variable {m : ℕ}

end EuclideanModel

end GeneralizedDivergenceStandalone

/-! ### The converse mean value theorem on `EuclideanSpace ℝ (Fin n)` -/

namespace Laplace.HarmonicEuclidean

open GeneralizedDivergenceStandalone GeneralizedDivergenceStandalone.EuclideanModel GeneralizedDivergenceStandalone.MeanValueConverseAll

section Succ

variable {m : ℕ}

end Succ

end Laplace.HarmonicEuclidean


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/HarmonicL2DoublingND.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# `L²` doubling for harmonic functions: `∫_{B_{2r}} u² ≥ 2ⁿ ∫_{B_r} u²`

Blueprint topic: `pde_latex/PDE/Basics/Laplace/LaplaceMeanValueProperty.tex` (consequences of the
mean value property / monotonicity of spherical means for subharmonic functions).

For `u ∈ C²(B_{2r})` harmonic with `u² ∈ L¹(B_{2r})` (in particular for `u ∈ H¹(B_{2r})`) one has
the **doubling inequality**

    ∫_{B_{2r}} u² dx ≥ 2ⁿ ∫_{B_r} u² dx,   i.e.   ∫_{B_{2r}} u² ≥ (1 + C(n)) ∫_{B_r} u²

with the explicit constant `C(n) = 2ⁿ − 1`. The route is the mean-value one: `u²` is subharmonic
(`Δ(u²) = 2|∇u|² ≥ 0`), so its spherical mean `ψ(ρ) = ∫_{∂B(0,1)} u²(x₀ + ρω) dσ` is nondecreasing
(`ψ'(ρ) = ρ^{1−n} ∫_{B_ρ} Δ(u²) ≥ 0`); polar coordinates give
`∫_{B_{2s}} u² = ∫₀^{2s} ρ^{n−1} ψ(ρ) dρ = 2ⁿ ∫₀^{s} t^{n−1} ψ(2t) dt ≥ 2ⁿ ∫₀^{s} t^{n−1} ψ(t) dt
= 2ⁿ ∫_{B_s} u²` for `0 < s < r`, and `s ↑ r` (monotone convergence, using `u² ∈ L¹(B_{2r})`)
gives the inequality on `B_r` itself.

Everything is proved on the divergence-theorem model `EN m = ℝᵐ × ℝ` of `ℝ^{m+1}` for **every** `m`
(the line `m = 0` included, through the all-dimension spherical-mean calculus of
`SphericalMeanDerivativeAllDimensions`) and transported to `EuclideanSpace ℝ (Fin n)`, `n ≥ 1`,
along `enEquiv`.

Main declarations:

* `GeneralizedDivergenceStandalone.HarmonicDoubling.sphericalMean_mono_of_subharmonic_all`:
  monotonicity of the spherical mean of a subharmonic `C²` function, every dimension;
* `GeneralizedDivergenceStandalone.HarmonicDoubling.integral_ball_eq_integral_sphericalMean_all`:
  polar coordinates `∫_{B(x₀,R)} v = ∫₀^R ρ^m ψ(ρ) dρ`, every dimension;
* `GeneralizedDivergenceStandalone.HarmonicDoubling.integral_ball_two_mul_ge_of_subharmonic`
  (and `_lt`): `2^{m+1} ∫_{B(x₀,r)} v ≤ ∫_{B(x₀,2r)} v` for `v ∈ C²(B(x₀,2r))` subharmonic with
  `v ∈ L¹(B(x₀,2r))`;
* `GeneralizedDivergenceStandalone.HarmonicDoubling.integral_sq_ball_two_mul_ge_of_harmonic`
  (and `_mathlib`): the doubling inequality for `u²`, `u` harmonic, on `EN m`;
* `Laplace.HarmonicEuclidean.integral_sq_ball_two_mul_ge`: the doubling inequality
  `2ⁿ ∫_{B_r} u² ≤ ∫_{B_{2r}} u²` on `EuclideanSpace ℝ (Fin n)`, `n ≥ 1`, with Mathlib's `Δ`.
-/

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped Laplacian

namespace GeneralizedDivergenceStandalone

namespace HarmonicDoubling

open MeanValueND Laplace.SphericalMeanND MeanValueConverseAll SubharmonicND

variable {m : ℕ}

/-! ### Monotone spherical means of subharmonic functions, every dimension -/

end HarmonicDoubling

end GeneralizedDivergenceStandalone

/-! ### The doubling inequality on `EuclideanSpace ℝ (Fin n)` -/



end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/RepresentationFormulaND.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# The fundamental solution and Green's representation formula in `ℝⁿ`, `n ≥ 3`

On the divergence-theorem model space `EN m = ℝᵐ × ℝ` (Euclidean `ℝⁿ`, `n = m + 1`, here
`m ≥ 2`, i.e. `n ≥ 3`) we study the fundamental solution of the Laplacian

  `Φ(x) = 1 / ((n − 2) σₙ ‖x‖^(n−2))`,  `σₙ = |∂B(0,1)| = sphereMeasure 0 1`,

normalised so that `∫_{∂B(0,r)} ∂_ν Φ dS = −1` for every `r > 0` (i.e. `−ΔΦ = δ₀`).

Main results (`laplacian = div ∘ gradient` is the Laplacian of
`GeneralizedDivergenceStandalone`, equal to Mathlib's `Δ`):

* `hasGradientAt_Phi_sub`, `gradient_Phi_sub`: `∇ₓ Φ(x − x₀) = −(x − x₀) / (σₙ ‖x − x₀‖ⁿ)`;
* `laplacian_Phi_sub_eq_zero`: `Δₓ Φ(x − x₀) = 0` for `x ≠ x₀`;
* `contDiffOn_Phi_sub`: `Φ(· − x₀) ∈ C^∞(ℝⁿ ∖ {x₀})`;
* `flux_Phi_sub`: `∫_{∂B(x₀,r)} ⟪∇Φ(x − x₀), ν⟫ dS = −1`;
* `integrableOn_Phi_sub_mul`: `Φ(· − x₀) · f` is integrable on `B(x₀,R)` for `f` continuous on
  the closed ball (local integrability of the kernel);
* `green_representation_ball` (**Green's representation formula on a ball**): for `u ∈ C²`
  near `B̄(x₀,R)`,
  `u(x₀) = ∫_{∂B(x₀,R)} (Φ(x−x₀) ∂_ν u − u ∂_ν Φ(x−x₀)) dS − ∫_{B(x₀,R)} Φ(x−x₀) Δu(x) dx`;
* `representation_of_hasCompactSupport`: for `u ∈ C²_c(ℝⁿ)`,
  `u(x₀) = −∫ Φ(x − x₀) Δu(x) dx`;
* `green_representation` (**Green's representation formula on a bounded `C¹` domain** `Ω`, via
  the divergence-theorem framework of `GeneralizedDivergence.lean`): for `x ∈ Ω`,
  `u(x) = ∫_{∂Ω} Φ(y−x) ∂_ν u dS − ∫_{∂Ω} u ∂_ν Φ(y−x) dS − ∫_Ω Φ(y−x) Δu(y) dy`;
* `hasFDerivAt_integral_Phi_smul_sub`, `gradient_integral_Phi_smul_sub`,
  `laplacian_newtonianPotential`, `neg_laplacian_newtonianPotential`: differentiation under the
  integral sign for the Newtonian potential `u = Φ ∗ f`, `f ∈ C²_c(ℝⁿ)`, and **Poisson's equation**
  `−Δ(Φ ∗ f) = f` (Evans, Thm 2.2.1).

## Route

The representation formula is proved without excising a small ball: writing
`ψ(ρ) = ∫_{S(0,1)} u(x₀ + ρω) dσ(ω)` (the unnormalised spherical mean, `ψ(0) = σₙ u(x₀)`) and
`D(ρ) = ψ'(ρ) = ρ^{-m} ∫_{B(x₀,ρ)} Δu`, polar coordinates turn `∫_{B_R} Φ(x−x₀) Δu` into
`(1/((m−1)σₙ)) ∫₀ᴿ ρ S(ρ) dρ` with `S(ρ) = ∫_{S(0,1)} Δu(x₀ + ρω) dσ(ω)`, and the identity
`ρ S(ρ) = (ρ D(ρ) + (m−1) ψ(ρ))'` on `(0,R)` plus the fundamental theorem of calculus on `[0,R]`
evaluates this integral as `R D(R) + (m−1)(ψ(R) − σₙ u(x₀))`; the boundary terms are then
matched through Gauss' theorem on the ball.
-/

namespace Laplace.RepresentationND

open MeasureTheory Set Filter Topology
open GeneralizedDivergenceStandalone GeneralizedDivergenceStandalone.MeanValueND GeneralizedDivergenceStandalone.SubharmonicND
open scoped RealInnerProductSpace ENNReal

variable {m : ℕ}

/-! ### The fundamental solution -/

/-- Fréchet derivative of the norm away from the origin: `D‖·‖(x) = ⟪x, ·⟫ / ‖x‖`.
Reference: `Laplace.RepresentationND.hasFDerivAt_norm_of_ne_zero` (`PDE/Basics/Laplace/RepresentationFormulaND.lean`). -/
lemma hasFDerivAt_norm_of_ne_zero {x : EN m} (hx : x ≠ 0) :
    HasFDerivAt (fun x' : EN m => ‖x'‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun x' : EN m => Real.sqrt (‖x'‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖x‖ ^ 2))) • ((2 : ℕ) • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have hfun : (fun x' : EN m => Real.sqrt (‖x'‖ ^ 2)) = fun x' : EN m => ‖x'‖ :=
    funext fun x' => by rw [Real.sqrt_sq (norm_nonneg x')]
  rw [hfun] at hsq
  apply hsq.congr_fderiv
  rw [Real.sqrt_sq (norm_nonneg x)]
  ext v
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [ContinuousLinearMap.smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  field_simp

/-- Radial chain rule about `x₀` (gradient form): if `f : ℝ → ℝ` has derivative `f'` at
`r = ‖x − x₀‖` and `x ≠ x₀`, then `x' ↦ f ‖x' − x₀‖` has gradient `(f' / ‖x − x₀‖) • (x − x₀)`
at `x`.
Reference: `Laplace.RepresentationND.hasGradientAt_comp_norm_sub` (`PDE/Basics/Laplace/RepresentationFormulaND.lean`). -/
lemma hasGradientAt_comp_norm_sub {x₀ x : EN m} (hx : x ≠ x₀) {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' ‖x - x₀‖) :
    HasGradientAt (fun x' : EN m => f ‖x' - x₀‖) ((f' / ‖x - x₀‖) • (x - x₀)) x := by
  have hx' : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
  have h1 : HasFDerivAt (fun y : EN m => y - x₀) (ContinuousLinearMap.id ℝ (EN m)) x :=
    (hasFDerivAt_id x).sub_const x₀
  have h2 := (hasFDerivAt_norm_of_ne_zero hx').comp x h1
  have h := hf.comp_hasFDerivAt x h2
  rw [hasGradientAt_iff_hasFDerivAt]
  apply h.congr_fderiv
  ext v
  simp [InnerProductSpace.toDual_apply_apply, smul_smul, div_eq_mul_inv, mul_comm]

/-! ### Gradient, harmonicity and smoothness of `Φ(· − x₀)` -/

/-! ### The flux normalisation -/

/-! ### Two integration tools -/

/-! ### Green's representation formula on a ball -/

/-! ### Compactly supported functions -/

/-! ### Green's representation formula on a bounded `C¹` domain -/

/-! ### The Newtonian potential `Φ ∗ f` solves `−Δu = f` -/

end Laplace.RepresentationND


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/RadialLaplacianEN.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# Radial functions on `EN m`: Laplacian formula and the planar logarithm

This module proves the radial Laplacian formula on the divergence-theorem model space
`EN m = WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)` (Euclidean `ℝⁿ`, `n = m + 1`):

* `RadialEN.laplacian_comp_norm_sub`: `Δ[f(‖· − x₀‖)](x) = f''(ρ) + m f'(ρ)/ρ`, `ρ = ‖x − x₀‖ ≠ 0`
  (here `m = n − 1`);

and specialises it to the planar logarithm `x ↦ log ‖x − x₀‖` on `EN 1 = ℝ²`:

* `RadialEN.gradient_log_norm_sub`, `RadialEN.norm_gradient_log_norm_sub`:
  `∇ log‖x − x₀‖ = (x − x₀)/‖x − x₀‖²`, `‖∇ log‖x − x₀‖‖ = 1/‖x − x₀‖` (any `m`);
* `RadialEN.laplacian_log_norm_sub`: `Δ log‖x − x₀‖ = 0` for `x ≠ x₀` in `EN 1`;
* `RadialEN.contDiffOn_log_norm_sub`: `log‖· − x₀‖` is `C^∞` off `x₀`.
-/

namespace GeneralizedDivergenceStandalone

namespace RadialEN

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open Laplace.RepresentationND (hasGradientAt_comp_norm_sub)

variable {m : ℕ}

end RadialEN

end GeneralizedDivergenceStandalone


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/SubharmonicMaximumPrincipleEuclidean.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# Subharmonic functions on `EuclideanSpace ℝ (Fin n)`: mean-value inequality and weak maximum
principle in the textbook spellings

Blueprint topics: `pde_latex/PDE/Basics/Laplace/LaplaceMeanValue.tex` (sub-mean-value
inequality) and `pde_latex/PDE/Basics/Laplace/LaplaceMaximumPrinciple.tex` (weak maximum
principle).

Textbook problems define *subharmonic* by `−Δu ≤ 0` and state the two basic facts about `C²`
subharmonic functions on an open set `Ω ⊆ ℝⁿ`:

* the **ball mean-value inequality** `u(x) ≤ |B(x,r)|⁻¹ ∫_{B(x,r)} u` for every `B(x,r) ⋐ Ω`,
  proved through the spherical means `M(ρ)`, `M'(ρ) = (nα(n)ρ^{n−1})⁻¹ ∫_{B(x,ρ)} Δu ≥ 0`, and
  polar integration (library: `MeanValueEuclidean.subharmonic_le_ball_average_euclidean`);
* the **weak maximum principle** `max_{Ω̄} u = max_{∂Ω} u` for `Ω` bounded and `u ∈ C(Ω̄)`,
  proved through the perturbation `u_ε = u + ε|x|²`, `Δu_ε ≥ 2nε > 0`, which has no interior
  maximum (library: `Laplace.weak_max_principle_subharmonic_mathlib`).

This module records both in the spellings used by such problem statements:

* `subharmonic_of_neg_laplacian_nonpos`: `−Δu ≤ 0` on `Ω` gives `0 ≤ Δu` on `Ω`;
* `exists_isGreatest_image_pair_of_subset`: a point of `t ⊆ s` maximising `f` over `s` yields
  one value `M` with `IsGreatest (f '' s) M` and `IsGreatest (f '' t) M` — the content of
  "`max_s f = max_t f`" without any bare `sSup`;
* `subharmonic_le_inv_volume_mul_integral_ball`: the mean-value inequality as
  `u x ≤ (volume (ball x r)).toReal⁻¹ * ∫ y in ball x r, u y`, every dimension `n`;
* `subharmonic_exists_frontier_max_of_neg_laplacian_nonpos`: for `n ≥ 1`, `Ω` bounded open
  nonempty, `u ∈ C(Ω̄) ∩ C²(Ω)`, `−Δu ≤ 0`: a boundary point maximises `u` over `Ω̄`
  (perturbation route);
* `subharmonic_exists_isGreatest_closure_frontier_ref`: the same as equality of the two maxima.
-/

open MeasureTheory Set InnerProductSpace
open scoped Laplacian

namespace Laplace.SubharmonicEuclidean

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}

end Laplace.SubharmonicEuclidean


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/SubharmonicOpenBallEuclidean.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# Sub-mean-value inequality on open balls `B(x,r) ⊆ Ω` (Euclidean model, every dimension)

The library's ball mean-value inequality for `C²` subharmonic functions
(`Laplace.SubharmonicEuclidean.subharmonic_le_inv_volume_mul_integral_ball`) requires the closed
ball `B̄(x,r) ⊆ Ω`. Qualifying-exam statements often ask for "every ball `B(x,r) ⊂ U`" and settle
the case where only the open ball lies in `U` by a limiting argument: the inequality holds at every
radius `r' < r`, and both the volume `|B(x,r')|` and the integral `∫_{B(x,r')} u` converge as
`r' ↑ r` (continuity of `u` on `B̄(x,r)`). This file carries out that limit on
`ℝⁿ = EuclideanSpace ℝ (Fin n)`, Mathlib's Laplacian `Δ`, every dimension `n`.

* `Laplace.SubharmonicEuclidean.ball_eq_iUnion_ball_sub_div`: `B(x,r) = ⋃ₖ B(x, r − r/(k+1))`.
* `Laplace.SubharmonicEuclidean.tendsto_volume_ball_sub_div`,
  `tendsto_setIntegral_ball_sub_div`: convergence of the volumes and of the integrals along the
  exhausting radii.
* `Laplace.SubharmonicEuclidean.subharmonic_le_ball_average_of_ball_subset_euclidean`: the
  sub-mean-value inequality `u(x) ≤ (1/|B(x,r)|) ∫_{B(x,r)} u` for `B(x,r) ⊆ Ω`, `u ∈ C²(Ω)`,
  `−Δu ≤ 0` on `Ω`, `u` continuous on `B̄(x,r)`.
-/

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped Laplacian

namespace Laplace.SubharmonicEuclidean

variable {n : ℕ}

end Laplace.SubharmonicEuclidean


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/SubharmonicSphereMeanAllDimensions.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# The sub-mean-value inequality on spheres for subharmonic functions, every dimension `n ≥ 1`

Blueprint topic: `pde_latex/PDE/Basics/Laplace/LaplaceMeanValue.tex` (mean value properties and
subharmonic functions).

On the divergence-theorem model `EN m = WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)` of `ℝⁿ`,
`n = m + 1`, the library proves the sub-mean-value inequality

    u(x₀) ≤ (1/|∂B(x₀,r)|) ∫_{∂B(x₀,r)} u dS      (u ∈ C², Δu ≥ 0)

under `0 < m` (`n ≥ 2`, `MeanValueND.subharmonic_le_sphere_average_ref`). This module removes the
dimension restriction, following the classical route: the (unnormalised) spherical mean
`ψ(ρ) = ∫_{∂B(0,1)} u(x₀ + ρω) dσ(ω)` satisfies `ψ'(ρ) = ρ^{−m} ∫_{B(x₀,ρ)} Δu ≥ 0`
(differentiation under the integral sign + divergence theorem; on the line `m = 0` the
fundamental theorem of calculus), so `ψ` is nondecreasing on `[0, R]`
(`HarmonicDoubling.sphericalMean_mono_of_subharmonic_all`); its value at `0` is
`u(x₀) |∂B(0,1)|` (`MeanValueND.sphericalMean_zero`, the limit `ψ(ρ) → ψ(0)` as `ρ ↓ 0` being
continuity of `ψ` on `[0, R]`), and `∫_{∂B(x₀,R)} u dS = R^m ψ(R)`, `|∂B(x₀,R)| = R^m |∂B(0,1)|`.

Main declarations (namespace `GeneralizedDivergenceStandalone.SubharmonicSphereMeanAll`):

* `subharmonic_le_sphere_average_all`: `u x₀ ≤ (1 / |∂B(x₀,r)|) ∫_{∂B(x₀,r)} u dS` for
  `u ∈ C²(O)`, `Δu ≥ 0` on `O ⊇ B̄(x₀,R)`, `0 < r ≤ R`, every `m`;
* `subharmonic_le_sphere_setAverage_all`: the same with Mathlib's set average
  `⨍ y in ∂B(x₀,r), u y ∂μHE[m]`;
* `setAverage_sphere_eq`: `⨍_{∂B(x₀,r)} u dS = (1 / |∂B(x₀,r)|) ∫_{∂B(x₀,r)} u dS`;
* `subharmonic_le_sphere_average_univ`, `subharmonic_le_sphere_setAverage_univ`: the global
  statements for `u ∈ C²(ℝⁿ)` with `Δu ≥ 0` on `ℝⁿ`, every `x₀` and `R > 0`;
* `section MathlibLaplacian`: the same statements with Mathlib's Laplacian `Δ`.
-/

open MeasureTheory Set Filter Topology
open GeneralizedDivergenceStandalone GeneralizedDivergenceStandalone.MeanValueND
open Laplace.SphericalMeanND Laplace.RadialSourceND

namespace GeneralizedDivergenceStandalone

namespace SubharmonicSphereMeanAll

variable {m : ℕ}

section MathlibLaplacian

open InnerProductSpace
open scoped Laplacian

end MathlibLaplacian

end SubharmonicSphereMeanAll

end GeneralizedDivergenceStandalone


end Library

end

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped Laplacian

namespace Laplace.SphericalMeanND

open GeneralizedDivergenceStandalone GeneralizedDivergenceStandalone.MeanValueND

end Laplace.SphericalMeanND

end

end Library

namespace Library

section
open MeasureTheory Filter Topology

namespace GeneralizedDivergenceStandalone

namespace MeanValueND

variable {m : ℕ}

end MeanValueND

end GeneralizedDivergenceStandalone


/-!
### Polar coordinates and the solid-to-spherical mean value property in every dimension
-/

namespace GeneralizedDivergenceStandalone.MeanValueConverseAll

open MeasureTheory Set
open Metric MeanValueND Laplace.GreenOneDim Laplace.RadialSourceND Laplace.SphericalMeanND

variable {m : ℕ}

end GeneralizedDivergenceStandalone.MeanValueConverseAll

end

end Library

namespace Library

namespace Laplace

section ConeIntegrand

open MeasureTheory Metric Set Filter Topology Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

end ConeIntegrand

end Laplace

end Library
