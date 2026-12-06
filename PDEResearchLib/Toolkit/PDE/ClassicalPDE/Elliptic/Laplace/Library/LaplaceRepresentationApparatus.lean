import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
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
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Basic
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.HilbertSpaces
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.Calculus.Library.SmoothCutoff
import PDEResearchLib.Toolkit.Calculus.Library.UniformLimits
import PDEResearchLib.Toolkit.FunctionSpaces.Holder.Library.HolderSpaces
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheoremApparatus
import PDEResearchLib.Toolkit.Calculus.GraphHausdorffMeasure.Library.HypersurfaceIntegration
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.MeanValueApparatus

/-! ## L55: Internal apparatus of the Laplace-equation results: harmonic regularity, logarithmic and Newtonian potentials, Green representation formulas -/

/-!
# Internal apparatus: harmonic regularity and representation formulas

Reference proofs behind L49/L50, ported from `PDE/Basics/Laplace/*` (`HarmonicRegularityEuclidean`,
`GradientSquaredSubharmonic`, `LogPotential2D`, `LogDistributionalLaplacian2D`,
`NewtonianPotentialEuclidean`, `NegLaplacianFundamentalSolutionND`,
`GreenRepresentationDirichletND`, `GreenRepresentationNeumannND`,
`PoissonRepresentationBallEuclidean`): interior smoothness of `C²` harmonic functions, the
subharmonicity of `‖∇u‖²`, the distributional identities `ΔΦ = δ` for the logarithmic and Newtonian
kernels, and Green's representation formula on bounded `C¹` domains of `EN m`.
-/

section

/-! Ported from reference `PDE/Basics/Laplace/HarmonicRegularityEuclidean.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# Interior regularity of harmonic functions on `EuclideanSpace ℝ (Fin n)`, every dimension

The library's interior regularity theorem for harmonic functions
(`MeanValueSmoothND.contDiffOn_of_harmonic_ref`: `u ∈ C²(O)`, `Δu = 0` ⇒ `u ∈ C^∞(O)`) lives on the
divergence-theorem model `EN m = WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)` of `ℝ^{m+1}` and needs
`0 < m` (`n ≥ 2`). This module

* supplies the one-dimensional case `m = 0` (`HarmonicLine.contDiffOn_of_harmonic_line`: harmonic
  functions on the line are locally affine, `HarmonicLine.exists_affine_on_ball`), hence the
  dimension-free statement `HarmonicLine.contDiffOn_of_harmonic_all` on `EN m` for every `m`;
* transports it to the standard model `E n = EuclideanSpace ℝ (Fin n)` with Mathlib's Laplacian
  `Δ`, for **every** `n` (`Laplace.HarmonicEuclidean.contDiffOn_of_harmonic_ref`; `n = 0` is the
  one-point space, `n = m + 1` goes through the isometry `EuclideanModel.enEquiv m`);
* records that directional derivatives of harmonic functions are harmonic, with Mathlib's `Δ`
  (`Laplace.HarmonicEuclidean.laplacian_fderiv_eq_zero`, from the commutation
  `Laplace.laplacian_fderiv_apply`), and that `∂_w u ∈ C^k` for `u ∈ C^{k+1}`
  (`Laplace.contDiffOn_fderiv_apply_of_isOpen`, any normed space);
* proves the **gradient rigidity theorem** for harmonic functions
  (`Laplace.HarmonicEuclidean.gradient_eq_of_norm_gradient_le`): if `u` is harmonic on a connected
  open set `Ω ⊆ ℝⁿ`, `|∇u| ≤ M` on `Ω` and `|∇u(x₀)| = M` at some `x₀ ∈ Ω`, then `∇u ≡ ∇u(x₀)` on
  `Ω` — the directional derivative `v = ⟪∇u, e⟫`, `e = ∇u(x₀)`, is harmonic, `v ≤ M² = v(x₀)`
  (Cauchy–Schwarz), so `v ≡ M²` by the strong maximum principle
  (`Elliptic.strong_max_principle_harmonic_euclidean`), and `|∇u − e|² = |∇u|² + M² − 2v ≤ 0`;
  consequently `u(x) = ⟪e, x⟫ + c` with `‖e‖ = M`
  (`Laplace.HarmonicEuclidean.exists_affine_of_norm_gradient_le`).
-/

open Set Filter Topology InnerProductSpace
open scoped ContDiff Laplacian RealInnerProductSpace

namespace GeneralizedDivergenceStandalone.HarmonicLine

open Laplace.GreenOneDim

end GeneralizedDivergenceStandalone.HarmonicLine

namespace Laplace

namespace HarmonicEuclidean

open GeneralizedDivergenceStandalone Heat

end HarmonicEuclidean

end Laplace

end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/GradientSquaredSubharmonic.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# `|∇u|²` is subharmonic for harmonic `u` (Euclidean model, every dimension)

Blueprint topics: `pde_latex/PDE/Basics/Laplace/LaplaceRegularity.tex` (interior regularity of
harmonic functions) and the Bochner identity of `BochnerIdentityND`.

On `ℝⁿ = EuclideanSpace ℝ (Fin n)` with Mathlib's Laplacian `Δ` and gradient `∇`:

* `Laplace.contDiffOn_norm_sq_gradient_of_isOpen`: on an open set, `u ∈ C^{m+1}` ⇒ `|∇u|² ∈ C^m`
  (any complete real inner product space);
* `Laplace.Bochner.laplacian_norm_sq_gradient_at` — **local Bochner identity**: for `u` of class
  `C³` near `x`,
  `Δ(|∇u|²)(x) = 2 |D²u(x)|² + 2 ⟪∇u(x), ∇(Δu)(x)⟫`
  (`|D²u|² = Σᵢⱼ (∂ᵢ∂ⱼu)²` is `Laplace.Bochner.hessFrobSq`); this is the pointwise version of
  `Laplace.Bochner.laplacian_half_norm_sq_gradient`, which assumes `u ∈ C³(ℝⁿ)` globally;
* `Laplace.HarmonicEuclidean.gradient_laplacian_eq_zero`: `∇(Δu) = 0` on an open set where `Δu = 0`;
* `Laplace.HarmonicEuclidean.laplacian_norm_sq_gradient_of_harmonic`: for `u ∈ C²(Ω)` harmonic on
  the open set `Ω`, `Δ(|∇u|²) = 2 |D²u|²` on `Ω` — interior regularity
  (`Laplace.HarmonicEuclidean.contDiffOn_of_harmonic_ref`, `C²` harmonic ⇒ `C^∞`) supplies the `C³`
  regularity needed by the Bochner identity;
* `Laplace.HarmonicEuclidean.laplacian_norm_sq_gradient_nonneg_of_harmonic`,
  `Laplace.HarmonicEuclidean.neg_laplacian_norm_sq_gradient_nonpos_of_harmonic`:
  `Δ|∇u|² ≥ 0`, i.e. `−Δ|∇u|² ≤ 0` on `Ω` (**`|∇u|²` is subharmonic**);
* `Laplace.HarmonicEuclidean.contDiffOn_norm_sq_gradient_of_harmonic`: `|∇u|² ∈ C^∞(Ω)`.

The `EN m = ℝᵐ × ℝ` (divergence-theorem model, `n = m + 1 ≥ 2`) counterparts are
`GeneralizedDivergenceStandalone.SubharmonicND.laplacian_norm_sq_gradient(_nonneg)`
(`SubharmonicMeanValueND`); the present module covers every dimension on the standard model.
-/

open InnerProductSpace Filter Topology Heat
open scoped RealInnerProductSpace Laplacian ContDiff

namespace Laplace

namespace Bochner

variable {n : ℕ}

end Bochner

namespace HarmonicEuclidean

variable {n : ℕ}

end HarmonicEuclidean

/-! ### Pointwise regularity of `|∇u|²` and the Hessian Frobenius norm in coordinates -/

end Laplace

end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/LogPotential2D.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# The logarithmic potential in the plane: `−Δ(Φ ∗ f) = f`

On the divergence-theorem model of the plane `EN 1 = ℝ¹ × ℝ ≅ ℝ²` we study the fundamental
solution of the Laplacian

  `Φ(x) = −(1/(2π)) log ‖x‖`

and prove, **without distributions**, that the logarithmic potential `u = Φ ∗ f` of
`f ∈ C_c^∞(ℝ²)` solves Poisson's equation `−Δu = f`.

Main declarations (`laplacian = div ∘ gradient` is the Laplacian of
`GeneralizedDivergenceStandalone`, equal to Mathlib's `Δ`; `circ = |∂B(0,1)| = 2π`):

* `circ_eq_two_pi`: the length of the unit circle in `EN 1` is `2π`;
* `logKernel`, `logKernel_eq`: `Φ(x) = −(1/circ) log ‖x‖ = −(1/(2π)) log ‖x‖`;
* `integrableOn_logKernel_ball`, `locallyIntegrable_logKernel`: `Φ ∈ L¹_loc(ℝ²)` (polar
  coordinates: `∫_{B_R} |log ‖x‖| dx = 2π ∫_0^R ρ |log ρ| dρ < ∞`);
* `hasDerivAt_integral_ball`: `d/dρ ∫_{B(x₀,ρ)} h = ∫_{∂B(x₀,ρ)} h dS` for `h ∈ C¹`;
* `integral_logKernel_sub_mul_laplacian` (**the key identity**): for `g ∈ C_c^∞(ℝ²)`,
  `∫ Φ(y − x₀) Δg(y) dy = −g(x₀)`. Route: polar coordinates around `x₀` turn the left side
  into `∫_0^R Φ̃(ρ) E'(ρ) dρ`, `Φ̃(ρ) = −(1/2π) log ρ`, `E(ρ) = ∫_{B(x₀,ρ)} Δg = ρ ψ'(ρ)` with
  `ψ` the spherical mean of `g` (`ψ(0) = 2π g(x₀)`), and the fundamental theorem of calculus
  for `G(ρ) = Φ̃(ρ) E(ρ) + (1/2π) ψ(ρ)` (continuous on `[0, R]` since `E(ρ) = O(ρ²)`, with
  `G' = Φ̃ E'` on `(0, R)`) evaluates it as `G(R) − G(0) = −g(x₀)`;
* `laplacian_logPotential`, `neg_laplacian_logPotential`: `−Δ(Φ ∗ f) = f` for
  `f ∈ C_c^∞(ℝ²)`, via `ReflectionND.laplacian_convolution` (`Δ(Φ ∗ f) = Φ ∗ Δf`);
* `integrable_logPotential_integrand`, `contDiff_logPotential`: for `f ∈ C_c^∞(ℝ²)` the integrand
  `y ↦ Φ(x − y) f(y)` is integrable for every `x` (so `u(x)` is a genuine Lebesgue integral) and
  `u = Φ ∗ f` is `C^∞` (so `Δu` is a genuine classical Laplacian).

The same statements on the standard model `EuclideanSpace ℝ (Fin 2)` with Mathlib's `Δ` are in
`Basics.Laplace.LogPotential2DEuclidean`.
-/

namespace GeneralizedDivergenceStandalone

namespace LogPotential2D

open MeasureTheory Set Filter Topology InnerProductSpace
open GeneralizedDivergenceStandalone.MeanValueND
open scoped RealInnerProductSpace ENNReal ContDiff Convolution

/-! ### The circumference of the unit circle -/

/-! ### The logarithmic kernel -/

/-! ### Local integrability -/

end LogPotential2D

end GeneralizedDivergenceStandalone

end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/NewtonianPotentialWeakFormND.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# The Newtonian potential `∫ f(y) |x − y|^{2−n} dy` of smooth compactly supported data

On `EN m = ℝⁿ`, `n = m + 1 ≥ 3`, and for `f ∈ C²_c(ℝⁿ)` we consider the unnormalized Newtonian
potential

  `rieszPotential f x = ∫ f(y) |x − y|^{2−n} dy = (n − 2) σₙ (Φ ∗ f)(x)`,

`Φ` the fundamental solution of `−Δ` (`Laplace.RepresentationND.Phi`), `σₙ = |∂B(0,1)|`. We prove

* `contDiff_newtonianPotential`, `contDiff_rieszPotential`: `Φ ∗ f ∈ C^k` for `f ∈ C^k_c`
  (Mathlib's `HasCompactSupport.contDiff_convolution_right`, `Φ` being locally integrable);
* `laplacian_rieszPotential`: `−Δ (rieszPotential f) = (n − 2) σₙ f`;
* `integral_inner_gradient_rieszPotential`: the **weak form of Poisson's equation** — for every
  `ψ ∈ C²_c(Ω)`, `∫_Ω ∇u · ∇ψ = (n − 2) σₙ ∫_Ω f ψ` (Green's first identity on a large ball).
-/

namespace Laplace.NewtonianWeakFormND

open MeasureTheory Set Filter Topology InnerProductSpace
open GeneralizedDivergenceStandalone GeneralizedDivergenceStandalone.MeanValueND Laplace.RepresentationND
open scoped RealInnerProductSpace ENNReal Convolution

variable {m : ℕ}

end Laplace.NewtonianWeakFormND

end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/GreenRepresentationDirichletND.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# Green's representation of the Dirichlet problem for Poisson's equation (`ℝⁿ`, `n ≥ 2`)

On the divergence-theorem model space `EN m = ℝᵐ × ℝ` (Euclidean `ℝⁿ`, `n = m + 1 ≥ 2`) let `Ω` be
a bounded open set with `C¹` boundary and outward unit normal `ν`, and let `G(x,·)` be the Dirichlet
Green function of `Ω` with pole `x ∈ Ω` in the convention `Δ_y G(x,·) = δ_x`, `G(x,·) = 0` on
`∂Ω`:

  `G(x,y) = h_x(y) − Φ(y − x)`  (`y ≠ x`),

where `Φ = fundamentalSolutionEN m` is the fundamental solution of `−Δ`
(`−(1/2π) log ‖z‖` in the plane, `1/((n−2) σₙ ‖z‖^{n−2})` for `n ≥ 3`) and the **corrector** `h_x`
is `C²` on a neighbourhood of `Ω̄`, harmonic in `Ω`, with `h_x = Φ(· − x)` on `∂Ω`. The main result
is **Green's representation formula** for the Dirichlet problem `Δu = f` in `Ω`, `u = g` on `∂Ω`
(`u ∈ C²` near `Ω̄`):

  `u(x) = ∫_{∂Ω} ∂_ν G(x,y) g(y) dS_y + ∫_Ω G(x,y) f(y) dy`,  `∂_ν G(x,y) = ⟪∇_y G(x,y), ν(y)⟫`

(`green_representation_dirichlet`, all dimensions `n ≥ 2` at once).

Route (the classical one): Green's second identity for `(u, h_x)` on `Ω`, combined with the
representation formula `u(x) = ∫_{∂Ω} (Φ ∂_ν u − u ∂_ν Φ) dS − ∫_Ω Φ Δu` for the kernel `Φ(· − x)`;
the two boundary integrals are merged into `∫_{∂Ω} ⟪∇_y G, ν⟫ g dS` using the continuity of `ν` on
`∂Ω` (`continuousOn_of_isOutwardNormal`) and the finiteness of the surface measure.

Main declarations:

* `fundamentalSolutionEN`, `fundamentalSolutionEN_one`, `fundamentalSolutionEN_of_two_le` — the
  dimension-uniform fundamental solution of `−Δ` on `EN m`;
* `integrableOn_frontier_of_continuousOn_frontier`, `integrableOn_frontier_inner_normal_mul` —
  integrability on `∂Ω` of functions continuous on `∂Ω` (in particular of `⟪F, ν⟫ g`);
* `integrableOn_mul_of_continuousOn` — `K f ∈ L¹(Ω)` for `K ∈ L¹(Ω)`, `f` continuous near `Ω̄`;
* `green_representation_of_kernel` — Green's representation formula on a bounded `C¹` domain for an
  arbitrary kernel `K` which is `C²` and harmonic off the pole, locally integrable, and satisfies
  the representation formula on small balls (the cut-off argument of
  `Laplace.RepresentationND.green_representation`, made kernel-independent);
* `contDiffOn_logKernel_sub`, `laplacian_logKernel_sub`, `inner_gradient_logKernel_sub_normal`,
  `green_representation_ball_two_dim`, `green_representation_two_dim` — the planar (`n = 2`)
  representation formula for the logarithmic kernel, on balls and on bounded `C¹` domains;
* `green_representation_dirichlet_of_kernel` — the Dirichlet representation for a general kernel
  with corrector;
* `green_representation_dirichlet` — the Dirichlet Green representation of the solution of
  Poisson's equation in every dimension `n ≥ 2`.

`laplacian = div ∘ gradient` is the Laplacian of `GeneralizedDivergenceStandalone` (equal to
Mathlib's `Δ`), and `μHE[m]` restricted to `∂Ω` is the surface measure.
-/

namespace Laplace.GreenDirichletND

open MeasureTheory Set Filter Topology
open GeneralizedDivergenceStandalone GeneralizedDivergenceStandalone.MeanValueND GeneralizedDivergenceStandalone.LogPotential2D GeneralizedDivergenceStandalone.RadialEN GeneralizedDivergenceStandalone.SubharmonicND Laplace.RepresentationND
open scoped RealInnerProductSpace ENNReal

variable {m : ℕ}

/-! ### The fundamental solution of `−Δ` in every dimension `n ≥ 2` -/

/-! ### Integrability on the boundary and in the domain -/

/-! ### Green's representation formula for a general kernel -/

/-! ### The Dirichlet Green representation for a general kernel -/

/-! ### Green's representation of the Dirichlet problem in every dimension `n ≥ 2` -/

end Laplace.GreenDirichletND

end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/GreenRepresentationNeumannND.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# Neumann Green functions of `−Δ` and Green's representation of the Neumann problem (`ℝⁿ`, `n ≥ 2`)

On the divergence-theorem model space `EN m = ℝᵐ × ℝ` (Euclidean `ℝⁿ`, `n = m + 1 ≥ 2`) let `Ω` be
a bounded open set with `C¹` boundary and outward unit normal `ν`, and let
`Φ = Laplace.GreenDirichletND.fundamentalSolutionEN m` be the fundamental solution of `−Δ`
(`−(1/2π) log ‖z‖` in the plane, `1/((n−2) σₙ ‖z‖^{n−2})` for `n ≥ 3`).

A **Neumann Green function** of `−Δ` on `Ω` with pole `x ∈ Ω` and constant `C` is, in the classical
corrector form,

  `G(·,x) = Φ(· − x) − φ`  off the pole,

where the **corrector** `φ` is `C²` on an open neighbourhood `O` of `Ω̄` with `−Δφ = −C` in `Ω`
(so that `−Δ G(·,x) = δ_x + C` in `Ω`: the singular part `−ΔΦ(· − x) = δ_x` is carried by the
fundamental solution, the regular part by `φ`), and `−∂_ν G(·,x) = 0` on `∂Ω`.

Main results:
* `contDiffOn_fundamentalSolutionEN_sub`, `laplacian_fundamentalSolutionEN_sub`,
  `integrableOn_fundamentalSolutionEN_sub_ball`, `integrableOn_fundamentalSolutionEN_sub_of_isBounded`,
  `green_representation_EN` — the dimension-uniform (`n ≥ 2`) regularity, harmonicity, local
  integrability and Green representation formula
  `u(x) = ∫_{∂Ω} Φ ∂_ν u − ∫_{∂Ω} u ∂_ν Φ − ∫_Ω Φ Δu` of the kernel `Φ(· − x)`;
* `flux_fundamentalSolutionEN_sub` — **Gauss' flux theorem** `∫_{∂Ω} ∂_ν Φ(· − x) dS = −1` for
  `x ∈ Ω` (the representation of `u ≡ 1`);
* `const_mul_volume_eq_neg_one_of_kernel`, `const_eq_neg_inv_volume_of_kernel`,
  `neumann_green_const` — **the constant is forced**: integrating `−Δ_x G = δ_x + C` over `Ω` with
  the homogeneous Neumann condition gives `0 = 1 + C |Ω|`, i.e. `C = −1/|Ω|`, `|Ω| = ∫_Ω 1`;
* `green_representation_neumann_of_kernel`, `green_representation_neumann`,
  `green_representation_neumann_mean` — **Green's representation of the Neumann problem**
  `−Δu = f` in `Ω`, `−∂_ν u = g` on `∂Ω`:
  `u(x) = ∫_Ω G(y,x) f(y) dy − ∫_{∂Ω} G(y,x) g(y) dS_y − C ∫_Ω u = ∫_Ω G f − ∫_{∂Ω} G g + ū`,
  `ū = (1/|Ω|) ∫_Ω u` (Green's second identity for `(u, φ)` combined with the representation
  formula for the kernel `Φ(· − x)`, i.e. the punctured-domain Green identity of the textbooks);
* `neg_laplacian_eq_of_eqOn_greenFun`, `integral_mul_neg_laplacian_eq_of_greenFun` — the two
  faces of `−Δ_x G = δ_x + C`: pointwise `−Δ G(·,x) = C` off the pole, and the distributional
  identity `∫_Ω G(·,x) (−Δq) = q(x) + C ∫_Ω q` for every `C²` test function `q` supported in `Ω`.

`laplacian = div ∘ gradient` is the Laplacian of `GeneralizedDivergenceStandalone` (equal to
Mathlib's `Δ`), and `μHE[m]` restricted to `∂Ω` is the surface measure.
-/

namespace Laplace.GreenNeumannND

open MeasureTheory Set Filter Topology
open GeneralizedDivergenceStandalone GeneralizedDivergenceStandalone.MeanValueND GeneralizedDivergenceStandalone.LogPotential2D Laplace.RepresentationND Laplace.GreenDirichletND
open scoped RealInnerProductSpace

variable {m : ℕ}

/-! ### The fundamental solution of `−Δ` in every dimension `n ≥ 2` -/

end Laplace.GreenNeumannND

end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/LogDistributionalLaplacian2D.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# The distributional Laplacian of `(1/2π) log ‖x‖` in two dimensions

The two-dimensional fundamental solution: for every test function `φ ∈ C²_c(ℝ²)`,

  `∫_{ℝ²} (1/2π) log ‖x‖ · Δφ(x) dx = φ(0)`,

i.e. `Δ((1/2π) log ‖x‖) = δ₀` in the sense of distributions.

## Route (mollified kernel)

We regularise `log ‖x‖² = 2 log ‖x‖` to the smooth family `ψ_a(x) = log(‖x‖² + a²)`,
`a > 0`. Its Laplacian is the explicit peak family

  `Δψ_a(x) = 4a² / (‖x‖² + a²)² = 4π · a⁻² p(a⁻¹ x)`,  `p(u) = (1/π)(1 + ‖u‖²)⁻²`,

with `∫_{ℝ²} p = 1` (`peak_integral`). Green's identity on `ℝ²`
(`GreenPairingND.integral_mul_laplacian_eq`) gives `∫ ψ_a Δφ = ∫ Δψ_a φ`, the peak-function
 theorem (`tendsto_integral_comp_smul_smul_of_integrable`) gives `∫ Δψ_a φ → 4π φ(0)`, and
dominated convergence (domination `|log(‖x‖² + a²)| ≤ |log ‖x‖²| + log(R² + 1)` on the
support, with `log ‖x‖` locally integrable in `ℝ²`) gives `∫ ψ_a Δφ → ∫ log ‖x‖² Δφ`.

## Main declarations

* `Laplace.Log2D.mollifiedLog`, `laplacian_mollifiedLog` — the regularised kernel and its
  Laplacian;
* `Laplace.Log2D.peak_integral` — `∫_{ℝ²} (1 + ‖u‖²)⁻² du = π`;
* `Laplace.Log2D.integrableOn_abs_log_norm_sq_ball` — local integrability of `log ‖x‖²`;
* `Laplace.Log2D.mollifiedLog_concentration` — `∫ Δψ_a φ → 4π φ(0)`;
* `Laplace.Log2D.dist_laplacian_log_norm_sq` — `∫ log ‖x‖² Δφ = 4π φ(0)`;
* `Laplace.Log2D.dist_laplacian_fundamentalSolution_two` — `∫ (1/2π) log ‖x‖ Δφ = φ(0)`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff

/-- The Euclidean plane `EuclideanSpace ℝ (Fin 2)` (= `Heat.E 2`). -/
local notation "E2" => Heat.E 2

namespace Laplace.Log2D

open Heat Laplace.GreenPairingND

/-! ## The mollified kernel and its derivatives -/

/-! ## The peak profile `p(u) = (1/π)(1 + ‖u‖²)⁻²` -/

/-! ## Local integrability of `log ‖x‖²` -/

/-! ## Concentration and the main theorem -/

end Laplace.Log2D

end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/NewtonianPotentialEuclidean.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# Poisson's equation for the Newtonian potential on `EuclideanSpace ℝ (Fin n)`, `n ≥ 3`

The Newtonian potential `u = Φ ∗ f` of `f ∈ C²_c(ℝⁿ)` with the (Evans-normalised) fundamental
solution

  `Φ(x) = 1 / (n (n − 2) α(n) ‖x‖^(n−2))`,  `α(n) = vol(B(0,1))`,

solves `−Δu = f` pointwise (Evans, Theorem 2.2.1). The analytic work is done on the
divergence-theorem model `EN m = ℝ^{m+1}` in `RepresentationFormulaND`
(`Laplace.RepresentationND.neg_laplacian_newtonianPotential`, where the kernel is written
`1/((n−2) σₙ ‖x‖^(n−2))` with `σₙ = |∂B(0,1)|`); this module transports the result to
`EuclideanSpace ℝ (Fin n)` along the linear isometry `enEquiv m`, using `n α(n) = σₙ`
(`MeanValueND.volume_ball_eq_sphereMeasure`) to match the two normalisations.

Main declarations (namespace `Laplace.NewtonianEuclidean`):

* `Phi n x = 1 / (n (n−2) unitBallVolume n ‖x‖^(n−2))`, `Phi_eq_neg_fundamentalSolution`
  (`Φ = −Φ_Choksi` for `n ≥ 3`);
* `volume_ball_enEquiv`, `unitBallVolume_succ`: the unit-ball volume agrees in the two models;
* `Phi_enEquiv`: `Φ(enEquiv w) = Laplace.RepresentationND.Phi m w` (`n = m + 1`);
* `newtonianPotential n f x = ∫ Φ(x − y) f(y) dy`, `newtonianPotential_comp_enEquiv`;
* `neg_laplacian_newtonianPotential`: `−Δ(Φ ∗ f) = f` for `f ∈ C²_c(ℝⁿ)`, `n ≥ 3`, with
  Mathlib's Laplacian `Δ`; `neg_laplacian_newtonianPotential_smooth` for `f ∈ C^∞_c`.
-/

namespace Laplace.NewtonianEuclidean

open MeasureTheory Set InnerProductSpace
open GeneralizedDivergenceStandalone GeneralizedDivergenceStandalone.EuclideanModel
open scoped Laplacian ContDiff

variable {n m : ℕ}

end Laplace.NewtonianEuclidean

end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/NegLaplacianFundamentalSolutionND.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# The fundamental solution of `−Δ` on `ℝᵈ` in every dimension, as a distribution

For the operator `−Δ` the classical fundamental solution is

  `E₁(x) = −|x|/2` (`d = 1`),  `E₂(x) = −(1/2π) log ‖x‖` (`d = 2`),
  `E_d(x) = ‖x‖^{2−d} / (d (d−2) ω_d)` (`d ≥ 3`, `ω_d = |B₁(0)|`),

and `−ΔE_d = δ₀` in `𝓓'(ℝᵈ)`, i.e. `∫ E_d · (−Δφ) = φ(0)` for every test function `φ`.  This module
collects these identities with Mathlib's Laplacian `Δ` on `EuclideanSpace ℝ (Fin d)` (on `ℝ` for
`d = 1`), together with the local integrability of each `E_d`:

* `d = 1` (`Laplace.NegLaplacianFundamental.integral_abs_mul_deriv_deriv_ref`,
  `integral_negHalfAbs_mul_neg_deriv_deriv`): integration by parts on the two half-lines
  (`HasCompactSupport.integral_Iic_deriv_eq`, `HasCompactSupport.integral_Ioi_deriv_eq` applied
  to `x φ'`), exactly the source computation `½ ∫ |x| φ'' = φ(0)`;
* `d = 2` (`integral_negLog_mul_neg_laplacian`, `locallyIntegrable_negLog`): the sign-flipped
  `ΔΦ₂ = δ₀` of `LogDistributionalLaplacian2D`;
* `d ≥ 3` (`integral_Phi_sub_mul_laplacian`, `integral_Phi_mul_neg_laplacian`,
  `locallyIntegrable_Phi`, `Phi_eq_rpow`): the representation formula
  `u(x₀) = −∫ Φ(x − x₀) Δu` of `RepresentationFormulaND` (proved on the divergence-theorem model
  `EN m`) transported to `EuclideanSpace ℝ (Fin (m+1))` along the linear isometry `enEquiv m`,
  for Evans' kernel `Phi n x = 1/(n (n−2) ω_n ‖x‖^(n−2))` of `NewtonianPotentialEuclidean`.
-/

namespace Laplace.NegLaplacianFundamental

open MeasureTheory Set InnerProductSpace
open GeneralizedDivergenceStandalone GeneralizedDivergenceStandalone.EuclideanModel
open Laplace.NewtonianEuclidean
open scoped Laplacian ContDiff

/-! ### Dimension one: `E₁(x) = −|x|/2` -/

section OneDim

variable {φ : ℝ → ℝ}

end OneDim

/-! ### Dimension two: `E₂(x) = −(1/2π) log ‖x‖` -/

/-! ### Dimension `n ≥ 3`: Evans' kernel `Phi n x = 1/(n (n−2) ω_n ‖x‖^(n−2))` -/

section HighDim

variable {n m : ℕ}

end HighDim

end Laplace.NegLaplacianFundamental

end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/PoissonRepresentationBallEuclidean.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# Poisson's representation formula on the ball in `ℝⁿ = EuclideanSpace ℝ (Fin n)`, `n ≥ 3`

Blueprint topic: `pde_latex/PDE/Basics/Laplace/` (Poisson's formula for the ball).

The library proves Poisson's integral formula for `u ∈ C²(B(0,r)) ∩ C(B̄(0,r))` harmonic in the
ball on the divergence-theorem model `EN m = ℝᵐ × ℝ` of `ℝ^{m+1}`, `m ≥ 2`
(`Laplace.GreensFunctionBallND.poisson_representation_of_continuousOn`), with the kernel
`(r² − |x|²)/(σ_{m+1} r |x − y|^{m+1})`, `σ_{m+1} = |∂B(0,1)| = sphereMeasure 0 1`. This module
transports it to the standard model `EuclideanSpace ℝ (Fin (m + 1))` with Mathlib's Laplacian `Δ`
and the surface measure `μHE[m]` on `∂B(0,r)`, in the textbook normalisation
`1/(n α(n) r)` with `α(n) = |B(0,1)|` the volume of the unit ball (Evans, §2.2.4):

* `sphereMeasure_unit_eq_succ_mul_volume_unitBall` — `σ_{m+1} = (m+1) α(m+1)`;
* `poisson_representation_succ` — **Poisson's formula**
  `u(x) = (1/(n α(n) r)) ∫_{∂B(0,r)} (r² − |x|²)/|x − y|ⁿ u(y) dσ(y)`, `n = m + 1 ≥ 3`;
* `mean_value_sphere_succ` — its value at the centre, the spherical mean value formula
  `u(0) = (1/(n α(n) r^{n−1})) ∫_{∂B(0,r)} u dσ`.
-/

open MeasureTheory Set InnerProductSpace
open scoped Laplacian

namespace Laplace.PoissonBallEuclidean

open GeneralizedDivergenceStandalone GeneralizedDivergenceStandalone.EuclideanModel GeneralizedDivergenceStandalone.MeanValueND

variable {m : ℕ}

end Laplace.PoissonBallEuclidean

end Library

end

/-!
### The Bochner identity on `ℝⁿ`

With the coordinate vocabulary `Laplace.Bochner.partialDeriv u j` (`∂ⱼu`) and
`Laplace.Bochner.hessFrobSq` (`|D²u|² = Σᵢⱼ (∂ᵢ∂ⱼu)²`) of L53:

* `Laplace.Bochner.laplacian_half_norm_sq_gradient` — `Δ(½|∇u|²)(x) = |D²u(x)|² + ⟪∇u(x), ∇(Δu)(x)⟫`
  for `u` of class `C³` at `x` (half of `laplacian_norm_sq_gradient_at`);
* `Laplace.Bochner.fderiv_half_norm_sq_gradient` — `D(½|∇u|²)(x)[v] = Σⱼ ∂ⱼu(x) ⟪∇(∂ⱼu)(x), v⟫`
  for `u` of class `C²` at `x`;
* `Laplace.Bochner.abs_sum_mul_inner_le` — `|Σⱼ vⱼ ⟪∇(∂ⱼu)(x), v⟫| ≤ √|D²u(x)|² ‖v‖²`.

Reference: `PDE/Basics/Laplace/BochnerIdentityND.lean`.
-/

section

open InnerProductSpace Filter Topology
open scoped RealInnerProductSpace Laplacian

namespace Library

namespace Laplace

namespace Bochner

variable {n : ℕ}

end Bochner

end Laplace

end Library

end
