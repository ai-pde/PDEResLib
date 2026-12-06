import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic
import Mathlib.Topology.Basic
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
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
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.FinCases
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.CompletePartialOrder
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.HilbertSpaces
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.Calculus.Library.SmoothCutoff
import PDEResearchLib.Toolkit.Calculus.Library.UniformLimits
import PDEResearchLib.Toolkit.FunctionSpaces.Holder.Library.HolderSpaces
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheoremApparatus
import PDEResearchLib.Toolkit.Calculus.GraphHausdorffMeasure.Library.HypersurfaceIntegration
import PDEResearchLib.Toolkit.Calculus.CompactParametricIntegral.Library.CompactParametricIntegral

/-! ## L53: Internal apparatus of the Laplace-equation results: coordinate Laplacian calculus, the radial fundamental-solution kernel, elementary maximum principles -/

/-!
# Internal apparatus: coordinate Laplacian calculus and elementary maximum principles

Reference proofs behind L49/L50, ported from `PDE/Basics/Heat/HeatKernelND.lean`,
`PDE/Basics/Heat/HeatMaximumPrincipleND.lean`, `PDE/Basics/LaplacianBridge.lean`,
`PDE/Background/FunctionalAnalysis/TestFunctionPairingND.lean`,
`PDE/Equations/Parabolic/MaximumPrinciples/ComparisonLaplacian.lean` and `PDE/Basics/Laplace/*`
(Laplacian product/chain/coordinate rules, Bochner identity, commutation of `Δ` with derivatives,
Green pairing with test functions, the kernel `fundamentalSolution_ref`, weak and frontier maximum
principles). The coordinate Laplacian `Heat.laplacian` on `Heat.E n = EuclideanSpace ℝ (Fin n)`
and the Laplacian `GeneralizedDivergenceStandalone.laplacian` of L51 are identified with Mathlib's
`Δ` by `Basics.laplacian_eq_mathlib` and `Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib`.
-/

section

/-! Ported from reference `PDE/Background/FunctionalAnalysis/TestFunctionPairingND.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library

/-!
# Pairing with Test Functions on an Open Set (`n` dimensions)

Integration by parts against smooth compactly supported test functions supported in an open
set `U` of a finite-dimensional real vector space, formulated with *directional derivatives*
`fun x => fderiv ℝ φ x v`.  This is the analytic backbone of weak (distributional) solution
concepts: no boundary terms appear because the test function vanishes near `∂U`, and the
"coefficient" function only needs regularity on `U`.

## Main declarations

* `tsupport_dirDeriv_subset`, `hasCompactSupport_dirDeriv`, `contDiff_dirDeriv`,
  `contDiffOn_dirDeriv_of_isOpen` — bookkeeping for directional derivatives.
* `continuous_mul_of_continuousOn_of_tsupport_subset`,
  `integrable_mul_of_continuousOn_of_tsupport_subset` — a product `g · h` with `g` merely
  continuous on `U` and `h` compactly supported in `U` is continuous / integrable on the whole
  space.
* `integral_mul_dirDeriv_eq_neg`, `setIntegral_mul_dirDeriv_eq_neg` — first-order IBP
  `∫ g ∂_vφ = −∫ (∂_v g) φ` for `g ∈ C¹(U)` (over the whole space / over `U`).
* `integral_mul_dirDeriv2_eq` — second-order IBP `∫ g ∂_v∂_vφ = ∫ (∂_v∂_v g) φ` for `g ∈ C²(U)`.
* `fderiv_dirDeriv_eq`, `dirDeriv2_comm` — mixed directional derivatives of a `C²` function
  commute (Schwarz/Clairaut, from Mathlib's `isSymmSndFDerivAt`).
* `hasLineDerivAt_zero_of_forall_eq`, `integral_mul_dirDeriv_eq_zero_of_hasLineDerivAt_zero` —
  a function constant along the direction `v` pairs to zero with `∂_vφ` (the mechanism behind
  "travelling waves are weak solutions").
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Background.FunctionalAnalysis.TestFunctionPairingND

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Directional derivatives: supports and regularity -/

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

end Background.FunctionalAnalysis.TestFunctionPairingND


end Library

end

section

/-! Ported from reference `PDE/Basics/Heat/HeatKernelND.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library

open MeasureTheory Filter InnerProductSpace Measure Set
open scoped Topology ENNReal Interval

namespace Heat

/-- Reference: `Heat.E` (`PDE/Basics/Heat/HeatKernelND.lean`). -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable (α t : ℝ)

/-- Reference: `Heat.div_field` (`PDE/Basics/Heat/HeatKernelND.lean`). -/
noncomputable def div_field {n : ℕ} (F : E n → E n) (x : E n) : ℝ :=
  LinearMap.trace ℝ (E n) (fderiv ℝ F x)

/-- Reference: `Heat.laplacian` (`PDE/Basics/Heat/HeatKernelND.lean`). -/
noncomputable def laplacian {n : ℕ} (u : E n → ℝ) (x : E n) : ℝ :=
  div_field (gradient u) x

section Derivatives

/-- Reference: `Heat.hasFDerivAt_norm_sq` (`PDE/Basics/Heat/HeatKernelND.lean`). -/
lemma hasFDerivAt_norm_sq {n : ℕ} (x : E n) :
    HasFDerivAt (fun x' : E n => ‖x'‖^2) ((2 : ℝ) • innerSL ℝ x) x := by
  rw [show (fun x' : E n => ‖x'‖^2) = fun x' => ⟪x', x'⟫_ℝ from funext fun x' => (real_inner_self_eq_norm_sq x').symm]
  apply HasFDerivAt.congr_fderiv (HasFDerivAt.inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x) (hasFDerivAt_id (𝕜 := ℝ) x))
  ext v
  simp [real_inner_comm v x]
  ring

end Derivatives

end Heat


end Library

end

section

/-! Ported from reference `PDE/Basics/Heat/HeatMaximumPrincipleND.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library


open MeasureTheory Filter InnerProductSpace Measure Set
open scoped Topology ENNReal Interval

namespace Heat

variable (n : ℕ) (l T α : ℝ)
variable (hl : 0 < l) (hT : 0 < T) (hα : 0 < α)

/-- Reference: `Heat.differentiableAt_gradient_of_contDiffAt` (`PDE/Basics/Heat/HeatMaximumPrincipleND.lean`). -/
lemma differentiableAt_gradient_of_contDiffAt (f : E n → ℝ) (x : E n) (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (gradient f) x :=
  ((LinearIsometryEquiv.contDiff _).contDiffAt.comp x (ContDiffAt.fderiv (f := fun _ y ↦ f y) (g := fun p ↦ p) (hf.comp (x, x) contDiffAt_snd) contDiffAt_id (by norm_num) : ContDiffAt ℝ 1 _ x)).differentiableAt (by norm_num)

/-- Reference: `Heat.gradient_add_eventually` (`PDE/Basics/Heat/HeatMaximumPrincipleND.lean`). -/
lemma gradient_add_eventually {f g : E n → ℝ} {x : E n}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    (fun y => gradient (fun z => f z + g z) y) =ᶠ[𝓝 x] (fun y => gradient f y + gradient g y) := by
  filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hyf hyg
  unfold gradient
  erw [fderiv_add (hyf.differentiableAt (by norm_num)) (hyg.differentiableAt (by norm_num)), map_add]

/-- Reference: `Heat.laplacian_add` (`PDE/Basics/Heat/HeatMaximumPrincipleND.lean`). -/
lemma laplacian_add (f g : E n → ℝ) (x : E n)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laplacian (fun y => f y + g y) x = laplacian f x + laplacian g x := by
  unfold laplacian div_field
  erw [EventuallyEq.fderiv_eq (gradient_add_eventually n hf hg),
    fderiv_add (differentiableAt_gradient_of_contDiffAt n f x hf) (differentiableAt_gradient_of_contDiffAt n g x hg),
    map_add]


end Heat

end Library

end

section

namespace Library

open Set Filter Topology

end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/FundamentalSolutionND.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# The fundamental solution of the Laplacian in dimension `N`

Dimension-parametric fundamental solution `Φ_N` of the Laplacian on
`E N = EuclideanSpace ℝ (Fin N)` (Choksi, Definition 8.5.1), with the log
branch for `N = 2` and the power branch `-1 / (N (N-2) ω_N ‖x‖^(N-2))` for
`N ≥ 3`, where `ω_N` is the Lebesgue volume of the unit ball in `E N`.

The Laplacian is the `N`-dimensional `Heat.laplacian` of
`PDE/Basics/Heat/HeatKernelND.lean` (trace of the Fréchet derivative of the
gradient field). At `N = 3` the definition recovers the existing 3D
fundamental solution `fundamental_sol_3d`.

Blueprint: `blueprint/src/chapters/PDE_Basics_Laplace_FundamentalSolutionND.tex`.
-/

open MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff

open Heat

namespace Laplace

/-- `ω_N`: the Lebesgue volume of the unit ball `B(0,1) ⊆ E N`.
So `unitBallVolume 2 = π` and `unitBallVolume 3 = 4π/3`.
Reference: `Laplace.unitBallVolume` (`PDE/Basics/Laplace/FundamentalSolutionND.lean`). -/
noncomputable def unitBallVolume (N : ℕ) : ℝ :=
  (volume (Metric.ball (0 : E N) 1)).toReal

end Laplace


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/LaplacianChainRule.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# Chain rule for the Laplacian

`Δ(φ ∘ u) = φ''(u) |∇u|² + φ'(u) Δu` for `φ ∈ C²(ℝ)` and `u ∈ C²`. In particular, if `u` is harmonic
and `φ` is convex, then `φ ∘ u` is subharmonic.
-/

open Set Heat Filter
open scoped Topology

namespace Laplace

variable {n : ℕ}

end Laplace


end Library

end

section

/-! Ported from reference `PDE/Basics/LaplacianBridge.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
/-
# Bridging the project Laplacians to Mathlib's `Δ`

Blueprint chapter: `blueprint/src/chapters/PDE_Basics_LaplacianBridge.tex`.

The project carries three Laplacian definitions, all of the form "trace of
the Fréchet derivative of the gradient" (or its basis-sum expansion):

* `Heat.laplacian` (trace form, on `EuclideanSpace ℝ (Fin n)`), with a
  `Within` variant;
* `GeneralizedDivergenceStandalone.laplacian` (orthonormal-basis-sum form,
  on `EN m = WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)`);
* the root-namespace `laplacian` (trace form fixed at `E = EuclideanSpace ℝ
  (Fin 3)`, defined in `PDE/Basics/Laplace/CalculusBasic.lean` — the copy
  consumed by `IsHarmonic` and the 3-D Laplace development).

Mathlib's `Δ` (`Mathlib/Analysis/InnerProductSpace/Laplacian.lean`) is the
second iterated derivative applied to the canonical covariant tensor.  This
file records the bridge lemmas identifying the project Laplacians with `Δ`,
so new developments can be stated in Mathlib's API (and consume its
`Harmonic/` shelf).  The two global identifications are *unconditional*: a
non-differentiable map has `fderiv = 0`, and both sides are images of the
same (possibly zero) total-derivative object.  The within-set form needs
`UniqueDiffOn ℝ s` and `x ∈ s` (forced by `comp_fderivWithin`).
-/

open InnerProductSpace Laplacian
open scoped RealInnerProductSpace

open Heat

namespace Basics

namespace GeneralizedDivergenceStandalone

/-- **Basis-sum form equals Mathlib's Laplacian** (`lem:laplacian-bridge-gds`).
For every `u : ℝᵐ⁺¹ → ℝ` (product model `ℝᵐ × ℝ` with the `ℓ²` norm) and
every `x`, unconditionally,
`Σᵢ ⟪D(∇u)(x) eᵢ, eᵢ⟫ = Δ u x`.
Reference: `Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib` (`PDE/Basics/LaplacianBridge.lean`). -/
lemma laplacian_eq_mathlib {m : ℕ}
    (u : Library.GeneralizedDivergenceStandalone.EN m → ℝ)
    (x : Library.GeneralizedDivergenceStandalone.EN m) :
    Library.GeneralizedDivergenceStandalone.laplacian u x = Δ u x := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis u]
  unfold Library.GeneralizedDivergenceStandalone.laplacian
    Library.GeneralizedDivergenceStandalone.div
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  have hgrad : (fun y => gradient u y) =
      ⇑(toDual ℝ (Library.GeneralizedDivergenceStandalone.EN m)).symm ∘ fderiv ℝ u := rfl
  rw [hgrad, LinearIsometryEquiv.comp_fderiv]
  exact toDual_symm_apply

end GeneralizedDivergenceStandalone

end Basics


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/LaplacianDerivativeCommute.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library

/-!
# The Laplacian commutes with derivatives

For a `C³` function `u : ℝⁿ → ℝ` the Laplacian commutes with directional derivatives,
`Δ(∂ᵥu) = ∂ᵥ(Δu)` (`laplacian_fderiv_apply`), and the Euler (scaling) operator satisfies
`Δ(x·∇u) = 2Δu + x·∇(Δu)` (`laplacian_inner_gradient`). Both rest on the symmetry of the third
derivative `D³u(x)[a,b,c]` (`fderiv3_swap12`, `fderiv3_swap23`), obtained from Mathlib's
`ContDiffAt.isSymmSndFDerivAt`, and on the basis expansion
`Δu(x) = Σᵢ D²u(x)[eᵢ,eᵢ]` (`laplacian_eq_sum_fderiv2`, unconditional via the bridge to Mathlib's `Δ`).

The file also records the slice calculus of a jointly smooth `U : ℝⁿ × ℝ → ℝ`: the time slice
derivative `∂ₜU(x,t) = DU(x,t)[(0,1)]` (`deriv_slice_eq_fderiv`), the spatial Laplacian of a slice
`Δₓ U(·,t)(x) = Σᵢ D²U(x,t)[(eᵢ,0),(eᵢ,0)]` (`laplacian_slice_eq_sum_fderiv2`), and the resulting
commutation `∂ₜ(ΔₓU) = Δₓ(∂ₜU)` (`deriv_laplacian_slice_comm`) — the ingredients of the scaling
symmetry `v = x·∇u + 2t uₜ` of the heat equation.
-/

open InnerProductSpace Filter Topology
open scoped ContDiff

namespace Laplace

variable {n : ℕ}

section Symmetric

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

end Symmetric

section Commute

end Commute

end Laplace


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/LaplacianProductRuleND.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# Calculus rules for the Laplacian on `ℝⁿ`

Rules for the project Laplacian `Heat.laplacian u x = tr (D(∇u)(x))` on
`E n = EuclideanSpace ℝ (Fin n)`:

* `fderiv_apply_eq_inner_gradient`: `Df(x) v = ⟪∇f(x), v⟫`;
* `gradient_mul`: gradient of a product (see `gradient_const_mul_scalar` for constant multiples);
* `laplacian_mul_of_differentiable`, `laplacian_mul`: the product rule
  `Δ(fg) = f Δg + 2 ⟪∇f, ∇g⟫ + g Δf`;
* `laplacian_const_mul`: `Δ(c f) = c Δf`;
* `gradient_comp_smul`, `laplacian_comp_smul`: dilations `Δ(u(c •))(x) = c² Δu(c • x)`;
* `gradient_comp_add_const`, `laplacian_comp_add_const`: translations.

The dilation/translation rules are unconditional (they hold with the junk value `0` at
non-differentiable points); the product rule needs `f` to be `C²` at `x` and `g` differentiable
near `x` with `∇g` differentiable at `x` (in particular for `f, g` both `C²` at `x`).
-/

open InnerProductSpace Filter Topology

namespace Heat

variable {n : ℕ}

end Heat


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/BochnerIdentityND.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# The Bochner identity `Δ(½|∇u|²) = |D²u|² + ∇u·∇(Δu)` on `ℝⁿ`

For `u ∈ C³(ℝⁿ)`, with `∂ⱼu = Du[eⱼ]` (`partialDeriv`), Hessian entries `∂ᵢ∂ⱼu`
(`hessEntry`) and the squared Frobenius norm `|D²u|² = Σᵢⱼ (∂ᵢ∂ⱼu)²` (`hessFrobSq`),
the project Laplacian `Heat.laplacian` (equal to Mathlib's `Δ`, `Basics.laplacian_eq_mathlib`)
satisfies

* `laplacian_half_norm_sq_gradient` (**Bochner**):
  `Δ(½|∇u|²)(x) = |D²u(x)|² + ⟪∇u(x), ∇(Δu)(x)⟫`;
* `laplacian_sum`: `Δ(Σⱼ fⱼ) = Σⱼ Δfⱼ` at `C²` points;
* `fderiv_half_norm_sq_gradient`: `D(½|∇u|²)(x)[v] = Σⱼ ∂ⱼu(x) ⟪∇(∂ⱼu)(x), v⟫` (i.e. `D²u(x)[∇u(x), v]`);
* `abs_sum_mul_inner_le` (**Frobenius bound**):
  `|Σⱼ vⱼ ⟪∇(∂ⱼu)(x), v⟫| ≤ √|D²u(x)|² ‖v‖²`, the quadratic form `vᵀ D²u v` is dominated by the
  Frobenius norm — obtained from Cauchy–Schwarz twice.

These are the ingredients of the Modica–Mortola gradient estimate for the Allen–Cahn equation.
-/

open InnerProductSpace Filter Topology Heat
open scoped RealInnerProductSpace

namespace Laplace.Bochner

variable {n : ℕ}

end Laplace.Bochner


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/LaplaceMaximumPrincipleGeneral.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library

/-!
# Weak Maximum Principle for Mathlib's Laplacian on a Finite-Dimensional Inner Product Space

The weak maximum/minimum principles for sub/superharmonic functions on a bounded open set
`Ω` of an arbitrary finite-dimensional real inner product space `E`, stated for Mathlib's
Laplacian `Δ` (`InnerProductSpace.instLaplacian`).  This is the coordinate-free version of
`PDE/Basics/Laplace/LaplaceMaximumPrincipleND.lean` (which is stated on
`EuclideanSpace ℝ (Fin n)` with the project's trace Laplacian `Heat.laplacian`), and it is
what the `EN m = WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)` divergence-theorem domains use
(their Laplacian agrees with `Δ` by `Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib`).

Main results:
* `Laplace.laplacian_nonpos_of_isLocalMax` — `Δu(x₀) ≤ 0` at an interior local maximum;
* `Laplace.laplacian_norm_sq` — `Δ(‖x‖²) = 2 · dim E`;
* `Laplace.exists_boundary_max_of_laplacian_nonneg` / `exists_boundary_min_of_laplacian_nonpos` —
  the maximum (minimum) of a sub(super)harmonic `u ∈ C²(Ω) ∩ C(Ω̄)` over `Ω̄` is attained on
  `∂Ω = closure Ω \ Ω`;
* `Laplace.le_boundary_sup_of_laplacian_nonneg`, `Laplace.boundary_inf_le_of_laplacian_nonpos`
  — the pointwise bounds by the boundary values.
-/

open InnerProductSpace Filter Set
open scoped Topology RealInnerProductSpace Laplacian

namespace Laplace

/-! ## Transport of the Laplacian along a linear isometry between two spaces -/

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

end Laplace


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/LaplacianCoordinate.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library

/-!
# Laplacian of a function of one coordinate

For `f : ℝ → ℝ` twice differentiable and a coordinate index `i : Fin n`, the function
`x ↦ f (x i)` on `ℝⁿ = EuclideanSpace ℝ (Fin n)` has Laplacian `f'' (x i)`: all the mixed
directions contribute nothing. This generalises `Heat.laplacian_comp_coord` (the case `n = 1`)
and is the standard device for transplanting one-dimensional profiles (travelling waves,
Tychonoff's series, …) to `ℝⁿ`.

* `Laplace.laplacian_comp_coord_fin`: project Laplacian (`Heat.laplacian`).
* `Laplace.laplacian_comp_coord_fin_mathlib`: Mathlib's `Δ`.
-/

open Set Heat InnerProductSpace
open scoped Laplacian

namespace Laplace

end Laplace


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/LiouvilleHarmonicEuclidean.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# Liouville-type theorems for harmonic functions on `EuclideanSpace ℝ (Fin n)`

The library's Liouville theory for bounded harmonic functions (`HarmonicND.liouville_bounded`,
the solid mean value bound `HarmonicND.abs_mul_volume_le_integral_abs`) lives on the
divergence-theorem model `EN m = WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)` of `ℝ^{m+1}`, `m ≥ 1`,
and the radial theory (`Laplace.radial_harmonic_const`) on `EuclideanSpace ℝ (Fin n)`, `n ≥ 2`,
with the project Laplacian `Heat.laplacian`. This module states everything on the standard model
`EuclideanSpace ℝ (Fin n)` with Mathlib's Laplacian `Δ`, for **every** dimension `n`:

* one-dimensional calculus: a `C²` function with `g'' = 0` is affine
  (`exists_affine_of_deriv_deriv_eq_zero`); an even affine function
  (`eq_of_even_of_deriv_deriv_eq_zero`) or a bounded affine function
  (`eq_of_bounded_of_deriv_deriv_eq_zero`) is constant;
* the coordinate embedding `coordCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)` and the identification
  `Δ u x = (u ∘ coordCLM)'' (x 0)` on `ℝ¹` (`laplacian_dim_one`);
* `abs_mul_volume_le_integral_abs_succ`: the **solid mean value bound**
  `|u(x)| |B(x,r)| ≤ ∫_{B(x,r)} |u|` for `C²` harmonic `u` on `ℝ^{m+1}`, `m ≥ 1`, transported from
  `EN m` along the linear isometry `EuclideanModel.enEquiv`;
* `abs_le_div_volume_unitBall_of_integral_ball_le_succ`: if `∫_{B(x,1)} |u| ≤ C` for all `x`,
  then `|u(x)| ≤ C / |B(0,1)|` (`u` is bounded);
* `liouville_bounded_euclidean`: **Liouville's theorem** — a bounded `C²` harmonic function on
  `ℝⁿ` is constant (`n ≥ 2` by transport, `n = 1` because `u` is affine, `n = 0` trivially);
* `eq_of_integral_ball_le_euclidean`, `bounded_of_integral_ball_le_euclidean`: a `C²` harmonic
  function whose `L¹` norms over all unit balls are uniformly bounded is bounded and constant;
* `radial_harmonic_const_euclidean`: a radial `C²` harmonic function `u(x) = φ(|x|)` on `ℝⁿ` is
  constant (`n ≥ 2`: `Laplace.radial_harmonic_const`; `n = 1`: an even affine function is
  constant);
* `liouville_of_sublinear_euclidean`: **Liouville with sublinear growth** — a `C²` harmonic
  function on `ℝⁿ` with `|u(x)| ≤ φ(|x|)`, `φ` nondecreasing, `φ(R)/R → 0`, is constant (`n ≥ 2`
  transported from `HarmonicND.liouville_of_sublinear`, the interior gradient estimate with
  `R → ∞`; `n = 1`: a sublinear affine function is constant,
  `eq_of_sublinear_of_deriv_deriv_eq_zero`);
* `liouville_of_sqrt_growth_euclidean`: the profile `φ(R) = C √(1 + R)`
  (`tendsto_const_mul_sqrt_one_add_div_atTop`, `monotone_const_mul_sqrt_one_add`): such `u` is
  constant with `|u| ≤ C`.
-/

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped Laplacian

namespace Laplace.LiouvilleEuclidean

open GeneralizedDivergenceStandalone

/-! ### One-dimensional calculus -/

/-- The coordinate embedding `ℝ → EuclideanSpace ℝ (Fin 1)`, `t ↦ t • e₀`.
Reference: `Laplace.LiouvilleEuclidean.coordCLM` (`PDE/Basics/Laplace/LiouvilleHarmonicEuclidean.lean`). -/
noncomputable def coordCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)

/-- Reference: `Laplace.LiouvilleEuclidean.coordCLM_apply_zero` (`PDE/Basics/Laplace/LiouvilleHarmonicEuclidean.lean`). -/
@[simp] theorem coordCLM_apply_zero (t : ℝ) : coordCLM t 0 = t := by
  simp [coordCLM]

/-! ### Every dimension -/

end Laplace.LiouvilleEuclidean


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/HarmonicLpLiouvilleEuclidean.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# Liouville's theorem for harmonic functions in `Lᵖ(ℝⁿ)`, every dimension `n ≥ 1`

The library's `Lᵖ` Liouville theorem `HarmonicLpND.eq_zero_of_memLp` lives on the
divergence-theorem model `EN m` of `ℝ^{m+1}`, `m ≥ 1`. This module states it on the standard
model `EuclideanSpace ℝ (Fin n)` with Mathlib's Laplacian `Δ` and for **every** `n ≥ 1`,
following the textbook route "mean value property + Hölder, then `R → ∞`":

* `le_rpow_mul_eLpNorm_of_mul_measure_le` — the **Hölder step**, abstract: if
  `a · μ(s) ≤ ∫_s |u| dμ` and `u ∈ Lᵖ(μ)`, `1 ≤ p < ∞`, then `a ≤ μ(s)^{-1/p} ‖u‖_{Lᵖ(μ)}`
  (for `p = 1` this is the direct `L¹` bound);
* `volume_ball_toReal` — `|B(x,R)| = Rⁿ |B(0,1)|` on `ℝⁿ`;
* `abs_le_volume_ball_rpow_mul_eLpNorm` — `|u(x)| ≤ |B(x,R)|^{-1/p} ‖u‖_{Lᵖ(ℝⁿ)}` for a `C²`
  harmonic `u ∈ Lᵖ(ℝⁿ)`;
* `abs_le_volume_unitBall_rpow_mul_rpow_mul_eLpNorm` — the same bound in the form
  `|u(x)| ≤ |B₁|^{-1/p} R^{-n/p} ‖u‖_{Lᵖ(ℝⁿ)}`;
* `eq_zero_of_memLp` — **Liouville in `Lᵖ`**: a `C²` harmonic function in `Lᵖ(ℝⁿ)`,
  `1 ≤ p < ∞`, `n ≥ 1`, vanishes identically (`R → ∞` in the previous bound).
-/

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped Laplacian ENNReal

namespace Laplace.HarmonicLpEuclidean

/-! ### The Hölder step, abstract -/

variable {n : ℕ}

end Laplace.HarmonicLpEuclidean


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/HarnackLogGradientND.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

/-!
# Gradient bound for the logarithm of a positive harmonic function

Blueprint topic: `pde_latex/PDE/Basics/Laplace/LaplaceHarnackInequality.tex` (consequences of
the Harnack inequality).

If `u > 0` is harmonic in a ball `B_R(x₀)`, then the logarithmic gradient `∇u / u = ∇(log u)` is
bounded on the half ball `B_{R/2}(x₀)` by a constant depending only on the dimension (and on `R`,
by scaling). The proof is the classical combination of the **interior gradient estimate**
`|∇u(x)| ≤ (n / r) sup_{B̄_r(x)} |u|` and the **Harnack inequality** `sup_{B_{r/2}(x)} u ≤ 2ⁿ u(x)`:
for `x ∈ B_{R/2}(x₀)` one has `B̄_{R/2}(x) ⊆ B_R(x₀)`, Harnack on `B̄_{R/2}(x)` gives
`u ≤ 2ⁿ u(x)` on `B_{R/4}(x)`, and the gradient estimate on `B̄_{R/5}(x) ⊆ B_{R/4}(x)` gives
`|∇u(x)| ≤ (5n/R) 2ⁿ u(x)`.

* On the divergence-theorem model `EN m = ℝᵐ × ℝ` (`n = m + 1 ≥ 2`):
  `HarmonicND.norm_gradient_le_mul_of_pos` (`|∇u(x)| ≤ (5 n 2ⁿ / R) u(x)`) and
  `HarmonicND.norm_gradient_log_le` (`|∇(log u)(x)| ≤ 5 n 2ⁿ / R`).
* On `EuclideanSpace ℝ (Fin n)` with Mathlib's `Δ`: `Laplace.LogGradientEuclidean.norm_gradient_log_le_succ`
  (`n = m + 1 ≥ 2`, transported along `EuclideanModel.enEquiv`),
  `Laplace.LogGradientEuclidean.norm_gradient_log_le_dim_one` (`n = 1`: a positive harmonic
  function on an interval is affine, and `|c| / (a + c t) ≤ 2 / R` on the half interval), and the
  all-dimensions statement `Laplace.LogGradientEuclidean.norm_gradient_log_le_euclidean`
  (`|∇(log u)(x)| ≤ 5 n 2ⁿ / R`, together with the genuine differentiability of `log u` at `x`).
* One-dimensional helpers: `Laplace.LogGradientEuclidean.mem_ball_iff_dim_one`
  (`x ∈ B_R(x₀) ↔ |x₀ - x₀₀| < R` on `ℝ¹`), `laplacian_dim_one_of_contDiffAt` (local form of
  `Δ u x = (u ∘ coordCLM)'' (x 0)`), `exists_affine_of_harmonic_dim_one` (a `C²` harmonic
  function on a ball of `ℝ¹` is affine there).
-/

open MeasureTheory Set InnerProductSpace
open scoped Laplacian

namespace Laplace.LogGradientEuclidean

open GeneralizedDivergenceStandalone Laplace.LiouvilleEuclidean

/-! ### Dimension `n = m + 1 ≥ 2`: transport from `EN m` -/

/-! ### Dimension `n = 1`: positive harmonic functions on an interval are affine -/

section DimOne

end DimOne

/-! ### Every dimension -/

end Laplace.LogGradientEuclidean


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/LaplaceMaximumPrincipleND.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library

/-!
# Weak Maximum Principle for the Laplacian in n Dimensions

Blueprint chapter: `PDE_Basics_Laplace_LaplaceMaximumPrincipleND.tex`.

The weak maximum principle for subharmonic functions on an arbitrary open
bounded domain `Ω ⊆ ℝⁿ`, together with the companion minimum principle and
the pointwise boundary-bound corollaries. This is the elliptic
specialization of the perturbation argument carried out for the heat
equation in `PDE/Basics/Heat/HeatMaximumPrincipleND.lean`, whose Laplacian
toolkit (`local_max_implies_laplacian_nonpos`, `laplacian_add`,
`laplacian_norm_sq_smul`, `laplacian_neg`) is reused verbatim.
-/

open MeasureTheory Filter InnerProductSpace Measure Set
open scoped Topology ENNReal

open Heat

namespace Laplace

/-! ## Strict superharmonicity, attained boundary minima, and a Liouville-type corollary -/

end Laplace


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/LaplaceMaximumPrincipleFrontier.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library

/-!
# Weak Maximum Principle for the Laplacian: `frontier` and Mathlib-`Δ` forms

Blueprint chapter: `PDE_Basics_Laplace_LaplaceMaximumPrincipleND.tex` (corollaries).

`PDE/Basics/Laplace/LaplaceMaximumPrincipleND.lean` states the weak maximum principle for
subharmonic functions with the topological boundary written as `closure Ω \ Ω` and the
Laplacian written as `Heat.laplacian` (trace of the derivative of the gradient).  This module
records the same results in the two spellings that problem statements use directly:

* the boundary as `frontier Ω` (`∂Ω`; for open `Ω`, `frontier Ω = closure Ω \ Ω`,
  `IsOpen.frontier_eq`);
* the Laplacian as Mathlib's `Δ` (`InnerProductSpace.laplacian`), via the unconditional bridge
  `Basics.laplacian_eq_mathlib : Heat.laplacian u x = Δ u x`.

The textbook statement `max_{Ω̄} u = max_{∂Ω} u` is recorded in both of its usual readings:
as the existence of a boundary point which maximises `u` over `closure Ω`
(`IsMaxOn u (closure Ω) z`, `z ∈ frontier Ω`) and as equality of suprema
`sSup (u '' closure Ω) = sSup (u '' frontier Ω)`.  Everything is a direct corollary of the
perturbation argument `Laplace.elliptic_max_principle` (`v = u + ε‖x‖²`, `Δ v = Δ u + 2nε > 0`,
no interior maximum, `ε ↓ 0`).
-/

open InnerProductSpace
open scoped Laplacian

namespace Laplace

section Frontier

variable {n : ℕ} (hn : 0 < n)
  {Ω : Set (Heat.E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
  {u : Heat.E n → ℝ} (h_cont : ContinuousOn u (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)

include hn hΩ_open hΩ_bdd hΩ_ne h_cont h_smooth

end Frontier

section MathlibLaplacian

variable {n : ℕ} (hn : 0 < n)
  {Ω : Set (Heat.E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
  {u : Heat.E n → ℝ} (h_cont : ContinuousOn u (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)

include hn hΩ_open hΩ_bdd hΩ_ne h_cont h_smooth

end MathlibLaplacian

end Laplace


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/LaplacianGreenPairingND.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library

/-!
# Pairing a smooth function with the Laplacian of a test function in `ℝⁿ`

For `ψ ∈ C²(ℝⁿ)` (no growth condition) and `φ ∈ C²_c(ℝⁿ)`,

  `∫ ψ Δφ dx = ∫ (Δψ) φ dx`

(Green's second identity on `ℝⁿ`; the boundary terms vanish because `φ` has compact
support). This is the basic step for computing distributional Laplacians by regularising the
singular kernel (`Δψ_a` for a smooth approximation `ψ_a` of the kernel).

The Laplacian is the project's trace form `Heat.laplacian` on `Heat.E n = EuclideanSpace ℝ (Fin n)`.

## Main declarations

* `Laplace.GreenPairingND.laplacian_eq_sum_dirDeriv` — `Δh(x) = Σᵢ ∂ᵢ∂ᵢ h(x)` along the standard
  orthonormal basis, for `h ∈ C²`;
* `Laplace.GreenPairingND.laplacian_eq_sum_single` — the same along the coordinate vectors
  `EuclideanSpace.single i 1` (explicit `∂²/∂xᵢ²` form);
* `Laplace.GreenPairingND.hasCompactSupport_laplacian`, `continuous_laplacian` — `Δφ ∈ C_c`
  for `φ ∈ C²_c`;
* `Laplace.GreenPairingND.integral_mul_laplacian_eq` — `∫ ψ Δφ = ∫ (Δψ) φ`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff

namespace Laplace.GreenPairingND

open Heat Background.FunctionalAnalysis.TestFunctionPairingND

variable {n : ℕ}

end Laplace.GreenPairingND


end Library

end

section

/-! Ported from reference `PDE/Basics/Laplace/SubMeanValueMaximum.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library

/-!
# Maximum principle and comparison for continuous sub-mean-value functions (general setting)

Blueprint topic: `pde_latex/PDE/Basics/Laplace/LaplaceMaximumPrinciple.tex` (the mean-value
mechanism behind the maximum principle).

This module isolates the purely measure-theoretic mechanism behind the weak and strong maximum
principles: no differentiability is assumed, only continuity and a **local sub-mean-value
inequality** `v(x) ≤ (1/μ(B(x,r))) ∫_{B(x,r)} v dμ` on some ball around each point. It works on any
real normed space `E` that is proper (closed balls compact), equipped with a Borel measure `μ`
that is positive on open sets and finite on compacts — e.g. Lebesgue measure on
`EuclideanSpace ℝ (Fin n)` or on the divergence-theorem model `EN m`. The module
`Basics.Laplace.SubMeanValueMaximumND` contains the same statements specialised to `EN m`.

* `SubMean.toReal_measure_ball_pos`, `SubMean.integrableOn_ball_of_continuousOn` — the two
  elementary facts making ball averages of continuous functions meaningful;
* `SubMean.eqOn_ball_of_le_of_le_average` — rigidity: `v ≤ v(x)` on `B(x,r)` together with
  `v(x) ≤ ⨍_{B(x,r)} v` forces `v ≡ v(x)` on `B(x,r)`;
* `SubMean.strong_maximum_principle_of_local_submean` — on a preconnected open set a continuous
  function with the local sub-mean-value property attaining its supremum at an interior point is
  constant;
* `SubMean.exists_frontier_isMaxOn_of_submean` — weak maximum principle on a bounded open set
  (nontrivial `E`): the maximum over the closure is attained on the frontier;
* `SubMean.sub_le_average_sub` — the difference of a sub-mean-value and a super-mean-value
  function is sub-mean-value (one ball).
-/

namespace SubMean

open MeasureTheory Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [ProperSpace E] {μ : Measure E}

/-! ### Ball averages of continuous functions -/

/-- The real measure of a ball of positive radius is positive.
Reference: `SubMean.toReal_measure_ball_pos` (`PDE/Basics/Laplace/SubMeanValueMaximum.lean`). -/
theorem toReal_measure_ball_pos (μ : Measure E) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (x : E) {r : ℝ} (hr : 0 < r) : 0 < (μ (Metric.ball x r)).toReal :=
  ENNReal.toReal_pos (Metric.measure_ball_pos μ x hr).ne' measure_ball_lt_top.ne

/-! ### Rigidity at a maximum -/

variable [BorelSpace E] [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]

/-! ### Strong maximum principle -/

/-! ### Weak maximum principle -/

variable [NormedSpace ℝ E]

end SubMean

namespace SubMean

open MeasureTheory

/-! ### Comparison of sub- and super-mean-value functions -/

section Comparison

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] {μ : Measure E}

end Comparison

end SubMean


end Library

end

section

/-! Ported from reference `PDE/Equations/Parabolic/MaximumPrinciples/ComparisonLaplacian.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library

/-!
# The parabolic comparison principle in Mathlib's `Δ`, on any finite-dimensional inner product space

The parabolic maximum-principle layer (`PDE/Equations/Parabolic/MaximumPrinciples/WeakMaximumPrinciple.lean`)
is stated on `EuclideanSpace ℝ (Fin n)` with the coordinate Laplacian `Parabolic.spatialLaplacian`
(the trace `Σᵢ ∂ᵢᵢ` spelled through `Elliptic.hessianEntry`).  This file

* identifies that trace with Mathlib's Laplacian `Δ` (`Elliptic.sum_hessianEntry_eq_laplacian`,
  `Parabolic.spatialLaplacian_eq_laplacian`) — unconditionally, both being the sum of the second
  iterated derivative over the standard orthonormal basis;
* records that `Δ` commutes with precomposition by a linear isometry equivalence
  (`InnerProductSpace.laplacian_comp_linearIsometryEquiv_refFromLibrary`), unconditionally;
* transports the weak maximum principle and the comparison principles to an arbitrary
  finite-dimensional real inner product space `E` (e.g. `GeneralizedDivergenceStandalone.EN m`),
  with the heat equation written `u_t = Δ u` in Mathlib's `Δ`
  (`Parabolic.weak_max_principle_laplacian`, `Parabolic.comparison_le_laplacian`,
  `Parabolic.comparison_laplacian`), via the isometry `(stdOrthonormalBasis ℝ E).repr`.
-/

open Real Set Filter InnerProductSpace
open scoped Topology Laplacian RealInnerProductSpace

/-! ### Second derivatives and the Laplacian under linear equivalences -/

section Transport

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {G E F : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

end Transport

section
open InnerProductSpace

variable {E G F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

end

/-! ### The coordinate trace is Mathlib's `Δ` -/



end Library

end

section

open scoped Laplacian

namespace Library

namespace Laplace

/-! ### Iterated directional derivatives: basis expansion of `Δ`, symmetry, space–time slices -/

end Laplace

end Library

end

section

namespace Library

namespace Laplace

open scoped Laplacian

end Laplace

end Library

end

/-! ### The Laplacian in one group of variables on an abstract inner product space

For `U : E × X → ℝ` on a finite-dimensional real inner product space `E`, with Mathlib's `Δ`:
the basis expansion `Laplace.laplacian_eq_sum_fderiv_fderiv`, the slice second derivative
`Laplace.fderiv_fderiv_slice_fst`, the slice Laplacian `Laplace.laplacian_slice_eq_sum`, the
commutation `∂ₜΔₓ = Δₓ∂ₜ` (`Laplace.hasDerivAt_laplacian_slice`), and the Laplacian under a compact
parametric integral (`CompactParametricIntegral.laplacian_setIntegral_of_contDiff`). -/

namespace Library

section
open MeasureTheory Filter Topology InnerProductSpace
open scoped Laplacian

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

end Laplace

namespace CompactParametricIntegral

variable {P : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] {σ : Measure X} {K : Set X}

end CompactParametricIntegral

end

end Library

namespace Library

section
open MeasureTheory Set Real

namespace Laplace

/-- [tbnode: ref:09228b59c9cdd3014213c12c] **Volume of the unit ball**: for `n ≥ 1`,
`ωₙ = |B(0,1)| = π^{n/2} / Γ(n/2 + 1)` in `ℝⁿ = EuclideanSpace ℝ (Fin n)`.
Reference: `Laplace.unitBallVolume_eq_pi_rpow_div_Gamma`
(`PDE/Background/HarmonicAnalysis/OffDiagonalHessianKernelFourier.lean`, lines 45–54).
[uses: Library.Laplace.unitBallVolume] -/
theorem unitBallVolume_eq_pi_rpow_div_Gamma {n : ℕ} (hn : 0 < n) :
    unitBallVolume n = π ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold unitBallVolume
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le)]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
  congr 1
  ring

end Laplace

end

end Library

namespace Library

end Library

namespace Library

section
open Set Filter Topology InnerProductSpace
open scoped Laplacian RealInnerProductSpace

namespace Laplace

variable {n : ℕ}

namespace Bochner

end Bochner

end Laplace

end

end Library

namespace Library

section
open scoped Laplacian

namespace Laplace

end Laplace

end

end Library

namespace Library

section
open InnerProductSpace Filter Topology
open scoped Laplacian RealInnerProductSpace

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Laplace

end

end Library

namespace Library

/-! ### Finite-order regularity and linearity of iterated Laplacians on open sets -/

section
open Set Filter Topology InnerProductSpace
open scoped Laplacian ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

end

end Library

namespace Library

section
open InnerProductSpace
open scoped Laplacian

namespace Laplace.Bochner

variable {n : ℕ}

end Laplace.Bochner

end

end Library

namespace Library

/-! ### Constants and coordinate functions under `Δ` and `∇` -/

open scoped Laplacian

namespace Laplace

section AddConst

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end AddConst

section GradientAddConst

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

end GradientAddConst

section Coordinates

variable {n : ℕ}

/-- [tbnode: ref:d9326a9427fc982b857f389a] **The gradient of a coordinate function**: on
`ℝⁿ = EuclideanSpace ℝ (Fin n)`, `∇(x ↦ xᵢ)(x) = eᵢ = EuclideanSpace.single i 1` at every point.
Reference: `NoncharacteristicSurface.gradient_coord`
(`PDE/Methods/AnalyticMethods/NoncharacteristicFlattening.lean`, lines 236–239).
[uses: ] -/
theorem gradient_coord (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun x' : EuclideanSpace ℝ (Fin n) => x' i) x = EuclideanSpace.single i 1 := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.congr_fderiv ?_
  ext y
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

end Coordinates

end Laplace

end Library
