import PDEResearchLib.Toolkit.Calculus.Library.BoundaryGeometry
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevCalculus
import PDEResearchLib.Toolkit.Calculus.ConvexRightDerivative.Library.ConvexRightDerivative
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Standard mollifiers on a finite-dimensional normed space

(Evans, Appendix C.4; `pde_latex/PDE/Background/MeasureTheory/MollifiersAndConvolution.tex`.)

Let `E` be a finite-dimensional real normed space carrying an additive Haar measure `volume`
(`EuclideanSpace ℝ (Fin n)` with Lebesgue measure, whose balls are the Euclidean balls; or
`Fin d → ℝ`, whose balls are sup-norm cubes), `n = Module.finrank ℝ E`.

* `ApproximateIdentity.dilate η ε z = ε^{-n} η(z/ε)` — the rescaled kernel `η_ε`, for any
  `η : E → ℝ` (no mollifier hypotheses); `integral_dilate` (`∫ η_ε = ∫ η`), `isKernel_dilate`
  (`η_ε` is a Library `ApproximateIdentity.IsKernel` of radius `εR` when `supp η ⊆ B̄(0,R)`),
  the change of variables `lintegral_ofReal_dilate_mul`, and the Minkowski bound
  `eLpNorm_convolution_dilate_sub_le` (`‖f ⋆ η_ε − f‖_p ≤ ∫ η(z) ‖f(· − εz) − f‖_p dz`);
* `StdMollifier.IsStdMollifier η` — `η ∈ C_c^∞(E)`, `η ≥ 0`, `supp η ⊆ B̄(0,1)`, `∫ η = 1`;
  `U_ε = {x ∈ U | B̄(x,ε) ⊆ U}` is the Library's `innerParallel U ε` (L58;
  `mem_innerParallel_iff_closedBall_subset`);
  `StdMollifier.mollifyWith η ε f U x = f^ε(x) = ∫_U η_ε(x − y) f(y) dy`;
* the three textbook properties for `f ∈ L¹_loc(U)`: `f^ε ∈ C^∞(U_ε)`
  (`contDiffOn_mollifyWith`), `f^ε → f` a.e. in `U` (`ae_tendsto_mollifyWith`), and for continuous
  `f`, `f^ε → f` uniformly on every `V ⋐ U` (`tendstoUniformlyOn_mollifyWith`); the basic estimate
  `abs_mollifyWith_sub_le`; on `U = univ`, `contDiff_mollifyWith_univ` (`f^ε ∈ C^∞(E)`) and
  `fderiv_mollifyWith_univ_apply` (`Df^ε = f ⋆ Dη_ε`).
* `Sobolev.IsWeakPartialDerivOn.fderiv_convolution_apply` — weak partial derivatives of a
  function on `U ⊆ ℝᵈ` commute with convolution, `∂ᵢ(u ⋆ K) = (∂ᵢu) ⋆ K`, where `K(x − ·)` is
  supported in `U`.
* whole-space mollifications `F_ε = mollifyWith η ε F univ`: convexity
  (`convexOn_mollifyWith_univ`), Lipschitz constants (`lipschitzWith_mollifyWith_univ`),
  `|F_ε − F| ≤ L ε` (`abs_mollifyWith_univ_sub_le`), on `ℝ` smoothness of `F_ε'`
  (`contDiff_deriv_mollifyWith_univ`), monotonicity (`monotone_mollifyWith_univ`), bounded `F_ε''`
  (`exists_abs_deriv_deriv_mollifyWith_univ_le`), and for a one-sided kernel (`tsupport η ⊆ Iic 0`)
  `F_ε'(s) → F'₊(s)` at every `s` (`tendsto_deriv_mollifyWith_univ`); `contDiff_mollifyWith_univ'`
  restates `contDiff_mollifyWith_univ`.
* one-sided Lipschitz functions on `ℝ` (`u(x + z) − u(x) ≤ E z`, `z > 0`): they are `L¹_loc`
  (`ApproximateIdentity.locallyIntegrable_of_oneSided`), and for a kernel `K` the convolution
  `u ⋆ K` keeps the increment bound (`convolution_add_sub_le_of_oneSided`), is as smooth as `K`
  (`contDiff_convolution_of_oneSided`) and has `(u ⋆ K)' ≤ E` (`deriv_convolution_le_of_oneSided`);
* `ApproximateIdentity.tendsto_convolution_of_continuousAt` — `(f ⋆ Kᵢ)(x) → f(x)` at continuity
  points along kernels of radii `→ 0`;
* bounded weak gradients on `ℝᵈ`: `D(u ⋆ K)(x) v = ∫ (∑ᵢ vᵢ gᵢ) K(x − ·)`
  (`Sobolev.fderiv_convolution_eq_integral_weakGrad`), `|g| ≤ L` a.e. bounds `|D(u ⋆ K)|`
  (`abs_fderiv_convolution_le_of_ae_norm_le`) and makes `u ⋆ K` (`abs_convolution_sub_le_of_ae_norm_le`)
  and a continuous `u` (`abs_sub_le_of_isWeakPartialDerivOn_univ`) `L`-Lipschitz.

Encoding notes. The Library's older mollifier `Library.Mollifier.mollify` (L71 / `SmoothDomains`)
is built on a normalised `ContDiffBump` on `Fin d → ℝ` and the standard bump sequence
`stdBumpSeq n`; it cannot express a *given* mollifier `η` at a *continuous* scale `ε ↓ 0`, nor
Euclidean balls, which is what the textbook statements quantify over. `mollifyWith` is the
set-integral `∫_U` (so `f` need only be `L¹_loc(U)`); on `U = univ` it is the Mathlib convolution
`f ⋆ η_ε` (`mollifyWith_univ`), the form of the Library's `IsKernel` approximate-identity API.

At the end: continuity of translations in `Lᵖ(G; E)` for normed `E`
(`ApproximateIdentity.tendsto_eLpNorm_translate_sub_normed`) and the mollification error of complex
`Lᵖ` functions (`ApproximateIdentity.eLpNorm_convolution_ofReal_sub_le`).

Ported from the reference snapshot `PDE/Background/MeasureTheory/StandardMollifierNormedSpace.lean`
and `PDE/Background/MeasureTheory/ApproximateIdentityLp.lean` (`dilate`, `scaled` rebased onto one
definition `dilate`).
-/

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal ContDiff Convolution

/-! ## L197: Standard mollifiers on finite-dimensional normed spaces: rescaled kernels, mollification on open sets, smoothness, a.e. and locally uniform convergence -/

namespace Library

namespace ApproximateIdentity

section Dilate

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

variable [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ G]

end Dilate

end ApproximateIdentity

namespace StdMollifier

open ApproximateIdentity

variable {E : Type*}

section Kernel

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- A **standard mollifier** on `E`: `η ∈ C^∞(E)`, `η ≥ 0`, `supp η ⊆ closedBall 0 1` and
`∫ η = 1` (compact support follows from `tsupport_subset`).
Encoding: a `Prop`-structure of exactly the four textbook conditions (Evans C.4), all of which a
caller holding "a standard mollifier" has; `supp` is Mathlib's `tsupport` (the closure of
`{η ≠ 0}`) and the integral is against `volume`. Any normalised smooth bump, in particular Evans'
`C exp(1/(|x|² − 1))`, satisfies it. On `Fin d → ℝ` the ball is the sup-norm cube, so a mollifier
supported in the Euclidean unit ball is also an `IsStdMollifier` there. -/
structure IsStdMollifier (η : E → ℝ) : Prop where
  /-- `η` is smooth. -/
  contDiff : ContDiff ℝ ∞ η
  /-- For every `z`, `η z` is nonnegative. -/
  nonneg : ∀ z, 0 ≤ η z
  /-- The topological support of `η` is contained in `closedBall 0 1`. -/
  tsupport_subset : tsupport η ⊆ closedBall 0 1
  /-- `∫ z, η z` equals one. -/
  integral_eq_one : ∫ z, η z = 1

end Kernel

section Haar

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
variable {η : E → ℝ} {ε : ℝ}

end Haar

end StdMollifier

end Library

section
open MeasureTheory Set
open scoped ENNReal Convolution ContDiff

namespace Library

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end Library

end

namespace Library

section
open MeasureTheory Set
open scoped Convolution ContDiff

namespace StdMollifier

open ApproximateIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
variable {η : E → ℝ} {ε : ℝ}

end StdMollifier


namespace StdMollifier

open ApproximateIdentity

section L1Estimates

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal ContDiff Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
variable {η : E → ℝ} {ε : ℝ}

end L1Estimates

end StdMollifier

end

end Library

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal ContDiff Convolution

namespace Library

/-! ### Whole-space mollifications of convex, Lipschitz and monotone functions; one-sided mollifiers -/

namespace StdMollifier

open ApproximateIdentity

section Haar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
variable {η : E → ℝ} {ε : ℝ}

end Haar

section Line

variable {η : ℝ → ℝ} {ε : ℝ}

end Line

end StdMollifier

end Library

section
open MeasureTheory Set Filter Topology Metric
open scoped Convolution ContDiff

namespace Library

namespace ApproximateIdentity

/-! ### One-sided Lipschitz bounds under mollification (one space dimension) -/

/-! ### Pointwise convergence at continuity points -/

section Pointwise

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] {μ : Measure G} [μ.IsAddHaarMeasure]

end Pointwise

end ApproximateIdentity

/-! ### Bounded weak gradients and Lipschitz bounds -/

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end Library

end

/-! ### Translations and mollification of vector-valued `Lᵖ` functions

* `ApproximateIdentity.tendsto_eLpNorm_translate_sub_normed`: continuity of translations in
  `Lᵖ(G; E)`, `1 ≤ p < ∞`, for any normed `E`;
* `ApproximateIdentity.eLpNorm_convolution_ofReal_sub_le`: the mollification error of a complex
  `Lᵖ` function by a real kernel of radius `r`.
-/

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped FourierTransform ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace ApproximateIdentity

section
open Metric Function ENNReal

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] {μ : Measure G} [μ.IsAddHaarMeasure]

end

end ApproximateIdentity

end

end

section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal InnerProductSpace Convolution

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-! ### Density of test functions `C_c^∞(U)` in `Lᵖ(U)` on open sets -/

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Set Metric
open scoped ContDiff

namespace StdMollifier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

end StdMollifier

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped Convolution

namespace StdMollifier

end StdMollifier

end

end Library
