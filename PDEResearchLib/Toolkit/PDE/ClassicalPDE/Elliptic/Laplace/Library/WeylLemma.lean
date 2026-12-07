import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheoremApparatus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.HarmonicAnalyticity
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.MeanValueApparatus
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import PDEResearchLib.Toolkit.Calculus.Library.Divergence
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.SubharmonicFunctions
import PDEResearchLib.Toolkit.MeasureTheory.Library.StandardMollifiers

/-! ## L253: Weyl's lemma: weakly harmonic functions are smooth and harmonic -/

/-!
# Weyl's lemma

* `Laplace.harmonic_of_weakly_harmonic_continuousOn` — **Weyl's lemma** on any finite-dimensional
  real inner product space `E`: a continuous `u` on an open `Ω ⊆ E` with `∫_Ω u Δφ = 0` for every
  `φ ∈ C_c^∞(Ω)` (Mathlib `Δ`, hypothesis unfolded on plain test functions) is `C^∞` and harmonic
  on `Ω`; its `L¹_loc` form `Laplace.exists_harmonic_ae_eq_of_weakly_harmonic` (`u` agrees a.e. with
  a `C^∞` harmonic function);
* `Laplace.harmonic_of_ball_mean_value` — a continuous function with the solid mean value property
  on `ℝⁿ` is `C^∞` and harmonic; `Laplace.harmonic_of_sphere_mean_value` — the same for the
  spherical mean value property (surface measure `μHE[n − 1]`), every `n`; `StdMollifier.laplacian_mollifyWith_eq_zero` — mollifications of a
  weakly harmonic `u ∈ L¹_loc(U)` are harmonic on `U_ε`;
* on the model `EN m = ℝ^{m+1}`, every `m` (the Library `laplacian = div ∘ ∇`): the predicate
  `WeylL1loc.IsWeaklyHarmonicOn`, the `L¹_loc` form `WeylAll.weyl_lemma_all` (the canonical
  representative `WeylL1loc.harmonicRep u` is `C^∞`, harmonic and `= u` a.e.), its continuous
  form `WeylAll.harmonic_of_weakly_harmonic_continuousOn_all`, and the mollification apparatus.

Ported from the reference modules `PDE/Basics/Laplace/WeylLemmaL1loc.lean`,
`HarmonicLineOneDimensional.lean`, `WeylLemmaAllDimensions.lean` and
`WeylLemmaOpenAllDimensions.lean` (only the declarations missing from the Library).
-/

namespace Library

/-!
### Weakly harmonic functions on the model `EN m`; mollifications

`WeylL1loc.IsWeaklyHarmonicOn u Ω` — `∫_Ω u Δφ = 0` for every `φ ∈ C_c^∞(Ω)` (`Δ = div ∘ ∇`, the
Library `laplacian` on `EN m = ℝ^{m+1}`, equal to Mathlib's `Δ`). The apparatus of the
mollification proof: Laplacians of test functions, the radial kernels `η_ε` of
`MeanValueSmoothND` (mass, comparison with ball volumes), harmonicity of the mollifications
`(1_K u) ⋆ η_ε` in the interior (`laplacian_indicator_convolution_eq_zero`), the radially weighted
mean value property (`integral_radialKernel_mul_of_harmonic`, `m ≥ 1`), convolution
commutation and Lebesgue-point estimates; the ball averages `ballAverage u x r` and the canonical
representative `harmonicRep u x = lim_{r ↓ 0} ⨍_{B(x,r)} u`.
Ported from `PDE/Basics/Laplace/WeylLemmaL1loc.lean`.
-/

namespace GeneralizedDivergenceStandalone

namespace WeylL1loc

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff Convolution

variable {m : ℕ}

/-- Local notation for `(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)`. -/
local notation "𝓛" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)

/-! ### Preliminaries on the Laplacian -/

/-- The Laplacian only depends on the germ. -/
theorem laplacian_congr_nhds {f g : EN m → ℝ} {x : EN m} (h : f =ᶠ[𝓝 x] g) :
    laplacian f x = laplacian g x := by
  rw [HarmonicND.laplacian_eq_sum_fderiv2, HarmonicND.laplacian_eq_sum_fderiv2, h.fderiv.fderiv_eq]

/-! ### The radial kernels -/

section Kernel

variable {ε : ℝ} (hε : 0 < ε)

end Kernel

/-! ### Mollifications of a weakly harmonic function are harmonic -/

/-! ### Convergence of the normalised mollifications -/

/-! ### The canonical representative -/

end WeylL1loc

end GeneralizedDivergenceStandalone

end Library

namespace Library

/-!
### The line `EN 0`: the radially weighted mean value property

`HarmonicLine.integral_radialKernel_mul_of_harmonic_line` (`∫ η_δ(x − t) w(t) dt = w(x) ∫ η_δ` for
harmonic `w` on the line) and the dimension-free `HarmonicLine.integral_radialKernel_mul_of_harmonic_all`.
Ported from `PDE/Basics/Laplace/HarmonicLineOneDimensional.lean`.
-/

namespace GeneralizedDivergenceStandalone

namespace HarmonicLine

open MeasureTheory Set Filter Topology
open scoped ContDiff
open Laplace.GreenOneDim

/-! ### Mean value property with a radial weight on the line -/

/-! ### Dimension-free versions -/

end HarmonicLine

end GeneralizedDivergenceStandalone

end Library

namespace Library

/-!
### Weyl's lemma for `L¹_loc` functions, every dimension `n = m + 1 ≥ 1`

The solid-ball mean value property in every dimension (`WeylAll.mean_value_ball_all`), the local
statement on a ball (`WeylAll.exists_smooth_harmonic_rep_ball_all`), and **Weyl's lemma**
`WeylAll.weyl_lemma_all`: a weakly harmonic `u ∈ L¹_loc(Ω)` has the `C^∞` harmonic
representative `WeylL1loc.harmonicRep u`, equal to `u` a.e. on `Ω`; uniqueness of the continuous
representative (`WeylAll.harmonicRep_eqOn_of_ae_eq_all`).
Ported from `PDE/Basics/Laplace/WeylLemmaAllDimensions.lean`.
-/

namespace GeneralizedDivergenceStandalone

namespace WeylAll

open MeasureTheory Set Filter Topology WeylL1loc
open scoped RealInnerProductSpace ENNReal ContDiff Convolution
open Laplace.GreenOneDim

/-- Local notation for `(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)`. -/
local notation "𝓛" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)

/-! ### The line `EN 0`: mean value property and `∫ Δφ = 0` -/

/-! ### Dimension-free inputs -/

variable {m : ℕ}

/-! ### Weyl's lemma, all dimensions -/

end WeylAll

end GeneralizedDivergenceStandalone

end Library

namespace Library

/-!
### Weyl's lemma for continuous functions on the model `EN m`

`WeylAll.harmonic_of_weakly_harmonic_continuousOn_all`: a continuous weakly harmonic function on
an open `Ω ⊆ EN m` is `C^∞` and harmonic on `Ω`.
Ported from `PDE/Basics/Laplace/WeylLemmaOpenAllDimensions.lean`.
-/

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff Laplacian

namespace GeneralizedDivergenceStandalone

namespace WeylAll

variable {m : ℕ}

end WeylAll

end GeneralizedDivergenceStandalone

end Library

namespace Library

/-! ### Weyl's lemma on a general finite-dimensional inner product space -/

section
open Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped Laplacian ContDiff RealInnerProductSpace

namespace Laplace

end Laplace


/-!
### Mollifications of weakly harmonic functions; Weyl's lemma for `L¹_loc` on `E`; the solid mean
value property
-/

section MollifierWeyl

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped Laplacian ContDiff ENNReal

namespace StdMollifier

open ApproximateIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {η : E → ℝ} {ε : ℝ}

end StdMollifier

namespace Laplace

section BallMeanValue

variable {n : ℕ}

end BallMeanValue

end Laplace

end MollifierWeyl

end

end Library

namespace Library

open Set Filter Topology Metric MeasureTheory
open scoped Laplacian ContDiff

namespace Laplace

variable {n : ℕ}

end Laplace

end Library
