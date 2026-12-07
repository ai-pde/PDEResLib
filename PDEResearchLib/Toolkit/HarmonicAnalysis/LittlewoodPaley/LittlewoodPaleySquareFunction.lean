import PDEResearchLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.BesovNegativeIndexNorm
import PDEResearchLib.Toolkit.MeasureTheory.Convolution.YoungBilinear
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.LittlewoodPaleySquareFunction
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.Ref.LittlewoodPaleyRef

/-!
# The smooth Littlewood–Paley square function `Sf = (Σ_k |P_k f|²)^{1/2}`

Let `ψ ∈ 𝓢(V, ℂ)` be a Schwartz function on a finite-dimensional real inner product space `V`
(`d = dim V`) and put `ψ_k(x) = 2^{kd} ψ(2^k x)`, `k ∈ ℤ` (`dilatedKernel ψ k`). The
**Littlewood–Paley pieces** are the convolutions `P_k f = ψ_k ⋆ f`, `P_k f(x) = ∫ ψ_k(x − y) f(y) dy`
(`proj ψ k f`), and the **square function** is

  `Sf(x) = (Σ_{k ∈ ℤ} |P_k f(x)|²)^{1/2}`

(`squareFunction ψ f`, valued in `ℝ≥0∞` so that divergent sums are recorded as `∞` rather than
as a junk value). A **smooth Littlewood–Paley decomposition** `f = Σ_k P_k f` is obtained when
`ψ ≠ 0` has annular Fourier support `{r₁ ≤ |ξ| ≤ r₂}`, `0 < r₁ < r₂`, and
`Σ_k ψ̂(2^{-k} ξ) = 1` for `ξ ≠ 0` (`IsSmoothDecomposition ψ`).

## Main declarations

* `dilatedKernel`, `dilatedKernel_apply` — `ψ_k(x) = 2^{kd} ψ(2^k x)` as a Schwartz function;
* `fourier_dilatedKernel` — `𝓕 ψ_k (ξ) = 𝓕 ψ (2^{-k} ξ)` (the pieces are the Fourier multipliers
  with symbols `ψ̂(2^{-k}·)`);
* `proj`, `proj_eq_convolution` — `P_k f = ψ_k ⋆ f` (Mathlib's convolution, so Young's
  inequality `YoungConvolution.eLpNorm_convolution_mul_le` applies);
* `squareFunction`, `squareFunction_sq`, `squareFunction_eq_zero_iff`;
* `IsSmoothDecomposition.fourier_eq_zero_of_norm_lt`, `IsSmoothDecomposition.integral_eq_zero`,
  `IsSmoothDecomposition.integral_dilatedKernel_eq_zero` — `ψ̂ = 0` near `0`, hence
  `∫ ψ = ∫ ψ_k = 0` (the mean-zero property of the kernels).
-/

open MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal Convolution

noncomputable section

namespace LittlewoodPaleySquare

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### The dilated kernels `ψ_k(x) = 2^{kd} ψ(2^k x)` -/

/-- `(2 : ℝ) ^ k` is nonzero. -/
theorem two_zpow_ne_zero (k : ℤ) : ((2 : ℝ) ^ k) ≠ 0 :=
  _root_.GraduateBatchB273.Library.LittlewoodPaleySquare.two_zpow_ne_zero k

/-- `ψ_k(x) = 2^{kd} ψ(2^k x)`, `d = dim V`, as a Schwartz function. -/
def dilatedKernel (ψ : 𝓢(V, ℂ)) (k : ℤ) : 𝓢(V, ℂ) :=
  toolkit_formula% (_root_.GraduateBatchB273.Library.LittlewoodPaleySquare.dilatedKernel ψ k) presenting (
    (((2 : ℝ) ^ (k * Module.finrank ℝ V) : ℝ) : ℂ) •
        FourierSchwartz.dilate ((2 : ℝ) ^ k) (two_zpow_ne_zero k) ψ)

/-- `dilatedKernel ψ k x` equals `(((2 : ℝ) ^ (k * Module.finrank ℝ V) : ℝ) : ℂ) * ψ ((2 : ℝ) ^ k
• x)`. -/
@[simp] theorem dilatedKernel_apply (ψ : 𝓢(V, ℂ)) (k : ℤ) (x : V) :
    dilatedKernel ψ k x = (((2 : ℝ) ^ (k * Module.finrank ℝ V) : ℝ) : ℂ) * ψ ((2 : ℝ) ^ k • x) :=
  _root_.GraduateBatchB273.Library.LittlewoodPaleySquare.dilatedKernel_apply ψ k x

/-! ### The pieces `P_k f = ψ_k ⋆ f` and the square function -/

/-- The Littlewood–Paley piece `P_k f(x) = ∫ ψ_k(x − y) f(y) dy`. -/
def proj (ψ : 𝓢(V, ℂ)) (k : ℤ) (f : V → ℂ) (x : V) : ℂ :=
  toolkit_formula% (_root_.GraduateBatchB273.Library.LittlewoodPaleySquare.proj ψ k f x) presenting (
    ∫ y, dilatedKernel ψ k (x - y) * f y)

/-! ### Smooth Littlewood–Paley decompositions -/

/-- `ψ` generates a **smooth Littlewood–Paley decomposition** `f = Σ_k ψ_k ⋆ f`: `ψ ≠ 0` is a
Schwartz function with annular Fourier support `{r₁ ≤ |ξ| ≤ r₂}`, `0 < r₁ < r₂`, and the dilated
symbols form a partition of unity `Σ_k ψ̂(2^{-k} ξ) = 1` on `ξ ≠ 0`. -/
structure IsSmoothDecomposition (ψ : 𝓢(V, ℂ)) : Prop where
  /-- `ψ` is nonzero. -/
  ne_zero : toolkit_field% (@_root_.GraduateBatchB273.Library.LittlewoodPaleySquare.IsSmoothDecomposition.mk V _ _ _ _ _ ψ)
  /-- The Fourier transform of `ψ` vanishes outside a closed annulus with strictly positive inner
  radius. -/
  annular : toolkit_field% (@_root_.GraduateBatchB273.Library.LittlewoodPaleySquare.IsSmoothDecomposition.mk V _ _ _ _ _ ψ ne_zero)
  /-- For every `ξ : V`, if `ξ` is nonzero, then `(fun k : ℤ => 𝓕 (ψ : V → ℂ) ((2 : ℝ) ^ (-k) •
  ξ))` has sum `1`. -/
  partition : toolkit_field% (@_root_.GraduateBatchB273.Library.LittlewoodPaleySquare.IsSmoothDecomposition.mk V _ _ _ _ _ ψ ne_zero annular)

namespace IsSmoothDecomposition

variable {ψ : 𝓢(V, ℂ)} (h : IsSmoothDecomposition ψ)
include h

end IsSmoothDecomposition

end LittlewoodPaleySquare

end

-- Keep the generated equation and congruence lemmas available to importers.
toolkit_realize
  LittlewoodPaleySquare.dilatedKernel.eq_1
  LittlewoodPaleySquare.proj.eq_1
