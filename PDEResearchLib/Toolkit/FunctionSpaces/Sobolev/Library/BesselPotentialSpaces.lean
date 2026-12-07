import Mathlib
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.SchwartzParametricFamilies
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.FourierSobolevApparatus
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities

/-! ## L570: Apparatus for the Bessel potential: Mathlib's symbol `(1 + |ξ|²)^{r/2}` on Schwartz functions, the Fourier-side Gaussians `e^{−t|ξ|²}` and their heat kernels with `Lᵠ` norms, heat-kernel (Gamma) subordination `φ = Γ(s/2)⁻¹ ∫₀^∞ t^{s/2−1} e^{−t} H_t ⋆ ⟨∇⟩ˢφ dt`, the `Lᵖ` contraction of `⟨∇⟩^{−s}` and `W^{s,p} ⊂ Lᵖ`, the binomial series `|∇|^σ⟨∇⟩^{−σ} = Σ_k (−1)^k C(σ/2, k) ⟨∇⟩^{−2k}` and the `Lᵖ` bound of `|∇|^σ⟨∇⟩^{−s}` -/

/-!
# Heat-kernel subordination for Mathlib's Bessel potential

Internal apparatus behind `Library.BesselPotentialLp.exists_norm_le_mul_eLpNorm_besselPotential`
(L568 below), adapted from the reference
`PDE/FunctionSpaces/SobolevSpace/BesselPotentialSupercriticalEmbedding.lean`
(`BesselPotentialLp.norm_le_embeddingConst_mul`, ref:db6b818d40297c4cd7aa9166) to Mathlib's
symbol `(1 + |ξ|²)^{s/2}` (the reference uses `(1 + |2πξ|²)^{s/2}`): the Fourier-side Gaussian is
`e^{−t|ξ|²}` and the heat kernel `H_t = 𝓕⁻(e^{−t|ξ|²})`, `|H_t(x)| = (π/t)^{d/2} e^{−π²|x|²/t}`.

* `besselSymbol r ξ = (1 + |ξ|²)^{r/2}` (complex-valued) and `besselS r`, the Schwartz-level
  operator `𝓕⁻ (1 + |ξ|²)^{r/2} 𝓕`;
* `eLpNorm_heatS` — `‖H_t‖_{L^q} = heatConst · t^{−d/2 + d/(2q)}`;
* `eq_integral_heat_convolution` — `φ(x) = Γ(s/2)⁻¹ ∫_0^∞ t^{s/2−1} e^{−t} (H_t ⋆ ⟨∇⟩ˢφ)(x) dt`;
* `norm_le_embeddingConst_mul` — `|φ(x)| ≤ C ‖⟨∇⟩ˢ φ‖_{L^p}` for `sp > d`.
-/

namespace Library

open MeasureTheory SchwartzMap Real Set
open scoped FourierTransform ENNReal SchwartzMap Convolution

noncomputable section

namespace BesselHeatRef

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Mathlib's Bessel symbol `(1 + |ξ|²)^{r/2}`, complex-valued. -/
def besselSymbol (r : ℝ) (ξ : V) : ℂ := (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)

/-- `⟨∇⟩ʳ = 𝓕⁻ (1 + |ξ|²)^{r/2} 𝓕` on Schwartz functions. -/
def besselS (r : ℝ) : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (besselSymbol r : V → ℂ)

/-! ### The heat kernel as a Schwartz function -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Port support lemma. -/
theorem re_pos {t : ℝ} (ht : 0 < t) : 0 < ((t : ℝ) : ℂ).re := by simpa using ht

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The Fourier-side Gaussian `ξ ↦ e^{−t‖ξ‖²}` as a Schwartz function. -/
def gaussFourier (t : ℝ) (ht : 0 < t) : 𝓢(V, ℂ) :=
  ComplexGaussianSchwartz.gaussianS ((t : ℝ) : ℂ) (re_pos ht)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
 /-- Port support lemma. -/
@[simp] theorem gaussFourier_apply (t : ℝ) (ht : 0 < t) (ξ : V) :
    gaussFourier t ht ξ = Complex.exp (-((t : ℝ) : ℂ) * ‖ξ‖ ^ 2) := rfl

/-- The heat kernel `H_t = 𝓕⁻(e^{−t‖ξ‖²})` as a Schwartz function. -/
def heatS (t : ℝ) (ht : 0 < t) : 𝓢(V, ℂ) := 𝓕⁻ (gaussFourier (V := V) t ht)

/-! ### The `L^q` norm of the heat kernel -/

/-! ### The heat-kernel representation of `⟨∇⟩^{-s}` -/

/-- The Fubini integrand `F(ξ, t) = t^{s/2−1} e^{−t} · e^{2πi⟪ξ,x⟫} e^{−t|ξ|²} 𝓕g(ξ)`. -/
def heatIntegrand (s : ℝ) (g : 𝓢(V, ℂ)) (x : V) (ξ : V) (t : ℝ) : ℂ :=
  ((t ^ (s / 2 - 1) * Real.exp (-t) : ℝ) : ℂ) *
    (Complex.exp (((2 * π * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) •
      (Complex.exp (-((t : ℝ) : ℂ) * ‖ξ‖ ^ 2) * 𝓕 g ξ))

/-! ### The supercritical estimate -/

end BesselHeatRef

end

end Library

/-!
# `W^{s,p} ⊂ Lᵖ` and `|∇|^σ ⟨∇⟩^{−s}` on `Lᵖ`, Mathlib's Bessel symbol (port)

Ported from `PDE/FunctionSpaces/SobolevSpace/BesselPotentialLp.lean`,
`BesselPotentialLpContraction.lean`, `RieszFromBesselSchwartz.lean`, `RieszFromBesselLp.lean` and
`PDE/Background/HarmonicAnalysis/BinomialSeriesAbsSummable.lean`, with the classical symbol
`(1 + |2πξ|²)^{s/2}` replaced by Mathlib's `(1 + |ξ|²)^{s/2}` (so `⟨∇⟩ˢ` is Mathlib's
`besselPotential`, and the homogeneous symbol is `|ξ|^σ`). The heat-kernel subordination is the
Library's `BesselHeatRef` apparatus (already in Mathlib's convention).
-/

set_option linter.unusedSectionVars false

noncomputable section

/-! ### From `PDE/Background/HarmonicAnalysis/BinomialSeriesAbsSummable.lean` -/
namespace Library
open Finset
namespace BinomialCoeff
/-- `coeff a k = (−1)^k · C(a, k)`: the coefficients of `(1 − y)^a = Σ_k coeff a k · y^k`. -/
noncomputable def coeff (a : ℝ) (k : ℕ) : ℝ := (-1) ^ k * Ring.choose a k
/-- `coeff a 0` equals one. -/
@[simp] theorem coeff_zero (a : ℝ) : coeff a 0 = 1 := by simp [coeff]
/-- The partial sums `P_N = Σ_{k ≤ N} coeff a k`. -/
noncomputable def partialSum (a : ℝ) (N : ℕ) : ℝ := ∑ k ∈ range (N + 1), coeff a k
/-- Ported support declaration (see the module docstring). -/
@[simp] theorem partialSum_zero (a : ℝ) : partialSum a 0 = 1 := by simp [partialSum]
end BinomialCoeff
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/BesselPotentialLp.lean` -/
namespace Library
open MeasureTheory SchwartzMap Real
open scoped FourierTransform ENNReal SchwartzMap BoundedContinuousFunction
namespace BesselMathlibRef
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The Bessel symbol in the classical normalisation: `symbol s ξ = (1 + ‖2πξ‖²)^{s/2}`. -/
def symbol (s : ℝ) (ξ : V) : ℝ := (1 + ‖ξ‖ ^ 2) ^ (s / 2)
/-- `⟨∇⟩ˢ = 𝓕⁻ ⟨2πξ⟩^s 𝓕` on Schwartz functions. -/
def opS (s : ℝ) : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : V => (symbol s ξ : ℂ))
end BesselMathlibRef
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/BesselPotentialLpContraction.lean` -/
namespace Library
open MeasureTheory SchwartzMap Real Set Filter Topology
open scoped FourierTransform ENNReal SchwartzMap Convolution
namespace BesselMathlibRef
open BesselHeatRef
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end BesselMathlibRef
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/RieszFromBesselSchwartz.lean` -/
namespace Library
open MeasureTheory SchwartzMap Real Set Filter Topology BesselMathlibRef BinomialCoeff
open scoped FourierTransform ENNReal SchwartzMap
namespace RieszFromBessel
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- The `k`-th term `c_k ⟨∇⟩^{-2k} θ (x)`. -/
def term (σ : ℝ) (θ : 𝓢(V, ℂ)) (k : ℕ) (x : V) : ℂ :=
  ((coeff (σ / 2) k : ℝ) : ℂ) * opS (-(2 * k)) θ x
/-- The partial sums `Σ_{k<N} c_k ⟨∇⟩^{-2k} θ`. -/
def partialT (σ : ℝ) (N : ℕ) (θ : 𝓢(V, ℂ)) (x : V) : ℂ := ∑ k ∈ Finset.range N, term σ θ k x
end RieszFromBessel
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/RieszFromBesselLp.lean` -/
namespace Library
open MeasureTheory SchwartzMap Real Set Filter Topology BesselMathlibRef BinomialCoeff
open scoped FourierTransform ENNReal SchwartzMap
namespace RieszFromBessel
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end RieszFromBessel
end Library

end

/-! ## L568: Bessel-potential spaces `W^{s,p}(V)`: the operator `⟨∇⟩ˢ` (Mathlib's `besselPotential`), the supercritical embedding `W^{s,p} ⊂ C_b` for `sp > d` -/

/-!
# The supercritical Sobolev embedding `W^{s,p}(V) ⊂ L^∞(V)`, `sp > d`

Let `V` be a `d`-dimensional real inner product space. The Bessel potential
`⟨∇⟩ˢ = TemperedDistribution.besselPotential V ℂ s` is Mathlib's Fourier multiplier
`(⟨∇⟩ˢ f)^(ξ) = (1 + |ξ|²)^{s/2} f̂(ξ)` on tempered distributions (Mathlib's convention
`f̂(ξ) = ∫ e^{−2πi⟨x,ξ⟩} f(x) dx`, so `⟨∇⟩ˢ = (1 − (2π)^{−2}Δ)^{s/2}`; with `f̂(ξ) = ∫ e^{−i⟨x,ξ⟩}f`
the same formula is `(1 − Δ)^{s/2}`, and the two operators are conjugate by the dilation
`x ↦ 2πx`, which preserves `L^∞` and scales `L^p` norms by a constant). On Schwartz functions it
is `SchwartzMap.fourierMultiplierCLM ℂ (fun ξ => ((1 + ‖ξ‖²)^{s/2} : ℝ))` (Mathlib's
`fourierMultiplierCLM_toTemperedDistributionCLM_eq`, `fourierMultiplierCLM_ofReal`).

`f ∈ W^{s,p}(V)` with `⟨∇⟩ˢ f = g ∈ L^p` is spelled with the pairing: `MemLp g p` and
`(⟨∇⟩ˢ f)(φ) = ∫ φ g` for every Schwartz `φ` (Mathlib's `MemSobolev s p f` written out through
`Lp.toTemperedDistribution_apply`); `‖f‖_{W^{s,p}} = ‖g‖_{L^p}`.

* `exists_norm_le_mul_eLpNorm_besselPotential` — the Schwartz-level estimate
  `|φ(x)| ≤ C ‖⟨∇⟩ˢ φ‖_{L^p}` for `1 < p < ∞`, `s > 0`, `sp > d`;
* `exists_continuous_rep_of_schwartz_bound` — the density passage from Schwartz functions to
  `W^{s,p}`, `1 ≤ p < ∞`.

Reference: `PDE/FunctionSpaces/SobolevSpace/BesselPotentialLp.lean`,
`PDE/FunctionSpaces/SobolevSpace/BesselPotentialSupercriticalEmbedding.lean` (there with the
classical symbol `(1 + |2πξ|²)^{s/2}`).
-/

namespace Library

open MeasureTheory SchwartzMap FourierTransform TemperedDistribution
open scoped ENNReal

noncomputable section

namespace BesselPotentialLp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end BesselPotentialLp

end

end Library

/-!
The homogeneous derivative `|∇|^α f = g` of a tempered distribution (`RieszDerivativeLp.HasRieszRep`,
symbol `|ξ|^α`, tested away from the origin), `W^{s,p} ⊂ Lᵖ` with `‖u‖_{Lᵖ} ≤ ‖⟨∇⟩ˢ f‖_{Lᵖ}`
(`s > 0`, `1 ≤ p < ∞`) and `|∇|^σ f ∈ Lᵖ` for `f ∈ W^{s,p}`, `0 < σ ≤ s`, in Mathlib's convention
(`⟨∇⟩ˢ = TemperedDistribution.besselPotential V ℂ s`). The reference's classical symbols
`(1 + |2πξ|²)^{s/2}`, `|2πξ|^α` are conjugate to these by the dilation `x ↦ 2πx`.

References: `PDE/FunctionSpaces/SobolevSpace/RieszDerivativeLp.lean`,
`BesselPotentialLpContraction.lean`, `RieszFromBesselLp.lean`.
-/

namespace Library

open MeasureTheory SchwartzMap TemperedDistribution Real
open scoped ENNReal FourierTransform Convolution

noncomputable section

namespace RieszDerivativeLp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end RieszDerivativeLp

namespace BesselPotentialLp

open RieszDerivativeLp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end BesselPotentialLp
end

end Library
