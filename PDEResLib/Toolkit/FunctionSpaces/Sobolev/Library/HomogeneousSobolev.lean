import PDEResLib.Toolkit.MeasureTheory.Lp.NormWithoutMeasurability
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import Mathlib.Analysis.Distribution.Support
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Algebra.MvPolynomial.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.FourierSobolevApparatus
import PDEResLib.Toolkit.HarmonicAnalysis.Library.FourierTransform
import PDEResLib.Toolkit.HarmonicAnalysis.Library.LittlewoodPaleyProjections
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.FourierSobolev

/-!
# The homogeneous Sobolev space `Ḣˢ(ℝᵈ)` on the Fourier side

Let `V` be a finite-dimensional real inner product space (`ℝᵈ`). The homogeneous Sobolev space
`Ḣˢ(V)`, understood modulo polynomials, is described on the Fourier side: a class is represented by
a tempered distribution `u` whose Fourier transform is a locally integrable function `g = û`
(`HomogeneousSobolev.IsFourierRep u g`: `𝓕u(φ) = ∫ φ g` for every Schwartz `φ`), and its norm is

  `lowNorm s g = N(u) = ‖û‖_{L¹(B(0,1))} + ‖|ξ|ˢ û‖_{L²(V)}`   (in `ℝ≥0∞`).

* `ae_eq_of_sub_eq_poly` — `N` is well defined modulo polynomials (on `ℝᵈ`, `d ≥ 1`);
* `IsFourierRep.add`, `IsFourierRep.smul`, `IsFourierRep.sub` — representatives are linear;
* `lowNorm_smul`, `lowNorm_add_le`, `IsFourierRep.eq_zero_of_lowNorm_eq_zero` — `N` is a norm;
* `exists_tendsto_lowNorm_of_cauchy` — **completeness** of `(Ḣˢ, N)` for `s ≥ 0`.

Encoding decision: a class of `Ḣˢ` is handled through a pair `(u, g)` with `IsFourierRep u g` and
`lowNorm s g < ⊤`, using Mathlib's `𝓢'(V, ℂ)` and its Fourier transform `𝓕`; "`u₁ − u₂` is a
polynomial `P`" is the pairing identity `(u₁ − u₂)(φ) = ∫ φ P` with `P` evaluated by
`MvPolynomial.eval`, so no polynomial-distribution vocabulary is introduced.

Adapted from the reference snapshot:
`PDE/FunctionSpaces/SobolevSpace/HomogeneousSobolevFourierComplete.lean` (and its dependencies
`PDE/Background/HarmonicAnalysis/PolynomialFourierSupport.lean`,
`PDE/Background/CalculusMeasureTheory/LpCauchyLimit.lean`).
-/

namespace Library

/-! ## L81: The homogeneous Sobolev space `Ḣˢ(ℝᵈ)` on the Fourier side -/

section
open MeasureTheory SchwartzMap FourierTransform Filter Topology Metric Set
open scoped SchwartzMap ENNReal

noncomputable section

namespace HomogeneousSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `g` is the locally integrable function representing the Fourier transform of the tempered
distribution `u`: `g` is locally integrable, `φ g` is integrable and `𝓕u(φ) = ∫ φ g` for every
Schwartz function `φ`.
Encoding: a `Prop` on a pair (distribution, function) in Mathlib vocabulary (`𝓢'(V, ℂ)`, `𝓕`,
`LocallyIntegrable`), so callers holding `u` and a candidate `û` can enter it directly; the
representative is unique a.e. by `Library.FourierL2.ae_eq_of_integral_schwartz_mul_eq`.
Reference: `HomogeneousSobolevFourierComplete.IsFourierRep`. -/
def IsFourierRep (u : 𝓢'(V, ℂ)) (g : V → ℂ) : Prop :=
  LocallyIntegrable g volume ∧ (∀ φ : 𝓢(V, ℂ), Integrable (fun ξ => φ ξ * g ξ)) ∧
    ∀ φ : 𝓢(V, ℂ), 𝓕 u φ = ∫ ξ, φ ξ * g ξ

/-- The homogeneous Sobolev norm on the Fourier side,
`N(g) = ‖g‖_{L¹(B(0,1))} + ‖|ξ|ˢ g‖_{L²(V)}`, valued in `ℝ≥0∞` (finiteness is membership).
Reference: `HomogeneousSobolevFourierComplete.lowNorm`. -/
def lowNorm (s : ℝ) (g : V → ℂ) : ℝ≥0∞ :=
  PDEResLib.eLpNormWithoutMeasurability g 1 (volume.restrict (ball (0 : V) 1)) +
    PDEResLib.eLpNormWithoutMeasurability (fun ξ => ((‖ξ‖ ^ s : ℝ) : ℂ) * g ξ) 2 volume

end HomogeneousSobolev

end

end

end Library

/-! ### Interpolation of homogeneous Sobolev norms `‖|ξ|ˢ F‖_{L²}`

Adapted from the reference snapshot
`PDE/FunctionSpaces/SobolevSpace/HomogeneousHsInterpolation.lean`. -/

namespace Library

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace HomogeneousSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end HomogeneousSobolev

end

end Library

/-!
### The Hilbert space `Ḣˢ(V) = L²(V, |ξ|^{2s} dξ)` and the duality `(Ḣˢ)^* = Ḣ^{−s}`

The Library's `HomogeneousSobolev` vocabulary (`IsFourierRep`, `lowNorm`) handles `Ḣˢ` modulo
polynomials through pairs (distribution, Fourier representative) and the norm
`‖û‖_{L¹(B₁)} + ‖|ξ|ˢ û‖_{L²}`; it is not a normed type, so continuous functionals on `Ḣˢ`,
duality and density cannot be stated with it. This section adds the Fourier-side Hilbert space
`HomHs V s = L²(V, |ξ|^{2s} dξ)` (the exact analogue of the Library's
`FourierSobolevL2.Hs V s = L²((1 + |ξ|²)ˢ dξ)`), the duality pairing
`pairing s G H = ∫ G(ξ) H(−ξ) dξ` on `Ḣ^{−s} × Ḣˢ`, the subspace `SchwartzZero V = 𝓢₀(V)` of
Schwartz functions whose Fourier transform vanishes near `0`, and the duality and density theorems.
Adapted from `PDE/FunctionSpaces/SobolevSpace/HomogeneousHsSpace.lean`,
`HomogeneousSobolevDualityPairing.lean`, `HomogeneousHsSchwartzZeroDense.lean`,
`HsTemperateBounds.lean`, `HsPuncturedDensity.lean`.
-/

namespace Library

section
open MeasureTheory SchwartzMap Metric
open scoped ENNReal FourierTransform InnerProductSpace

noncomputable section

namespace HomogeneousSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable (V) in
/-- The weighted measure `|ξ|^{2s} dξ` on `V`, for every real `s`.
Encoding: `volume.withDensity (fun ξ => ‖ξ‖ₑ ^ (2 * s))` with the weight written inline (no
separate weight definition), so that `∫⁻ g ∂(homMeasure V s) = ∫⁻ ‖ξ‖ₑ^{2s} g` is the integrand of
the homogeneous norm `‖|ξ|ˢ F‖_{L²}`; at `ξ = 0` the weight is `0` or `∞`, a null set for
`dim V ≥ 1`.
Reference: `HomogeneousHsSpace.homMeasure` (`PDE/FunctionSpaces/SobolevSpace/HomogeneousHsSpace.lean`,
line 44; weight `HomogeneousSobolevL2.homWeight s ξ = ‖ξ‖ₑ ^ (2 * s)`). -/
def homMeasure (s : ℝ) : Measure V := volume.withDensity (fun ξ : V => ‖ξ‖ₑ ^ (2 * s))

/-! #### The duality pairing `Ḣ^{−s} × Ḣˢ → ℂ` -/

/-! #### Schwartz functions in `Ḣˢ`, density of `𝓢₀` and of `C_c^∞(V ∖ {0})` -/

end HomogeneousSobolev

end

end

end Library

namespace Library

namespace HomogeneousSobolev

open MeasureTheory SchwartzMap FourierTransform

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end HomogeneousSobolev

end Library

namespace Library

open MeasureTheory
open scoped ENNReal FourierTransform RealInnerProductSpace

namespace HomogeneousSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### `Ḣˢ` norms of modulated functions and the unitary convention -/

end HomogeneousSobolev

end Library

namespace Library

open MeasureTheory SchwartzMap Metric Set
open scoped ENNReal FourierTransform

noncomputable section

namespace HomogeneousSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]


/-! ### Weighted bounds on the Fourier side and `Ḣ⁰ = L²` on Schwartz functions -/

end HomogeneousSobolev
end

end Library

/-!
### The Fourier side of translation differences

Translation differences on the Fourier side, the tool behind
`∫∫ |u(x+y) − u(x)|² |y|^{−d−2s} dx dy ≍ ‖u‖²_{Ḣˢ}` on a finite-dimensional real inner product
space `V` (Mathlib's convention `𝓕 f(ξ) = ∫ e^{−2πi⟪x,ξ⟫} f(x) dx`):

* the difference symbol `m_y(ξ) = e^{2πi⟪y,ξ⟫} − 1 = 𝐞⟪y,ξ⟫ − 1` satisfies `|m_y(ξ)| ≤ 2π|y||ξ|`
  and `|m_y(ξ)|² ≤ min(4, 4π²|y|²|ξ|²)`;
* on `L²(V)` the translation difference `f(· + y) − f` is the Fourier multiplier with symbol
  `m_y` (the Library's `FourierMultiplierL2ND.fourierMultiplierL2`; the translation is Mathlib's
  `Lp.compMeasurePreserving` along `x ↦ x + y`).

The symbol is written inline (no `BoundedSymbol` structure, unlike the reference) so that the
Library's `L²` multiplier and its Fourier-side identity
`FourierMultiplierL2ND.coeFn_fourier_fourierMultiplierL2` apply directly. The Library's
`slobENorm` (L352) is real-valued on `Fin d → ℝ` with the product measure on `U × U`; the whole-space
complex double integral of the Fourier characterisation is written inline by its consumers.

Reference: `PDE/FunctionSpaces/SobolevSpace/SlobodeckijSeminormFourier.lean`.
-/

namespace Library

open MeasureTheory Real
open scoped ENNReal FourierTransform RealInnerProductSpace

noncomputable section

namespace SlobodeckijFourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

end SlobodeckijFourier

end

end Library
