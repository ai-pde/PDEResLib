import Mathlib
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.HilbertSpaces
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.FourierSeriesApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Wave.Library.ReflectedExtensions

/-! ## L138: Real Fourier coefficients of periodic functions -/

/-!
# Real Fourier coefficients and differentiation

The real cosine/sine coefficients of a `2π`-periodic `f` are written as the integrals
`∫_{−π}^{π} f(x) cos(nx) dx` and `∫_{−π}^{π} f(x) sin(nx) dx` (the normalisation `1/π` cancels in
every identity below, so no definition is introduced; Mathlib's complex coefficients are
`fourierCoeffOn`). For `n ≥ 1`:

* `integral_mul_cos_eq_deriv_mul_sin`, `integral_mul_sin_eq_deriv_mul_cos` — one integration by
  parts (`f ∈ C¹`, periodic for the sine coefficient);
* `integral_mul_cos_eq_deriv_deriv`, `integral_mul_sin_eq_deriv_deriv` — for periodic `f ∈ C²`,
  `aₙ(f) = −aₙ(f'')/n²` and `bₙ(f) = −bₙ(f'')/n²`;
* `integral_sin_mul_sin_two_pi` — `∫₀^{2π} sin(nx) sin(mx) dx = π δₙₘ` (`n, m ≥ 1`);
* `tendsto_integral_mul_sin_Ioc` — the Riemann–Lebesgue lemma on a bounded interval for `L¹`
  densities and real frequencies `ωₙ → ∞`;
* `WeakConv.inner_sinL2`, `WeakConv.norm_sinL2` — Gram matrix and norms of the sines
  `WeakConv.sinL2 n` in `L²(0,2π)` (L1);
* `norm_fourierCoeffOn_mul_pow_eq` — `k` integrations by parts for `fourierCoeffOn` on any
  `[a, b]`: `‖f̂ₙ‖ (2π|n|/(b − a))ᵏ = ‖(f^{(k)})^ₙ‖` for `f ∈ Cᵏ` with periodic derivatives;
* `exists_sq_summable_coeff_bound` — decay `|aₙ|, |bₙ| ≤ εₙ/nᵏ`, `Σ εₙ² < ∞`, for `f ∈ Cᵏ`;
  `exists_norm_fourierCoeffOn_le` — rapid decay `‖ĝₘ‖ ≤ C_N (1 + |m|)^{−N}` for smooth
  `2π`-periodic `g`;
* `hasSum_fourierCoeffOn_mul_exp` — pointwise complex inversion `Σ_{m∈ℤ} f̂ₘ e^{imx} = f(x)` for
  `C¹` `2π`-periodic `f`.

Adapted from `PDE/Background/FunctionalAnalysis/FourierSeriesReal.lean`.
-/

section

namespace Library

namespace FourierSeries

open Real intervalIntegral

end FourierSeries

end Library

end

-- [B37] sine integrals: orthogonality on `[0, 2π]`, the Riemann–Lebesgue lemma on `(a, b]`
namespace Library

namespace FourierSeries

open Filter Topology MeasureTheory Real

end FourierSeries

end Library

-- [B37] Gram matrix of the sines `sinL2 n ∈ L²(0, 2π)` (the classes are defined in L1)
namespace Library

namespace WeakConv

open Filter Topology MeasureTheory Real
open scoped InnerProductSpace

end WeakConv

end Library

namespace Library

namespace FourierSeries

open Real MeasureTheory Set Filter Topology

end FourierSeries

end Library

namespace Library

namespace FourierSeries

open Real MeasureTheory Set Filter Topology
open scoped ContDiff

end FourierSeries

end Library

namespace Library


section
open Real

namespace FourierSeriesZeroTwoPi

end FourierSeriesZeroTwoPi

end

end Library

/-!
### Real Fourier coefficients: closed-interval decay, the Riemann–Lebesgue lemma, `[-L, L]` series

Additions to L138 (`Library/HarmonicAnalysis/FourierSeriesReal.lean`), in the same encodings:

* on `[-π, π]` the real coefficients are written inline,
  `aₙ = (1/π) ∫_{−π}^{π} f(x) cos(nx) dx`, `bₙ = (1/π) ∫_{−π}^{π} f(x) sin(nx) dx` (as in
  `Library.FourierSeries.exists_sq_summable_coeff_bound`); Mathlib's complex coefficients are
  `fourierCoeffOn hab f n`;
* "`f ∈ Cᵏ([a, b])`" is `ContDiffOn ℝ k f (Icc a b)` with the one-sided endpoint derivatives
  `iteratedDerivWithin j f (Icc a b)` (the Library's L138 decay results assume `f ∈ Cᵏ(ℝ)`);
* on `[-L, L]` the coefficients are written inline as
  `Aₙ = (1/L) ∫_{−L}^{L} f(x) cos(nπx/L) dx`, `Bₙ = (1/L) ∫_{−L}^{L} f(x) sin(nπx/L) dx`
  (no definition: the general identities are stated for a frequency `k` with `sin(kL) = 0`, and
  the normalisation `1/L` only enters the bounds);
* the exponential coefficients of a `2`-periodic function are Mathlib's
  `fourierCoeffOn (−1 < 1) f k = ½ ∫_{−1}^{1} f(x) e^{−iπkx} dx` (`fourierCoeffOn_eq_integral`).

Adapted from `PDE/Background/FunctionalAnalysis/FourierSeriesRealClosedInterval.lean`,
`RiemannLebesgueInterval.lean`, `FourierSeriesReal.lean`,
`FourierCoefficientDecayClosedIntervalPeriodic.lean` and
`FourierCoefficientsSinePowersPeriodTwo.lean`.
-/

namespace Library

namespace FourierSeries

open Real MeasureTheory Set Filter Topology intervalIntegral
open scoped ENNReal Interval FourierTransform

/-! ### The Riemann–Lebesgue lemma on an interval -/

/-! ### Real versus complex coefficients on `[-π, π]` -/

/-! ### Decay of the coefficients of `Cᵏ([a, b])` functions -/

/-! ### Quadratic decay for periodic `C²(ℝ)` functions -/

/-! ### Fourier series on `[-L, L]` of `C²([-L, L])` functions -/

section Interval

variable {L : ℝ} {f : ℝ → ℝ}

end Interval

/-! ### Exponential coefficients of powers of `sin(πx)` (period `2`) -/

end FourierSeries

end Library

/-!
### Classical convergence and decay theory of real Fourier series

Additions to L138 in its inline-coefficient encodings: on `[-π, π]`,
`aₙ = (1/π) ∫_{−π}^{π} f(x) cos(nx) dx`, `bₙ = (1/π) ∫_{−π}^{π} f(x) sin(nx) dx`, with partial
sums `a₀/2 + Σ_{n=1}^{N} (aₙ cos nx + bₙ sin nx)` written over `Finset.range N` with the shifted
index `n ↦ n + 1`; on `[-L, L]`, `Aₙ = (1/L) ∫_{−L}^{L} f(x) cos(nπx/L) dx`,
`Bₙ = (1/L) ∫_{−L}^{L} f(x) sin(nπx/L) dx`; on `(0, l)` the sine coefficients
`bₙ = (2/l) ∫₀ˡ f(x) sin(nπx/l) dx` (on `(0, π)`: `(2/π) ∫₀^π f(x) sin(nx) dx`); exponential
coefficients are Mathlib's `fourierCoeffOn (neg_lt_self pi_pos) (fun x => (g x : ℂ)) n`.

* `integral_neg_self_eq_zero_of_odd`, `integral_neg_self_eq_two_mul_of_even` — odd/even
  integrands over `[−a, a]`; `integral_sin_nat_mul`, `integral_sin_mul_sin_neg_pi_pi`;
* `integral_mul_cos_nat_mul_pi_div_pi`, `integral_mul_sin_nat_mul_pi_div_pi` — the `L = π`
  normalisation `nπx/π = nx` inside the coefficient integrals;
* `not_exists_tendsto_sum_range_of_not_tendsto_zero` (term test),
  `isLittleO_inv_natCast_iff_tendsto_mul`;
* `tendsto_integral_mul_sin_atTop`, `tendsto_integral_mul_cos_atTop` — Riemann–Lebesgue at real
  frequencies;
* `PiecewiseC1 f a b` (piecewise `C¹` functions) with integration by parts along the partition,
  `cos_coeff_isBigO_of_piecewiseC1` (`Aₙ = O(1/n)`),
  `mul_cos_coeff_eq_neg_mul_sin_coeff_deriv` (`n Aₙ(f) = −(L/π) Bₙ(f')`),
  `tendsto_sin_coeff_deriv_atTop`;
* `periodicStep` and `cos_coeff_periodicStep_not_isLittleO` — a piecewise `C¹` function whose
  coefficients are not `o(1/n)`;
* `hasSum_sine_coeff_sq`, `hasSum_parseval_full`, `hasSum_sq_coeff_neg_pi_pi` — Parseval on
  `(0, L)`, `(−L, L)` and `[−π, π]`;
* `tendsto_sine_partialSum_of_lipschitz`, `not_exists_tendstoUniformlyOn_sine_partialSum` — sine
  series on `(0, π)`;
* `tendstoUniformly_trig_partialSum`, `summable_abs_trig_term` (Weierstrass M-test),
  `tendsto_fourier_partialSum_of_lipschitz_at` (Dini–Lipschitz criterion);
* `contDiff_two_of_ode`, `fourierCoeffOn_ode`, `fourierCoeffOn_eq_div_of_ode`,
  `hasSum_fourierCoeffOn_div_mul_exp_of_ode`, `norm_fourierCoeffOn_neg_pi_pi_le`,
  `summable_norm_fourierCoeffOn_div`, `tendstoUniformly_fourierCoeffOn_div_mul_exp_of_ode` —
  periodic solutions of `f'' + Λ f = g`.

Adapted from `PDE/Background/FunctionalAnalysis/` (`FourierCoefficientDecay`,
`FourierCoefficientDerivativeIdentity`, `FourierSineCoefficientPiecewiseC1`,
`FourierCosineStepCounterexample`, `FourierCoefficientDecayOpenContinuity`, `FourierSineL2Completeness`,
`FourierSineOddExtension`, `FourierFullL2Completeness`, `AlternatingCosineSeriesAbel`,
`FourierSeriesUniform`, `FourierDirichletKernel`, `FourierSeriesODEResonance`, `TrigOrthogonality`,
`FourierSeriesReal`) and `PDE/Basics/Wave/WaveRectangleSeparatedMode2D`.
-/

namespace Library

open Real MeasureTheory Set Filter Topology intervalIntegral Asymptotics

/-! ### Elementary integrals over symmetric intervals -/

/-! ### Series: the term test and `o(1/n)` -/

namespace FourierSeries

/-! ### Trigonometric integrals -/

/-! ### The Riemann–Lebesgue lemma at real frequencies -/

end FourierSeries

/-! ### Piecewise `C¹` functions on a compact interval -/

/-- **Piecewise `C¹` functions on `[a, b]`**: a strictly increasing partition
`a = pts 0 < pts 1 < ⋯ < pts (m + 1) = b` and functions `piece j ∈ C¹(ℝ)` with `f = piece j` on
the open piece `(pts j, pts (j + 1))`. Then `f` and `f'` have finite one-sided limits at every
node; only the values of `f` on the open pieces matter (values at the nodes and outside `[a, b]`
are unconstrained, so jumps are allowed).
Encoding: a data-carrying structure, because the integration-by-parts identities of this class
are stated in terms of the partition and the pieces; a propositional hypothesis is
`Nonempty (PiecewiseC1 f a b)`. Pieces are global `C¹` functions (`ContDiff ℝ 1`) so that their
derivatives are plain `deriv`; every `C¹([x_j, x_{j+1}])` piece extends to such a function.
Reference: `FourierDecay.PiecewiseC1`
(`PDE/Background/FunctionalAnalysis/FourierCoefficientDecay.lean`, lines 21–32).
Reuse rationale: the standard hypothesis class ("piecewise smooth") of the classical
Fourier-series theorems (`O(1/n)`/`o(1/n)` decay, absolute and uniform convergence, Dirichlet's
theorem) and of separation-of-variables data on intervals. -/
structure PiecewiseC1 (f : ℝ → ℝ) (a b : ℝ) where
  /-- The number of interior nodes. -/
  m : ℕ
  /-- The nodes `a = pts 0 < ⋯ < pts (m + 1) = b`. -/
  pts : Fin (m + 2) → ℝ
  /-- `pts` is strictly increasing. -/
  strictMono : StrictMono pts
  /-- `pts 0` equals `a`. -/
  first : pts 0 = a
  /-- `pts (Fin.last (m + 1))` equals `b`. -/
  last : pts (Fin.last (m + 1)) = b
  /-- The `C¹` piece on `(pts j, pts (j + 1))`. -/
  piece : Fin (m + 1) → ℝ → ℝ
  /-- For every `j`, `piece j` is continuously differentiable. -/
  piece_contDiff : ∀ j, ContDiff ℝ 1 (piece j)
  /-- For every `j`, for every `t ∈ Ioo (pts j.castSucc) (pts j.succ)`, `f t` equals `piece j t`.
  -/
  eq_piece : ∀ j, ∀ t ∈ Ioo (pts j.castSucc) (pts j.succ), f t = piece j t

namespace PiecewiseC1

variable {f : ℝ → ℝ} {a b : ℝ}

end PiecewiseC1

namespace FourierSeries

/-! ### Decay of the cosine coefficients of piecewise `C¹` functions on `[-L, L]` -/

/-! ### The periodic step function: a piecewise `C¹` counterexample to `Aₙ = o(1/n)` -/

/-! ### Parseval's identity on `(0, L)` and `(−L, L)` -/

/-! ### Sine series on `(0, l)` and on `(0, π)` -/

/-! ### Real trigonometric series: continuity, the Weierstrass M-test, Dini's criterion -/

/-! ### Periodic solutions of `f'' + Λ f = g` -/

end FourierSeries

end Library

/-! ### Trigonometric approximation, Parseval for continuous data, the sawtooth series, sine coefficient bounds

* `exists_trigPoly_uniform_approx` — the trigonometric Weierstrass theorem;
* `integral_sq_neg_pi_pi_eq_tsum` — Parseval's identity in the textbook form for continuous data;
* `fourier_partialSum_oddSawtooth`, `tendsto_sawtoothSeries`, `not_tendstoUniformlyOn_sawtoothSeries`
  — the Fourier series `2 Σ (−1)^{n+1} sin(nx)/n` of the sawtooth `oddSawtooth π` (L198):
  pointwise but not uniform convergence on `(−π, π)`;
* `abs_sineCoeff_le_of_abs_le`, `abs_sineCoeff_sub_le_of_abs_sub_le` — sup bounds for the sine
  coefficients `Library.FourierSineRef.sineCoeff L f n = (2/L) ∫₀ᴸ f sin(nπx/L)`.

Trigonometric polynomials and partial sums are written inline in the spelling of
`tendstoUniformly_trig_partialSum` / `tendsto_fourier_partialSum_of_lipschitz_at`:
`c 0 / 2 + Σ_{n<N} (c (n+1) cos((n+1)x) + s (n+1) sin((n+1)x))`.
-/

namespace Library

namespace FourierSeries

open Real MeasureTheory Set Filter Topology intervalIntegral

/-! ### The Fourier series of the sawtooth -/

/-! ### Sup bounds for the sine coefficients on `(0, L)` -/

end FourierSeries

end Library

/-! ### Pointwise identification of absolutely convergent orthogonal expansions

* `eqOn_Icc_of_integral_sq_sub_eq_zero` — continuous functions at `L²` distance zero agree on `[a, b]`;
* `OrthogonalSystemRef.series_eqOn_Icc_of_coeff_eq` — an absolutely convergent expansion
  `Σ cₙ eₙ` in a complete orthogonal system equals the continuous function with coefficients `cₙ`.
-/

namespace Library

open MeasureTheory intervalIntegral Set Filter Topology

namespace OrthogonalSystemRef

end OrthogonalSystemRef

end Library

/-! ### Sine coefficients on `(0, L)`: second derivatives, completeness for continuous data, and the
`L²` distance from an absolutely convergent orthogonal series -/

namespace Library

open Real MeasureTheory Set Filter Topology intervalIntegral

namespace FourierSeries

end FourierSeries

namespace OrthogonalSystemRef

end OrthogonalSystemRef

end Library

/-! ### Pointwise sum of an absolutely convergent sine series; the mixed Dirichlet–Neumann sine
system `sin(μₙx)`, `μₙ = (2n+1)π/(2L)`, on `(0, L)`

Encoding: `mixedFreq L n` and `mixedSineCoeff L f n = (2/L) ∫₀ᴸ f(x) sin(μₙx) dx` mirror the
Dirichlet sine coefficient `Library.FourierSineRef.sineCoeff` (index `n ≥ 0`; `μ₀ = π/(2L)`), so
`OrthogonalSystemRef.coeff 0 L (fun n x => sin (mixedFreq L n * x)) (fun _ => L/2) f n` is
`mixedSineCoeff L f n` after `div_eq_mul_inv`. -/

namespace Library

open Real MeasureTheory Set Filter Topology intervalIntegral

namespace FourierSeries

end FourierSeries

end Library

/-! ### Quartic decay of the sine coefficients of compatible `C⁴([0, L])` data

For `f ∈ C⁴([0, L])` with `f = f'' = 0` at `0` and `L`: `|bₙ(f)| ≤ C/(nπ/L)⁴` and
`Σ n² |bₙ(f)| < ∞` (`bₙ = Library.FourierSineRef.sineCoeff L f n`).
Reference: `PDE/Background/FunctionalAnalysis/FourierSineCoefficientDecayClosedIntervalSummable.lean`.
-/

namespace Library

open Real MeasureTheory Set Filter Topology intervalIntegral

namespace FourierSeries

end FourierSeries

end Library

/-!
Additions: polynomial decay `|aₙ| + |bₙ| ≤ C/nᵏ` of the coefficients over `[0, 2π]` of `Cᵏ` data
with matching one-sided derivatives at the endpoints, and quartic decay of the mixed
Dirichlet–Neumann sine coefficients `mixedSineCoeff L f n` of compatible `C⁴([0, L])` data
(`f(0) = f'(L) = f''(0) = 0`) together with the summability `Σ μₙ²|cₙ| < ∞`.
-/

namespace Library

open Real MeasureTheory Set Filter Topology intervalIntegral

namespace FourierSeriesZeroTwoPi

end FourierSeriesZeroTwoPi

namespace FourierSeries

end FourierSeries

end Library

/-!
# The mixed cosine system, mixed coefficient decay, and cosine coefficients on `[0, L]`

Additions to the L138 tail (`Library.FourierSeries`):

* the **mixed cosine system** `cos(μₙx)`, `μₙ = mixedFreq L n` (Neumann at `0`, Dirichlet at `L`):
  coefficients `mixedCosineCoeff`, orthogonality, pointwise expansion of continuous data with
  absolutely summable coefficients, and `Σ μₙ⁴ |aₙ| < ∞` for compatible `C⁶([0, L])` data;
* the pointwise mixed **sine** expansion and the decay of the mixed sine coefficients of an
  affinely shifted datum `φ − ax`;
* **cosine coefficients on `[0, L]`** (`∫₀ᴸ f(x) cos(kx) dx`): the trivial `L¹` bound, four
  integrations by parts for Neumann-compatible `C⁴([0, L])` data and the quartic decay, the
  summability of weighted coefficients from a power decay, and the pointwise cosine expansion.

Adapted from `PDE/Background/FunctionalAnalysis/FourierMixedCosineL2Completeness.lean`,
`FourierMixedCosineCoefficientDecayClosedInterval.lean`, `FourierCosineCoefficientDecayInterval.lean`,
`FourierCosineSeriesUniform.lean`, and `PDE/Basics/Heat/HeatMixedSineSeries1D.lean`.
-/

namespace Library

open Real Set MeasureTheory intervalIntegral Filter Topology

namespace FourierSeries

/-! ### The mixed cosine system `cos(μₙx)` on `(0, L)` -/

/-! ### The mixed sine system: pointwise expansion and shifted data -/

/-! ### Cosine coefficients on `[0, L]` -/

end FourierSeries

end Library

/-!
### Finite sine sums on `(0, L)`; the cosine system and the orthonormal Neumann eigenbasis

* Coefficient extraction for finite sine sums `Σ_{m∈S} cₘ sin(mπy/L)` by the orthogonality
  `Library.FourierSineRef.integral_sin_mul_sin_of_pos`.
* The cosine system `cos(kπx/L)`, `k ≥ 0`, of `L²(0, L)`: the coefficients `cosineCoeff`
  (`a₀ = (1/L)∫₀ᴸ f`, `aₖ = (2/L)∫₀ᴸ f cos(kπx/L)`) and completeness as an
  `OrthogonalSystemRef.IsCompleteOrthogonal` system (the cosine counterpart of
  `Library.FourierSineRef.isCompleteOrthogonal_sinSys`).
* The orthonormal Neumann eigenfunctions `e₀ = √(1/L)`, `eₖ = √(2/L) cos(kπx/L)` of `−∂ₓ²` on
  `(0, L)` with `X'(0) = X'(L) = 0`, the coefficients `f̂ₖ = ∫₀ᴸ eₖ f`, orthonormality, Parseval and
  `L²` completeness (the eigenpair property is `Library.FourierSeries.isSeparatedEigenpair_neumannEigenfun`
  in `Library.ODE.ODEMethods`).

Encoding: every frequency is written `(k : ℝ) * π / L * x` (the wavenumber form of
`Library.Wave.TrigSeries` and of `Library.ODE.isSeparatedEigenpair_neumann_cos`).
Reference: `PDE/Basics/Wave/SineSeriesCoefficients1D.lean`,
`PDE/Background/FunctionalAnalysis/FourierCosineL2Completeness.lean`,
`PDE/Basics/Heat/HeatNeumannCosineSeriesInterval1D.lean`.
-/

namespace Library

open Real Set MeasureTheory intervalIntegral Filter Topology

namespace FourierSeries

/-! ### Coefficients of finite sine sums -/

/-! ### The cosine system `cos(kπx/L)` on `(0, L)` -/

/-! ### The orthonormal Neumann eigenfunctions -/

end FourierSeries

end Library

/-! ### Two-sided exponential coefficients; sine coefficients of `C⁴` data; convergence of the Fourier series of periodic data

* `FourierSeries.twoSidedCoeff a b k` — the exponential coefficients of a real trigonometric series
  with coefficient sequences `a, b`;
* `FourierSeries.sineCoeff_eq_freq_form`, `integral_mul_sin_eq_div_pow_four_of_contDiffOn_four` —
  the sine coefficient on `(0, L)` with frequency `nπ/L`, four integrations by parts;
* `FourierSeriesZeroTwoPi.hasSum_cos_sin_of_periodic` — the Fourier series of a continuous
  `2π`-periodic function with absolutely summable coefficients converges to it everywhere on `ℝ`.

Adapted from `PDE/Background/FunctionalAnalysis/FourierSeriesUniform.lean`,
`FourierSineCoefficientDecayClosedInterval(Summable).lean` and
`PDE/Basics/Laplace/ExteriorDiskComplexSeries.lean`.
-/

namespace Library

open Real MeasureTheory Set Filter Topology intervalIntegral

namespace FourierSeries

end FourierSeries

namespace FourierSeriesZeroTwoPi

end FourierSeriesZeroTwoPi

end Library

/-!
### Trigonometric integrals over the full period `[0, 2π]`

Circle data are parametrised by the angle on `[0, 2π]`; the `[-π, π]` orthogonality facts above
do not apply verbatim. `∫₀^{2π} cos(nθ) = 0` (`n ≥ 1`), the power reduction of `cos⁴` and
`∫₀^{2π} cos⁴ = 3π/4`, and `∫₀^{2π} |cos| = 4` (none in Mathlib).
-/

namespace Library

open Real MeasureTheory intervalIntegral Set

end Library

/-!
### Fourier coefficients on an interval

`fourierCoeffOn` on `(a, b)`: subtraction, the `L¹` bound `‖ĉ_k‖ ≤ (1/2L) ∫_{−L}^{L} |g|` on
`(−L, L)`, and the coefficients of an absolutely convergent series `Σ_k d_k e^{iπkx/L}`.
-/

namespace Library

namespace Parabolic

open Real Set MeasureTheory intervalIntegral Filter Topology

end Parabolic

end Library

namespace Library

open Set Real

namespace FourierSeries

end FourierSeries

end Library

namespace Library

open Real Set MeasureTheory Filter Topology intervalIntegral

namespace PiecewiseC1

variable {f g : ℝ → ℝ} {a b : ℝ}

end PiecewiseC1

namespace FourierSeries

end FourierSeries

end Library

/-! ## L365: Weyl's equidistribution theorem for irrational rotations of the circle -/

/-!
# Weyl's equidistribution theorem

For irrational `α` the orbit `2πnα` is equidistributed on the circle: Cesàro averages of a continuous
`2π`-periodic function along it converge to its mean.
-/

namespace Library

namespace FourierSeries

open Real MeasureTheory Set Filter Topology intervalIntegral

end FourierSeries

end Library

namespace Library

open Real MeasureTheory Set Filter Topology intervalIntegral

namespace FourierSeries

end FourierSeries

end Library
