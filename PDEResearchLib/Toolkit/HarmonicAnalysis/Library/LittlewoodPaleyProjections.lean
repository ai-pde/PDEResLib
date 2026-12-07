import Mathlib
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.FourierSobolevApparatus
import PDEResearchLib.Toolkit.MeasureTheory.DyadicCubes.Library.DyadicCubes
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierMultipliers
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierTransform
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.SingularIntegrals
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! ## L500: Littlewood–Paley frequency projections: dilated kernels, bumps, dyadic cutoffs, `L²`, `Lᵖ` and reproducing identities -/

/-!
Frequency localisation on a finite-dimensional real inner product space `V` (`d = dim V`), in
Mathlib's Fourier convention `𝓕 f(ξ) = ∫ e^{−2πi⟪x,ξ⟫} f(x) dx`.

**Dilated kernels.** `FourierSchwartz.scaledKernel K N x = N^d K(N x)`, a plain function of any
complex kernel: its Fourier scaling law `𝓕 K_N(ξ) = m(ξ/N)` for `K = 𝓕⁻ m`, the exact `Lˢ`
scaling law, the `L^p → L^q` convolution bound, and
`K_N ⋆ h = 𝓕⁻(m(·/N) 𝓕h)` (`FourierSchwartz.scaledKernel_fourierInv_convolution_eq`). The
Schwartz-valued kernel `FourierSchwartz.scaledKernel_ref`, the dilated symbol
`FourierSchwartz.scaledSymbol` and the scaling rules for `𝓕` are the reference apparatus
(`PDE/Background/HarmonicAnalysis/FourierTransformSchwartz.lean`, `ScaledSchwartzKernel.lean`,
`FourierInvMultiplierConvolution.lean`).

**Littlewood–Paley bumps** (`LittlewoodPaley.IsBump ψ`: smooth radial `0 ≤ ψ ≤ 1`, `ψ = 1` on
`3/4 ≤ |ξ| ≤ 5/4`, `ψ = 0` for `|ξ| ≤ 1/2` or `|ξ| ≥ 2`). The projection `P_N f = 𝓕⁻(ψ(·/N) 𝓕f)`
is
* on `L²`: `LittlewoodPaley.projL2`, the Library's `L²` Fourier multiplier
  `Library.FourierMultiplierL2ND.fourierMultiplierL2` with symbol `ψ(·/N)`;
* on arbitrary functions: `LittlewoodPaley.proj ψ N f = K_N ⋆ f`, `K = 𝓕⁻ψ`.
Results: the `L²` contraction, the uniform `L^p` bound, the `L^p → L^q` Bernstein bound, the
reproducing identity `P̃_N P_N = P_N` for a wider cutoff `ψ̃ = 1` on `|ξ| ≤ 2`, and the localized
Bernstein bound.

**Dyadic cutoffs** (`DyadicCutoff.IsCutoff φ r`: smooth, `φ = 1` on `|ξ| ≤ r`, `φ = 0` for
`|ξ| > 2r`), with `φ_N = DyadicCutoff.dil φ N = φ(·/2^N)` and `ψ = DyadicCutoff.psi φ =
φ − φ(2·)`: telescoping of the pieces `ψ_N = φ_N − φ_{N−1}`, the limits `φ_{N+n} → 1`,
`φ_{N−n} → 0`, the dyadic shell support of `ψ_N` and the partition of unity
`Σ_{j∈ℤ} ψ_j = 1` on `ξ ≠ 0`.

References: `PDE/Background/HarmonicAnalysis/ScaledSchwartzKernel.lean`,
`LittlewoodPaleyProjectionL2.lean`, `LittlewoodPaleyProjectionLp.lean`,
`LittlewoodPaleyProjectionReproducing.lean`, `DyadicCutoffSymbols.lean`.
-/

noncomputable section

namespace Library
open Real MeasureTheory SchwartzMap
open scoped FourierTransform RealInnerProductSpace LineDeriv ComplexConjugate
namespace FourierSchwartz
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
section Unitary
/-- Scaling `x ↦ c • x`, `c ≠ 0`, as a continuous linear equivalence of `V`. -/
def scaleEquiv (c : ℝ) (hc : c ≠ 0) : V ≃L[ℝ] V :=
  (LinearEquiv.smulOfNeZero ℝ V c hc).toContinuousLinearEquiv
omit [MeasurableSpace V] [BorelSpace V] in
/-- If `c ≠ 0`, then `scaleEquiv c hc x` equals `c • x`. -/
@[simp] lemma scaleEquiv_apply (c : ℝ) (hc : c ≠ 0) (x : V) : scaleEquiv c hc x = c • x := by
  simp [scaleEquiv]
end Unitary
section Symmetries
/-- Scaling: `𝓕 (f(c ·)) (ξ) = |c|^{-d} 𝓕f(ξ/c)` for `c ≠ 0`. -/
theorem fourier_comp_smul_apply (f : V → E) {c : ℝ} (hc : c ≠ 0) (ξ : V) :
    𝓕 (fun x => f (c • x)) ξ = |(c ^ Module.finrank ℝ V)⁻¹| • 𝓕 f (c⁻¹ • ξ) := by
  simp only [Real.fourier_eq]
  rw [← Measure.integral_comp_smul volume (fun y => 𝐞 (-⟪y, c⁻¹ • ξ⟫) • f y) c]
  refine congrArg (fun g : V → E => ∫ x, g x) ?_
  funext x
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- Linearity: `𝓕 (c • f) (ξ) = c • 𝓕 f ξ` for a complex constant `c`. -/
theorem fourier_const_smul_apply (c : ℂ) (f : V → E) (ξ : V) :
    𝓕 (fun x => c • f x) ξ = c • 𝓕 f ξ := by
  simp only [Real.fourier_eq]
  rw [← integral_smul]
  refine congrArg (fun g : V → E => ∫ x, g x) ?_
  funext x
  rw [smul_comm]
end Symmetries
end FourierSchwartz
end Library

namespace Library
open MeasureTheory SchwartzMap
open scoped ENNReal FourierTransform RealInnerProductSpace
namespace FourierL2
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierL2
end Library

namespace Library
open MeasureTheory SchwartzMap
open scoped FourierTransform ENNReal Convolution
namespace FourierSchwartz
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- The scaled kernel `K_N(x) = N^d (𝓕⁻ m)(N x)` of the symbol `m(·/N)`, as a Schwartz function. -/
def scaledKernel_ref (m : 𝓢(V, ℂ)) {N : ℝ} (hN : 0 < N) : 𝓢(V, ℂ) :=
  ((N ^ Module.finrank ℝ V : ℝ) : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleEquiv N hN.ne') (𝓕⁻ m)

/-- If `0 < N`, then `scaledKernel_ref m hN x` equals `((N ^ Module.finrank ℝ V : ℝ) : ℂ) * (𝓕⁻ m
: 𝓢(V, ℂ)) (N • x)`. -/
theorem scaledKernel_apply (m : 𝓢(V, ℂ)) {N : ℝ} (hN : 0 < N) (x : V) :
    scaledKernel_ref m hN x = ((N ^ Module.finrank ℝ V : ℝ) : ℂ) * (𝓕⁻ m : 𝓢(V, ℂ)) (N • x) := by
  simp [scaledKernel_ref]

/-- `𝓕 ((𝓕⁻ m : 𝓢(V, ℂ)) : V → ℂ) ξ` equals `m ξ`. -/
theorem fourier_fourierInv_apply_ref (m : 𝓢(V, ℂ)) (ξ : V) :
    𝓕 ((𝓕⁻ m : 𝓢(V, ℂ)) : V → ℂ) ξ = m ξ := by
  rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]

/-- **Fourier scaling law**: `𝓕 K_N (ξ) = m(ξ/N)`. -/
theorem fourier_scaledKernel_ref (m : 𝓢(V, ℂ)) {N : ℝ} (hN : 0 < N) (ξ : V) :
    𝓕 (scaledKernel_ref m hN : V → ℂ) ξ = m (N⁻¹ • ξ) := by
  have hfun : (scaledKernel_ref m hN : V → ℂ) =
      fun x => ((N ^ Module.finrank ℝ V : ℝ) : ℂ) • (fun y => (𝓕⁻ m : 𝓢(V, ℂ)) (N • y)) x := by
    funext x
    rw [scaledKernel_apply, smul_eq_mul]
  rw [hfun, fourier_const_smul_apply,
    fourier_comp_smul_apply ((𝓕⁻ m : 𝓢(V, ℂ)) : V → ℂ) hN.ne', fourier_fourierInv_apply_ref,
    smul_eq_mul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    abs_of_pos (inv_pos.mpr (pow_pos hN _)), mul_inv_cancel₀ (pow_pos hN _).ne',
    Complex.ofReal_one, one_mul]
end FourierSchwartz
end Library

namespace Library
open MeasureTheory SchwartzMap Filter Topology
open scoped FourierTransform ENNReal Convolution InnerProductSpace
namespace FourierSchwartz
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- The dilated symbol `ξ ↦ m(N⁻¹ ξ)` of `m ∈ 𝓢(V, ℂ)`, as a Schwartz function. -/
def scaledSymbol (m : 𝓢(V, ℂ)) {N : ℝ} (hN : 0 < N) : 𝓢(V, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleEquiv N⁻¹ (inv_ne_zero hN.ne')) m
omit [MeasurableSpace V] [BorelSpace V] in
/-- If `0 < N`, then `scaledSymbol m hN ξ` equals `m (N⁻¹ • ξ)`. -/
@[simp] theorem scaledSymbol_apply (m : 𝓢(V, ℂ)) {N : ℝ} (hN : 0 < N) (ξ : V) :
    scaledSymbol m hN ξ = m (N⁻¹ • ξ) := by
  simp [scaledSymbol]
end FourierSchwartz
end Library

namespace Library

section
open Real MeasureTheory SchwartzMap
open scoped FourierTransform ENNReal Convolution RealInnerProductSpace ContDiff

noncomputable section

namespace FourierSchwartz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The **`L¹`-normalised dilation** `K_N(x) = N^d K(N x)` (`d = dim V`) of a complex kernel
`K : V → ℂ`. For `K = 𝓕⁻ m` it is the convolution kernel of the Fourier multiplier `m(·/N)`
(`fourier_scaledKernel`); for a Littlewood–Paley generator `ψ` and `N = 2^k` it is the dilate
`ψ_k(x) = 2^{kd} ψ(2^k x)`.
Encoding: a plain function of `(K, N, x)` with no hypotheses (no Schwartz bundling, no `N > 0`
proof), so the same definition serves symbols' kernels, square-function generators and
derivative kernels; the scale is real (`N = 2^k` for dyadic scales). The Library's real-valued
`Library.StdMollifier`-type `dilate η ε = ε^{−d} η(·/ε)` is the same rescaling with `ε = N⁻¹`, but
only for real-valued `η`, so it cannot carry complex kernels.
Reference: `FourierSchwartz.scaledKernel`
(`PDE/Background/HarmonicAnalysis/ScaledSchwartzKernel.lean`), there Schwartz-valued and with
`K = 𝓕⁻ m` built in. -/
def scaledKernel (K : V → ℂ) (N : ℝ) (x : V) : ℂ :=
  ((N ^ Module.finrank ℝ V : ℝ) : ℂ) * K (N • x)

end FourierSchwartz

end

end

end Library

namespace Library

section
open Real MeasureTheory SchwartzMap
open scoped FourierTransform ENNReal Convolution

noncomputable section

namespace FourierSchwartz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierSchwartz

end

end

end Library

namespace Library

section
open MeasureTheory SchwartzMap Metric Filter Topology
open scoped FourierTransform ENNReal Convolution ContDiff

noncomputable section

namespace LittlewoodPaley

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A **Littlewood–Paley bump**: a smooth radial `ψ : V → ℝ` with `0 ≤ ψ ≤ 1`, `ψ = 1` on the
annulus `3/4 ≤ |ξ| ≤ 5/4` and `ψ = 0` for `|ξ| ≤ 1/2` or `|ξ| ≥ 2` (hence compactly supported).
Encoding: a `Prop` predicate on the plain function `ψ` (not a bundled structure), so the
projections are parametrized by `ψ` itself and the cutoff facts are its fields.
Reference: `LittlewoodPaley.Bump`
(`PDE/Background/HarmonicAnalysis/LittlewoodPaleyProjectionL2.lean`), there a structure carrying
`ψ`. -/
structure IsBump (ψ : V → ℝ) : Prop where
  /-- `ψ` is smooth. -/
  smooth : ContDiff ℝ ∞ ψ
  /-- For every `ξ η : V`, if the norm of `ξ` equals the norm of `η`, then `ψ ξ` equals `ψ η`. -/
  radial : ∀ ξ η : V, ‖ξ‖ = ‖η‖ → ψ ξ = ψ η
  /-- For every `ξ`, `ψ ξ` is nonnegative. -/
  nonneg : ∀ ξ, 0 ≤ ψ ξ
  /-- For every `ξ`, `ψ ξ` is bounded above by `1`. -/
  le_one : ∀ ξ, ψ ξ ≤ 1
  /-- The cutoff equals one on the closed annulus with radii $3/4$ and $5/4$. -/
  eq_one : ∀ ξ : V, 3 / 4 ≤ ‖ξ‖ → ‖ξ‖ ≤ 5 / 4 → ψ ξ = 1
  /-- For every `ξ : V`, if the norm of `ξ` is bounded above by `1 / 2` or `2` is bounded above by
  the norm of `ξ`, then `ψ ξ` vanishes. -/
  eq_zero : ∀ ξ : V, ‖ξ‖ ≤ 1 / 2 ∨ 2 ≤ ‖ξ‖ → ψ ξ = 0

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The **Littlewood–Paley projection as a convolution**, on arbitrary functions:
`P_N f = K_N ⋆ f`, `(K_N ⋆ f)(x) = ∫ K_N(t) f(x − t) dt`, with `K = 𝓕⁻ψ` and
`K_N(x) = N^d K(Nx)` (`Library.FourierSchwartz.scaledKernel`): the operator of the `L^p`
estimates.
Encoding: a plain function of the real symbol `ψ`, the scale `N` and `f`, no hypotheses (any
`ψ`: the same definition serves Littlewood–Paley bumps and the wider cutoffs `ψ̃` of the
reproducing identity).
Reference: `LittlewoodPaley.Bump.projConv`
(`PDE/Background/HarmonicAnalysis/LittlewoodPaleyProjectionLp.lean`). -/
def proj (ψ : V → ℝ) (N : ℝ) (f : V → ℂ) : V → ℂ :=
  FourierSchwartz.scaledKernel (𝓕⁻ fun ξ => (ψ ξ : ℂ)) N ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f

end LittlewoodPaley

namespace DyadicCutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A **dyadic cutoff of radius `r`**: `φ : V → ℝ` smooth, `φ = 1` on `|ξ| ≤ r`, `φ = 0` for
`|ξ| > 2r` (the lecture-note cutoff of the Bernstein inequalities has `r = 1`).
Encoding: a `Prop` predicate on the plain function, radius explicit; radiality is not required
(no estimate uses it).
Reference: `DyadicCutoff.IsCutoff` (`PDE/Background/HarmonicAnalysis/DyadicCutoffSymbols.lean`). -/
structure IsCutoff (φ : V → ℝ) (r : ℝ) : Prop where
  /-- `r` is positive. -/
  r_pos : 0 < r
  /-- `φ` is smooth. -/
  smooth : ContDiff ℝ ∞ φ
  /-- For every `ξ : V`, if the norm of `ξ` is bounded above by `r`, then `φ ξ` equals one. -/
  eq_one : ∀ ξ : V, ‖ξ‖ ≤ r → φ ξ = 1
  /-- For every `ξ : V`, if `2 * r` is strictly less than the norm of `ξ`, then `φ ξ` vanishes. -/
  eq_zero : ∀ ξ : V, 2 * r < ‖ξ‖ → φ ξ = 0

/-- The **dyadic dilation** `φ_N(ξ) = φ(ξ/2^N)`, `N ∈ ℤ`.
Reference: `DyadicCutoff.dil` (`PDE/Background/HarmonicAnalysis/DyadicCutoffSymbols.lean`). -/
def dil (φ : V → ℝ) (N : ℤ) (ξ : V) : ℝ := φ (((2 : ℝ) ^ N)⁻¹ • ξ)

namespace IsCutoff

variable {φ : V → ℝ} {r : ℝ}

end IsCutoff

end DyadicCutoff

end

end

end Library

end

namespace Library

open MeasureTheory SchwartzMap
open scoped FourierTransform ENNReal Convolution

namespace LittlewoodPaley

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end LittlewoodPaley

end Library

/-!
### Smoothness, Bernstein and Lipschitz estimates for projections; the inhomogeneous decomposition

* `FourierSchwartz.contDiff_integral_schwartz_mul_and_iteratedFDeriv` — convolution of a
  Schwartz kernel with a function of polynomial growth is smooth, derivatives under the integral;
  `FourierSchwartz.norm_iteratedFDeriv_scaledKernel_le` — derivatives of dilated kernels;
  `FourierSchwartz.integrable_one_add_norm_pow_inv_mul_of_memLp` — `Lᵖ` functions are tempered;
* `LittlewoodPaley.exists_schwartz_proj_eq_integral` — the Schwartz-kernel form of `proj`;
  `LittlewoodPaley.proj_eq_fourierInv` — the Fourier form `proj ψ N h = 𝓕⁻(ψ(·/N) 𝓕h)` on
  integrable `h` (the bridge between the convolution and the Fourier-multiplier encodings);
* `LittlewoodPaley.contDiff_proj` and the **derivative Bernstein inequality**
  `‖∇^r P_N h‖_{L^q} ≤ N^{r + d(1/p − 1/q)} ‖∇^r 𝓕⁻ψ‖_{L^s} ‖h‖_{L^p}`
  (`eLpNorm_iteratedFDeriv_proj_le`);
* the **Lipschitz estimates** `|f − P_{≤N} f| ≲ N⁻¹ Lip f` and `|∇^{r+1} P_N f| ≲ N^r Lip f`;
* the **inhomogeneous Littlewood–Paley decomposition** of a dyadic cutoff `φ`
  (`DyadicCutoff.IsCutoff φ r`): the low-pass projections `P_{≤j} = φ(2^{−j}D)` for `j ≥ 0`,
  `P_{≤j} = 0` for `j < 0` (`LittlewoodPaley.inhomLowPass`), and the blocks
  `P_j = P_{≤j} − P_{≤j−1}` (`LittlewoodPaley.inhomPiece`: `P_0 = φ(D)` is the low-frequency block,
  `P_j = proj (psi φ) 2^j` for `j ≥ 1`, `inhomPiece_eq_proj_psi`), so that `Σ_{ℓ ≤ j} P_ℓ = P_{≤j}`;
* **Bony's paraproduct** `T_a h = Σ_j (P_{≤j−3} a) P_j h` (`LittlewoodPaley.paraproduct`).
-/

namespace Library

open MeasureTheory SchwartzMap
open scoped FourierTransform ENNReal NNReal Convolution ContDiff

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

namespace FourierSchwartz

end FourierSchwartz

namespace LittlewoodPaley

/-- The **inhomogeneous low-pass projection** `P_{≤j} h = φ(2^{−j}D) h` of a dyadic cutoff `φ`
(`DyadicCutoff.IsCutoff φ r`) for `j ≥ 0`, and `P_{≤j} = 0` for `j < 0`.
Encoding: for `j ≥ 0` it is the Library's convolution form `LittlewoodPaley.proj φ (2^j) h`
(`K_{2^j} ⋆ h`, `K = 𝓕⁻φ`), so it acts on every function for which the convolution is defined,
in particular on bounded measurable `h` (as needed for `F'(f)` with `f ∈ W^{1,∞}`), with Fourier
symbol `φ(2^{−j}ξ) = DyadicCutoff.dil φ j ξ` (`proj_eq_fourierInv`). Integer index `j : ℤ` so
that the shifts `j − 1`, `j − 3` of the paraproduct need no truncated subtraction.
Reference: the inhomogeneous decomposition of the source of GT1397 (no reference declaration). -/
def inhomLowPass (φ : V → ℝ) (j : ℤ) (h : V → ℂ) : V → ℂ :=
  if 0 ≤ j then proj φ ((2 : ℝ) ^ j) h else 0

/-- The **inhomogeneous Littlewood–Paley block** `P_j = P_{≤j} − P_{≤j−1}`: `P_0 = φ(D)` (the
low-frequency block), `P_j = ψ(2^{−j}D)` with `ψ = DyadicCutoff.psi φ = φ − φ(2·)` for `j ≥ 1`
(`inhomPiece_eq_proj_psi`), and `P_j = 0` for `j < 0`; hence `Σ_{ℓ ≤ j} P_ℓ = P_{≤j}`
(telescoping). -/
def inhomPiece (φ : V → ℝ) (j : ℤ) (h : V → ℂ) : V → ℂ :=
  inhomLowPass φ j h - inhomLowPass φ (j - 1) h

end LittlewoodPaley

end

end Library
