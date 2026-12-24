import Mathlib
import PDEResLib.Toolkit.HarmonicAnalysis.Library.FourierTransform
import PDEResLib.Toolkit.MeasureTheory.Library.LpInequalities
import PDEResLib.Toolkit.MeasureTheory.Lp.NormWithoutMeasurability
import PDEResLib.Toolkit.Calculus.Library.UniformLimits
import PDEResLib.Toolkit.HarmonicAnalysis.Library.LittlewoodPaleyProjections
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.FourierSobolev
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.HomogeneousSobolev
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.FourierSobolevDensity

/-! ## L571: Apparatus for smooth annular Littlewood–Paley decompositions with complex symbols: dyadic windows and bounded overlap, dyadic weight comparison `(1 + 2^k)² ≍ 1 + |ξ|²` on the annuli, Fourier-form pieces and their Plancherel identities, Bernstein bounds, reconstruction, uniform and `L²` limits -/

/-!
# Port of the reference smooth annular Littlewood–Paley apparatus (complex symbols)

Internal apparatus behind the public `LittlewoodPaleyBesov` results (L569 below), adapted from the
reference
`PDE/Background/HarmonicAnalysis/DyadicAnnularPartition.lean` and
`PDE/Background/HarmonicAnalysis/LittlewoodPaleyBesovL2.lean` (namespaces `DyadicPartition`,
`LittlewoodPaleyBesov`), with complex symbols and Fourier-form pieces
`P_k f = 𝓕⁻(φ(2^{−k}·) 𝓕f)`; the public statements of `LittlewoodPaleyBesov` (real symbols,
convolution pieces) are obtained from these by the bridge `LittlewoodPaley.proj_eq_fourierInv`.
-/

namespace Library

open scoped ENNReal ContDiff
open Metric

noncomputable section

namespace LPBesovRef

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth symbol `φ` supported in the annulus `r₁ ≤ |ξ| ≤ r₂` whose dyadic dilates
`φ(2^{-k}·)`, `k ∈ ℤ`, form a partition of unity on `V ∖ {0}`. -/
structure IsSmoothAnnularPartition (φ : V → ℂ) (r₁ r₂ : ℝ) : Prop where
  /-- `φ` is smooth. -/
  contDiff : ContDiff ℝ ∞ φ
  /-- `r₁` is positive. -/
  r₁_pos : 0 < r₁
  /-- `r₁` is strictly less than `r₂`. -/
  r₁_lt_r₂ : r₁ < r₂
  /-- For every `ξ : V`, if `φ ξ` is nonzero, then `r₁` is bounded above by the norm of `ξ` and
  the norm of `ξ` is bounded above by `r₂`. -/
  support : ∀ ξ : V, φ ξ ≠ 0 → r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂
  /-- For every `ξ : V`, if `ξ` is nonzero, then `(fun k : ℤ => φ ((2 : ℝ) ^ (-k) • ξ))` has sum
  `1`. -/
  partition : ∀ ξ : V, ξ ≠ 0 → HasSum (fun k : ℤ => φ ((2 : ℝ) ^ (-k) • ξ)) 1

/-! ### The dyadic window and bounded overlap -/

/-! ### Dyadic weights versus the Japanese bracket -/

/-- The lower comparison constant for `(1+2^k)^{2s}` against `(1+|ξ|²)^s`. -/
def lowConst (r₁ r₂ s : ℝ) : ℝ :=
  min ((min 1 (r₂⁻¹ ^ 2)) ^ s) ((2 * max 1 (r₁⁻¹ ^ 2)) ^ s)

/-! ### The weighted sums `∑_k (1+2^k)^{2s} |φ(2^{-k}ξ)|²` -/

/-! ### Consequences for a smooth annular partition -/

namespace IsSmoothAnnularPartition

variable {φ : V → ℂ} {r₁ r₂ : ℝ} (h : IsSmoothAnnularPartition φ r₁ r₂)
include h

end IsSmoothAnnularPartition

end LPBesovRef

end

open MeasureTheory SchwartzMap FourierTransform Filter Topology Metric
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace LPBesovRef

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### The pieces and the norms -/

/-- The symbol of the `k`-th piece applied to `f̂`: `ξ ↦ φ(2^{-k}ξ) f̂(ξ)`. -/
def symbolFun (φ : V → ℂ) (k : ℤ) (f : V → ℂ) : V → ℂ :=
  fun ξ => φ ((2 : ℝ) ^ (-k) • ξ) * 𝓕 f ξ

/-- The Littlewood–Paley piece `P_k f = 𝓕⁻(φ(2^{-k}·) 𝓕 f)`. -/
def piece (φ : V → ℂ) (k : ℤ) (f : V → ℂ) : V → ℂ := 𝓕⁻ (symbolFun φ k f)

/-- `‖f‖_{H^{s,q}} = (∑_k (1+2^k)^{sq} ‖P_k f‖₂^q)^{1/q}`, in `ℝ≥0∞`. -/
def dyadicNorm (φ : V → ℂ) (s q : ℝ) (f : V → ℂ) : ℝ≥0∞ :=
  (∑' k : ℤ, ENNReal.ofReal ((1 + (2 : ℝ) ^ k) ^ (s * q)) *
    PDEResLib.eLpNormWithoutMeasurability (piece φ k f) 2 volume ^ q) ^ (1 / q)

/-- `a ≤ b` in `ℝ≥0∞` as soon as `a² ≤ b²`. -/
theorem le_of_sq_le_sq {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  have := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at this

/-! ### Pieces of Schwartz functions -/


variable {φ : V → ℂ} {r₁ r₂ : ℝ} (h : IsSmoothAnnularPartition φ r₁ r₂)
include h

/-! ### `Hˢ = H^{s,2}` with equivalent norms, and `H^{s,1} ⊂ Hˢ` -/

/-! ### The frequency-localised Bernstein inequality -/

/-! ### Reconstruction and the critical embedding -/

/-! ### Passage to the completion -/


end LPBesovRef

end

end Library

/-! ## L569: Smooth annular Littlewood–Paley decompositions and the spaces `H^{s,q}`: `Hˢ = H^{s,2}`, `H^{s,1} ⊂ Hˢ`, reconstruction, the critical embedding `H^{n/2,1} ⊂ L^∞`; the inhomogeneous characterisation of `H^σ`; `L²` Bernstein inequalities -/

/-!
# Littlewood–Paley characterisations of `Hˢ` and the spaces `H^{s,q}`

**Homogeneous decomposition.** Let `φ` be a smooth annular partition of unity on the frequency
side (`LittlewoodPaleyBesov.IsSmoothAnnularPartition φ r₁ r₂`: `φ : V → ℝ` smooth, supported in
`r₁ ≤ |ξ| ≤ r₂`, `Σ_{k∈ℤ} φ(2^{−k}ξ) = 1` for `ξ ≠ 0`, the dilates written with the Library's
`DyadicCutoff.dil`) and `P_k f = proj φ 2^k f = K_{2^k} ⋆ f`, `K = 𝓕⁻φ`
(`LittlewoodPaleyBesov.piece φ k f`, the Library's convolution projection; its Fourier form
`𝓕⁻(φ(2^{−k}·) 𝓕f)` on integrable `f` is `LittlewoodPaley.proj_eq_fourierInv`). Every dyadic
cutoff `φ` (`DyadicCutoff.IsCutoff φ r`) gives such a partition `DyadicCutoff.psi φ` with radii
`r/2, 2r` (`DyadicCutoff.IsCutoff.isSmoothAnnularPartition_psi`), and its pieces `j ≥ 1` are the
inhomogeneous blocks `LittlewoodPaley.inhomPiece φ j` (`LittlewoodPaley.inhomPiece_eq_proj_psi`):
the homogeneous and the inhomogeneous decompositions share one vocabulary.
For `s ∈ ℝ`, `q > 0`,

  `‖f‖_{H^{s,q}} = (Σ_k (1 + 2^k)^{sq} ‖P_k f‖₂^q)^{1/q}`   (`dyadicNorm φ s q f`, in `[0, ∞]`),

compared with the Library's Fourier-side norm `‖f‖_{Hˢ} = FourierSobolevL2.hsENormFn s (𝓕f)`
on Schwartz functions: `Hˢ = H^{s,2}` with equivalent norms, `H^{s,1} ⊂ Hˢ`, the Bernstein bound
for the pieces, the reconstruction `f = Σ_k P_k f`, the critical embedding
`‖f‖_∞ ≤ C ‖f‖_{H^{n/2,1}}` (`C = pieceBound V r₂ = r₂^{n/2} |B(0,1)|^{1/2}`) and the uniform and
`L²` limits of `H^{n/2,1}`-Cauchy sequences (`IsDyadicCauchy`).

**Inhomogeneous decomposition.** For a dyadic cutoff `φ`,
`‖g‖_{B^σ_{2,q}} = (Σ_{j ≥ 0} 2^{jσq} ‖P_j g‖₂^q)^{1/q}` (`inhomDyadicNorm φ σ q g`) with the
blocks `P_j = inhomPiece φ j`; for `q = 2` it is equivalent to `‖G‖_{H^σ}`, `G` a Fourier
representative of `g` (`HomogeneousSobolev.IsFourierRep`), for every real `σ`.

**`L²` Bernstein inequalities** for functions whose Fourier representative is supported in a
ball or outside a ball, at every order, and the first-order shell form for Schwartz functions.

Encoding: real symbols and the Library's convolution projections, so the `Lᵖ`/`L^∞` estimates of
`LittlewoodPaley.proj` apply verbatim; functions enter as plain `V → ℂ`, a tempered distribution
`u` of a function `g` through `∀ ψ, u ψ = ∫ ψ g`, and Fourier-side norms through representatives.
Reference: `PDE/Background/HarmonicAnalysis/LittlewoodPaleyBesovL2.lean`,
`PDE/Background/HarmonicAnalysis/DyadicAnnularPartition.lean`,
`PDE/Background/HarmonicAnalysis/BernsteinSchwartzL2.lean`.
-/

namespace Library

open MeasureTheory SchwartzMap Filter Topology Metric
open scoped FourierTransform ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace LittlewoodPaleyBesov

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- A **smooth annular partition of unity** on the frequency side: a `C^∞` real symbol
`φ : V → ℝ` supported in the annulus `r₁ ≤ |ξ| ≤ r₂` (`0 < r₁ < r₂`) whose dyadic dilates
`φ(2^{−k}·) = DyadicCutoff.dil φ k`, `k ∈ ℤ`, sum to `1` on `V ∖ {0}`: the frequency-side
description of a smooth Littlewood–Paley decomposition `(P_k f)^(ξ) = φ(2^{−k}ξ) f̂(ξ)`.
Encoding: a `Prop` predicate on the plain real symbol with the radii explicit (as the Library's
`DyadicCutoff.IsCutoff`); the dilation is the Library's `DyadicCutoff.dil` and the partition
identity a `HasSum` over `ℤ`, exactly the form of `DyadicCutoff.IsCutoff.hasSum_dil_psi`, so
every dyadic cutoff yields an instance (`DyadicCutoff.IsCutoff.isSmoothAnnularPartition_psi`).
Reference: `DyadicPartition.IsSmoothAnnularPartition`
(`PDE/Background/HarmonicAnalysis/DyadicAnnularPartition.lean`), there with a complex symbol. -/
structure IsSmoothAnnularPartition (φ : V → ℝ) (r₁ r₂ : ℝ) : Prop where
  /-- `φ` is smooth. -/
  contDiff : ContDiff ℝ ∞ φ
  /-- `r₁` is positive. -/
  r₁_pos : 0 < r₁
  /-- `r₁` is strictly less than `r₂`. -/
  r₁_lt_r₂ : r₁ < r₂
  /-- For every `ξ : V`, if `φ ξ` is nonzero, then `r₁` is bounded above by the norm of `ξ` and
  the norm of `ξ` is bounded above by `r₂`. -/
  support : ∀ ξ : V, φ ξ ≠ 0 → r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂
  /-- For every `ξ : V`, if `ξ` is nonzero, then `(fun k : ℤ => DyadicCutoff.dil φ k ξ)` has sum
  `1`. -/
  partition : ∀ ξ : V, ξ ≠ 0 → HasSum (fun k : ℤ => DyadicCutoff.dil φ k ξ) 1

/-- The **Littlewood–Paley piece** `P_k f = K_{2^k} ⋆ f`, `K = 𝓕⁻φ`, of a plain function `f`:
the Library's convolution projection `LittlewoodPaley.proj φ 2^k`. On integrable `f` it is
`𝓕⁻(φ(2^{−k}·) 𝓕f)` (`LittlewoodPaley.proj_eq_fourierInv`, with
`φ((2^k)⁻¹ • ξ) = DyadicCutoff.dil φ k ξ` by definition).
Reference: `LittlewoodPaleyBesov.piece` (`PDE/Background/HarmonicAnalysis/LittlewoodPaleyBesovL2.lean`),
there in Fourier form with a complex symbol. -/
def piece (φ : V → ℝ) (k : ℤ) (f : V → ℂ) : V → ℂ :=
  LittlewoodPaley.proj φ ((2 : ℝ) ^ k) f

/-- The **dyadic `H^{s,q}` norm** `‖f‖_{H^{s,q}} = (Σ_{k∈ℤ} (1 + 2^k)^{sq} ‖P_k f‖_{L²}^q)^{1/q}`,
in `[0, ∞]`.
Reference: `LittlewoodPaleyBesov.dyadicNorm`
(`PDE/Background/HarmonicAnalysis/LittlewoodPaleyBesovL2.lean`). -/
def dyadicNorm (φ : V → ℝ) (s q : ℝ) (f : V → ℂ) : ℝ≥0∞ :=
  (∑' k : ℤ, ENNReal.ofReal ((1 + (2 : ℝ) ^ k) ^ (s * q)) *
    PDEResLib.eLpNormWithoutMeasurability (piece φ k f) 2 volume ^ q) ^ (1 / q)

end LittlewoodPaleyBesov

namespace DyadicCutoff.IsCutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

end DyadicCutoff.IsCutoff

namespace LittlewoodPaleyBesov

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

section partition

variable {φ : V → ℝ} {r₁ r₂ : ℝ}

end partition

/-! ### The inhomogeneous decomposition and `H^σ` -/

end LittlewoodPaleyBesov

namespace LittlewoodPaley

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### `L²` Bernstein inequalities -/

end LittlewoodPaley

namespace FourierSchwartz

open scoped LineDeriv

variable {d : ℕ}

end FourierSchwartz

end

end Library
