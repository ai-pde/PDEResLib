import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Homogeneous

/-!
# Fractional Sobolev spaces: definitions

The definitions of the fractional (Sobolev–Slobodeckij, or Gagliardo) layer of the Sobolev core
(design note `Sobolev/Design-Note/FRACTIONAL-DESIGN.md`, §3). Throughout, `E` is a real normed
space, `n = dim E` (`Module.finrank ℝ E`), `μ` a measure on `E` (an additive Haar measure in most
results), `1 ≤ p ≤ ∞` an exponent with the convention `1/∞ = 0`, and `s` a real order. All
definitions are vector-valued and basis-free.

## Main definitions

* `PDEResLib.fracDiffQuot p s g`: the **difference quotient** of order `s` and exponent `p`,
  `(x, y) ↦ ‖x - y‖^{-(s + n/p)} • (g x - g y)` on `E × E`. It is linear in `g` and vanishes on the
  diagonal.
* `PDEResLib.fracDiffENorm μ Ω p s g`: the **Gagliardo seminorm** `[g]_{W^{s,p}(Ω)}`, the
  `Lᵖ(Ω × Ω)` norm of the difference quotient. For `p < ∞` it is
  `(∫_Ω ∫_Ω ‖g x - g y‖ᵖ / ‖x - y‖^{n + sp} dμ dμ)^{1/p}`; for `p = ∞` it is the essential
  supremum of `‖g x - g y‖ / ‖x - y‖ˢ`, the a.e. `s`-Hölder seminorm. `Ω` is an arbitrary set.
* `PDEResLib.MemWsp μ Ω p s f`: **`f ∈ W^{s,p}(Ω; F)`** for an open `Ω`, `s = k + σ` with
  `k = ⌊s⌋₊` and `σ = Int.fract s`: `f ∈ W^{k,p}(Ω)` and, if `σ ≠ 0`, the weak `k`-th differential
  `D^k f` (measured pointwise in the operator norm) has finite Gagliardo seminorm of order `σ`.
* `PDEResLib.homogeneousWspENorm μ Ω p s f`: the **homogeneous seminorm of real order `s`** on an
  inner-product space `E`: Core's `homogeneousWkpENorm` for integer `s`; otherwise
  `[D^k f]_{W^{σ,p}(Ω)}` with `D^k f` measured pointwise in the Frobenius norm, or `∞` if `f` has
  no weak differentials up to order `k` on `Ω`.
* `PDEResLib.HasUniformInteriorShift Ω`: the **uniform interior shift property** of a set `Ω`:
  there are `R` and `ρ₀ > 0` such that for `0 < ρ ≤ ρ₀` every `x ∈ Ω` lies within `R ρ` of the
  centre of a closed ball of radius `ρ` contained in `Ω` (the hypothesis of the fractional Rellich
  theorem, `Sobolev/Fractional/Compactness/Rellich.lean`).
* `PDEResLib.HasBallTranslationEstimate μ U g p θ L M`: the **translation estimate with ball
  room** of Hölder order `θ`, `∫_B ‖g(x + h) - g(x)‖ᵖ ≤ r^{θp} Mᵖ` whenever `B + h ⊆ U` and
  `B + closedBall c r ⊆ U` with `‖c‖, ‖h‖ ≤ L r`
  (`Sobolev/Fractional/Interpolation/TranslationEstimate.lean`).

## Implementation notes

* **Junk-free.** `fracDiffENorm` uses the lower-integral formula for the extended Lᵖ seminorm.
  The identities which hold for every `g` (a.e. congruence, homogeneity, restriction, linear
  changes of variables) need no measurability; the triangle inequality and Fatou's lemma need
  `AEStronglyMeasurable g (μ.restrict Ω)` (`Sobolev/Fractional/Seminorm.lean`).
* **The exponent.** `s + n/p` is written `s + n * p⁻¹.toReal`, so that `p = ∞` gives the exponent
  `s` by `(∞)⁻¹ = 0`, not by a junk value.
* **`Set` vs `Opens`.** The seminorm takes an arbitrary `Ω : Set E`, so that it applies on
  measurable, convex or finite-measure sets. `MemWsp` and `homogeneousWspENorm` take
  `Ω : Opens E`, like `MemWkp`, since they involve weak derivatives.
* **Pointwise norms.** `MemWsp` measures `D^k f` in the operator norm (as `MemWkp` does) and needs
  no inner product on `E`; `homogeneousWspENorm` uses the Frobenius norm, as `homogeneousWkpENorm`
  and the bundled spaces `WkpSpace` do. The two norms are equivalent, with dimensional constants.
* **Names.** "Gagliardo" and "Slobodeckij" only appear in docstrings.
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal

noncomputable section

namespace PDEResLib

section Seminorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The **difference quotient** of order `s` and exponent `p` (`n = dim E`, `1/∞ = 0`):
`(x, y) ↦ ‖x - y‖^{-(s + n/p)} • (g x - g y)`, linear in `g`. On the diagonal it is `0`. Its
`Lᵖ(Ω × Ω)` norm is the Gagliardo seminorm `fracDiffENorm`. -/
def fracDiffQuot (p : ℝ≥0∞) (s : ℝ) (g : E → G) (z : E × E) : G :=
  (‖z.1 - z.2‖ ^ (-(s + Module.finrank ℝ E * p⁻¹.toReal)) : ℝ) • (g z.1 - g z.2)

variable [MeasurableSpace E]

/-- The **Gagliardo (Sobolev–Slobodeckij) seminorm** `[g]_{W^{s,p}(Ω)}`, the `Lᵖ(Ω × Ω)` norm of
`fracDiffQuot p s g`: for `p < ∞`, `(∫_Ω ∫_Ω ‖g x - g y‖ᵖ / ‖x - y‖^{n + sp} dμ dμ)^{1/p}`; for
`p = ∞`, the a.e. `s`-Hölder seminorm `ess sup ‖g x - g y‖ / ‖x - y‖ˢ`. Defined for every `g` and
every set `Ω`. -/
def fracDiffENorm (μ : Measure E) (Ω : Set E) (p : ℝ≥0∞) (s : ℝ) (g : E → G) : ℝ≥0∞ :=
  eLpNormWithoutMeasurability (fracDiffQuot p s g) p ((μ.restrict Ω).prod (μ.restrict Ω))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **`f ∈ W^{s,p}(Ω; F)`**, `s = k + σ`, `k = ⌊s⌋₊`, `σ = Int.fract s`: `f ∈ W^{k,p}(Ω)` and, if
`σ ≠ 0`, `[D^k f]_{W^{σ,p}(Ω)} < ∞`, with `D^k f = weakIteratedFDeriv μ Ω k f` measured pointwise
in the operator norm (no inner product on `E` is needed). For integer `s` this is `MemWkp`. -/
def MemWsp (μ : Measure E) (Ω : Opens E) (p : ℝ≥0∞) (s : ℝ) (f : E → F) : Prop :=
  MemWkp μ Ω p ⌊s⌋₊ f ∧
    (Int.fract s ≠ 0 → fracDiffENorm μ Ω p (Int.fract s) (weakIteratedFDeriv μ Ω ⌊s⌋₊ f) < ⊤)

end Seminorm

section Homogeneous

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

open scoped Classical in
/-- The **homogeneous Sobolev seminorm of real order `s`**, `s = k + σ`, `k = ⌊s⌋₊`,
`σ = Int.fract s`: Core's `homogeneousWkpENorm μ Ω p k f = ‖D^k f‖_{Lᵖ(Ω)}` if `s` is an integer;
otherwise `[D^k f]_{W^{σ,p}(Ω)}` with `D^k f` measured pointwise in the Frobenius norm
(`FrobeniusMultilinear E F k`), or `∞` if `f` has no weak differentials up to order `k` on `Ω`.
Junk-free, seminorm-only. -/
def homogeneousWspENorm (μ : Measure E) (Ω : Opens E) (p : ℝ≥0∞) (s : ℝ) (f : E → F) : ℝ≥0∞ :=
  if Int.fract s = 0 then homogeneousWkpENorm μ Ω p ⌊s⌋₊ f
  else if ∃ D, HasWeakFTaylorSeriesUpTo μ Ω ⌊s⌋₊ f D then
    fracDiffENorm μ Ω p (Int.fract s)
      (fun x => FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω ⌊s⌋₊ f x))
  else ⊤

end Homogeneous

/-! ### Conditions on domains and translation estimates -/

section Domains

open Metric

variable {E : Type*} [NormedAddCommGroup E]

/-- **Uniform interior shift property** of a set `Ω`: there are `R` and `ρ₀ > 0` such that for
every `0 < ρ ≤ ρ₀`, every point `x ∈ Ω` lies within `R ρ` of the centre `y` of a closed ball
`closedBall y ρ ⊆ Ω`. Bounded convex sets with nonempty interior and bounded Lipschitz domains
have it. -/
def HasUniformInteriorShift (Ω : Set E) : Prop :=
  ∃ R ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ x ∈ Ω, ∃ y, closedBall y ρ ⊆ Ω ∧ ‖x - y‖ ≤ R * ρ

variable [MeasurableSpace E] {G : Type*} [NormedAddCommGroup G]

/-- **Translation estimate with ball room**, of Hölder order `θ`, exponent `p`, room constant `L`
and size `M`: for every measurable `B ⊆ U`, every `h` with `B + h ⊆ U` and every ball
`closedBall c r` (`r > 0`) with `B + closedBall c r ⊆ U`, `‖c‖ ≤ L r` and `‖h‖ ≤ L r`,
`∫_B ‖g(x + h) - g(x)‖ᵖ dμ ≤ r^{θp} Mᵖ`. It holds with `M` a multiple of the Gagliardo seminorm
`[g]_{W^{θ,p}(U)}` (`PDEResLib.hasBallTranslationEstimate_fracDiffENorm`), and replaces the
`W^{1,p}` translation estimate in cone-averaging arguments. -/
def HasBallTranslationEstimate (μ : Measure E) (U : Set E) (g : E → G) (p : ℝ≥0∞) (θ L : ℝ)
    (M : ℝ≥0∞) : Prop :=
  ∀ (B : Set E) (h c : E) (r : ℝ), MeasurableSet B → 0 < r → B ⊆ U → (∀ x ∈ B, x + h ∈ U) →
    (∀ x ∈ B, ∀ b ∈ closedBall c r, x + b ∈ U) → ‖c‖ ≤ L * r → ‖h‖ ≤ L * r →
    ∫⁻ x in B, ‖g (x + h) - g x‖ₑ ^ p.toReal ∂μ ≤
      ENNReal.ofReal (r ^ (θ * p.toReal)) * M ^ p.toReal

end Domains

end PDEResLib
