import PDEResLib.Toolkit.MeasureTheory.Lp.NormCongr
import Mathlib.Analysis.Distribution.TestFunction

/-!
# Weak derivatives and Sobolev spaces: definitions

The core definitions of the unified Sobolev theory of PDEResLib (design note
`meso-sobolev-core-design.pdf`, 21 November 2026). Throughout, `E` is a finite-dimensional real
normed space with its Borel σ-algebra, `μ` a measure on `E` (an additive Haar measure in all
results), `Ω : Opens E`, and `F` a real normed space. All definitions are vector-valued and
basis-free, with values in a real Banach space `F`.

## Main definitions

* `PDEResLib.HasWeakLineDeriv μ Ω f v g`: `g` is a weak derivative of `f` along `v` on `Ω`:
  `f` and `g` are locally integrable on `Ω`, and `∫_Ω (∂_v φ) • f ∂μ = -∫_Ω φ • g ∂μ` for every
  real test function `φ ∈ 𝓓(Ω, ℝ)` (Mathlib's `TestFunction`).
* `PDEResLib.HasWeakFDeriv μ Ω f Df`: `Df : E → E →L[ℝ] F` is a weak differential of `f` on `Ω`.
* `PDEResLib.MemWkp μ Ω p k f`: `f ∈ W^{k,p}(Ω; F)`: there are `D j : E → E [×j]→L[ℝ] F`
  (`j ≤ k`) with `D 0 = f`, each `D (j + 1)` the weak differential of `D j` (curried, as
  `iteratedFDeriv (j + 1)` relates to `fderiv` of `iteratedFDeriv j`), and every `D j` in `Lᵖ(Ω)`.
  This is the weak analogue of Mathlib's `HasFTaylorSeriesUpToOn`.
* `PDEResLib.frobeniusInnerWith b j A B`, `PDEResLib.frobeniusInner j A B`: the Frobenius
  (Hilbert–Schmidt) inner product of `j`-multilinear maps on an inner-product space, in an
  orthonormal basis `b`, resp. in Mathlib's `stdOrthonormalBasis`. It measures derivatives
  pointwise in the bundled Sobolev spaces.

## Implementation notes

* The value space `F` is assumed complete. Without completeness every Bochner integral with
  values in `F` is `0`, the integration-by-parts identity would hold for any pair `(f, g)`, and
  the notion would degenerate. All value spaces of interest (scalars, Hilbert and Banach spaces,
  duals, spaces of multilinear maps into a complete space) are complete.
* Local integrability is part of `HasWeakLineDeriv`, so every integral in the definition is
  genuine (no Bochner junk value), and a weak derivative is never asserted of a function that is
  not locally integrable.
* `MemWkp` uses multilinear maps of a fixed type rather than a recursion through the value space,
  so `E` and `F` may live in different universes (needed for time derivatives with values in a
  Hilbert space of an arbitrary universe).
* Membership in `W^{k,p}` does not depend on a choice of norm on `E`. The bundled normed spaces
  (in `Sobolev/Basic/Space.lean`) require an inner product on `E` (not on `F`) and measure `D j f`
  pointwise in the `ℓ²` norm of its values on an orthonormal basis of `E`, which is the Frobenius
  norm when `F` is an inner-product space (`Sobolev/Basic/Frobenius.lean`).
-/

open MeasureTheory TopologicalSpace Distributions
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- `g` is a **weak derivative of `f` along `v`** on the open set `Ω` with respect to `μ`: both are
locally integrable on `Ω`, and `∫_Ω (∂_v φ) • f ∂μ = -∫_Ω φ • g ∂μ` for every real test function
`φ ∈ 𝓓(Ω, ℝ)`. -/
def HasWeakLineDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure E) (Ω : Opens E) (f : E → F) (v : E) (g : E → F) : Prop :=
  LocallyIntegrableOn f Ω μ ∧ LocallyIntegrableOn g Ω μ ∧
    ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, fderiv ℝ φ x v • f x ∂μ = -∫ x in Ω, φ x • g x ∂μ

/-- `Df` is a **weak differential of `f`** on `Ω`: it is locally integrable on `Ω`, and for every
direction `v`, `x ↦ Df x v` is a weak derivative of `f` along `v`. -/
def HasWeakFDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure E) (Ω : Opens E) (f : E → F) (Df : E → E →L[ℝ] F) : Prop :=
  LocallyIntegrableOn Df Ω μ ∧ ∀ v : E, HasWeakLineDeriv μ Ω f v (fun x => Df x v)

/-- **`f ∈ W^{k,p}(Ω; F)`**: there are weak derivatives `D j : E → E [×j]→L[ℝ] F` up to order `k`,
with `D 0 = f`, each `D (j + 1)` the weak differential of `D j` (after currying), and every `D j`
in `Lᵖ(Ω)`. -/
def MemWkp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure E) (Ω : Opens E) (p : ℝ≥0∞) (k : ℕ) (f : E → F) : Prop :=
  ∃ D : (j : ℕ) → E → ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F,
    (∀ x, D 0 x = (continuousMultilinearCurryFin0 ℝ E F).symm (f x)) ∧
    (∀ j ≤ k, MemLp (D j) p (μ.restrict Ω)) ∧
    ∀ j < k, HasWeakFDeriv μ Ω (D j)
      (fun x => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F (D (j + 1) x))

/-! ### The real inner product of `ℝ`

Mathlib has two instances `InnerProductSpace ℝ ℝ`, `RCLike.innerProductSpace` and
`RCLike.toInnerProductSpaceReal` (at `𝕜 = ℝ`), equal only at default transparency. Type class
inference takes the first when the `RCLike` argument of the second is still unknown during
unification (inside a nested search), the second otherwise, so `InnerProductSpace ℝ ℝᵈ`
(`PiLp.innerProductSpace`, `ℝᵈ = EuclideanSpace ℝ (Fin d)`) has two values that are not
reducibly equal. The norms of the bundled Sobolev spaces take `[InnerProductSpace ℝ E]` as an
instance argument (the Frobenius norm of the differentials), which is synthesized at each use;
two copies of a structure built on the two values are then compared by unfolding the nested
`PiLp`/`Lᵖ`/`FrobeniusMultilinear` structures, and instance search times out over `ℝᵈ`. This
instance fixes the path `RCLike.toInnerProductSpaceReal` (the one found at top level). -/

/-- The real inner product of `ℝ`, `RCLike.toInnerProductSpaceReal`: a single instance path for
`InnerProductSpace ℝ ℝ` (see above). -/
instance instInnerProductSpaceRealReal : InnerProductSpace ℝ ℝ :=
  RCLike.toInnerProductSpaceReal

section Frobenius

variable {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂]

/-- The **Frobenius (Hilbert–Schmidt) inner product** of `j`-multilinear maps `E₂^j → F₂`,
computed in an orthonormal basis `b` of `E₂`: `Σ_{s : Fin j → ι} ⟪A (b ∘ s), B (b ∘ s)⟫`. It does
not depend on `b` (`frobeniusInnerWith_eq`, in `Sobolev/Basic/Frobenius.lean`). -/
def frobeniusInnerWith {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E₂) (j : ℕ)
    (A B : ContinuousMultilinearMap ℝ (fun _ : Fin j => E₂) F₂) : ℝ :=
  ∑ s : Fin j → ι, ⟪A (fun i => b (s i)), B (fun i => b (s i))⟫

/-- The canonical **Frobenius inner product**, computed in Mathlib's `stdOrthonormalBasis`. -/
def frobeniusInner (j : ℕ) (A B : ContinuousMultilinearMap ℝ (fun _ : Fin j => E₂) F₂) : ℝ :=
  frobeniusInnerWith (stdOrthonormalBasis ℝ E₂) j A B

end Frobenius

end PDEResLib
