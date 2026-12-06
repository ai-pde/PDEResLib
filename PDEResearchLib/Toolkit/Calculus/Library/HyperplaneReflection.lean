import Mathlib

/-! ## L246: Higher-order reflection across a hyperplane: `C^m` extension of functions `C^m` up to the boundary, the reflection coefficients `c_j` for the nodes `−1/j` -/

/-!
# Higher-order reflection across a hyperplane

Let `E, F` be real normed spaces, `ℓ : E →L[ℝ] ℝ` and `v : E` with `ℓ v = 1`. For finitely many
negative nodes `r j` and coefficients `c j` solving the moment conditions
`∑ j, c j * r j ^ k = 1` (`k ≤ m`), the **reflection extension**

  `reflExt ℓ v r c u x = u x` for `ℓ x ≥ 0`,   `= ∑ j, c j • u (refl ℓ v (r j) x)` for `ℓ x < 0`,

with `refl ℓ v r x = x + (r − 1) ℓ(x) v` (so `ℓ (refl ℓ v r x) = r ℓ x`), extends a function that is
`C^m` up to the hyperplane `{ℓ = 0}` to a `C^m` function (Evans §5.4).

* the gluing of one-sided Taylor expansions on two closed sets
  (`Library.hasFTaylorSeriesUpToOn_union_of_isClosed`, a Mathlib gap), with scalar multiples and
  finite sums of Taylor series (`hasFTaylorSeriesUpToOn_const_smul`, `_finset_sum`);
* the reflection `refl ℓ v r` and its basic API (`refl_apply`, `apply_refl`, `refl_refl`,
  `refl_of_apply_eq_zero`) and the moment identity `sum_smul_compContinuousLinearMap_refl`;
* the local extension theorem on reflection-stable open sets
  (`HyperplaneReflection.contDiffOn_reflExt_of_isOpen`), the global one
  (`HyperplaneReflection.contDiff_reflExt`) and the half-ball one
  (`HyperplaneReflection.contDiffOn_reflExt_ball`, Euclidean `ℝ^{m+1}`);
* the chain-rule formula below the hyperplane (`iteratedFDeriv_reflExt_of_neg`), compact support,
  and the failure of continuity when `∑ c j = 0`;
* the nodes `node m j = −1/(j+1)` and the Lagrange coefficients `coeff m` (existence, uniqueness,
  explicit formula, the cases `m = 1` and `m = 3`).

Encoding: one coordinate-free definition `reflExt ℓ v r c u` with the hyperplane data, nodes and
coefficients as plain parameters (no structure), so the Euclidean half ball (`EuclideanSpace`,
`ℓ = EuclideanSpace.proj (Fin.last m)`) and the Sobolev half-space (`Fin (d+1) → ℝ`,
`Library.HyperplaneReflection.lastProj d`) are instances of the same declarations.

Reference: `PDE/Background/CalculusMeasureTheory/`
(`HyperplaneReflectionContDiff`, `HyperplaneReflectionLocal`, `HalfBallReflectionExtension`,
`ContDiffGluing1D`) and `PDE/FunctionSpaces/SobolevSpace/HigherOrderReflectionExtension.lean`
(coefficients).
-/

section

open Set Filter Topology Finset Polynomial
open scoped ContDiff

namespace Library

section Taylor

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

end Taylor

namespace HyperplaneReflection

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The reflection `refl ℓ v r x = x + (r − 1) ℓ(x) v` across the hyperplane `{ℓ = 0}` with ratio
`r` in the direction `v`: for `ℓ v = 1` it satisfies `ℓ (refl ℓ v r x) = r ℓ x` and fixes
`{ℓ = 0}`; in coordinates `x = (x', xₙ)` with `ℓ = xₙ`, `v = eₙ` it is `(x', r xₙ)`.
Encoding: a continuous linear map (so derivatives of `u ∘ refl` are `compContinuousLinearMap`),
parametrised by the plain hyperplane data `ℓ, v`.
Reference: `HyperplaneReflection.refl`
(`PDE/Background/CalculusMeasureTheory/HyperplaneReflectionContDiff.lean`). -/
noncomputable def refl (ℓ : E →L[ℝ] ℝ) (v : E) (r : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (r - 1) • ℓ.smulRight v

/-- Defining equation of `refl`.
Reference: `HyperplaneReflection.refl_apply`. -/
theorem refl_apply (ℓ : E →L[ℝ] ℝ) (v : E) (r : ℝ) (x : E) :
    refl ℓ v r x = x + (r - 1) • (ℓ x • v) := by
  simp [refl]

variable {ι : Type*} [Fintype ι]

/-! ### The extension from the closed upper half ball of Euclidean space -/

end HyperplaneReflection

/-! ### The nodes `−1/j` and the reflection coefficients -/

namespace HyperplaneReflection

end HyperplaneReflection

end Library

end

namespace Library

namespace HyperplaneReflection

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

section EvenReflection

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

end EvenReflection

end HyperplaneReflection

end Library

/-! ### `C^m` extension from a closed quadrant

Two higher-order reflections, the first one set-relative (`contDiffOn_reflExt_inter`), extend a
function `C^m` on `[0, ∞) × [0, ∞)` to a globally `C^m` function on `ℝ²`. -/

section

open Set Filter Topology

namespace Library

namespace HyperplaneReflection

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {ι : Type*} [Fintype ι]

end HyperplaneReflection

namespace QuadrantExtension

open HyperplaneReflection

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

end QuadrantExtension

end Library

end

/-!
One-sided derivatives of a function that agrees on a set with a differentiable function.
-/

namespace Library

open Set

end Library

/-!
### Extension in time of space–time functions given on `E × [0, ∞)`

Cauchy problems posed forward in time give `u : E → ℝ → F` of class `C^m` only on the closed
half space–time `E × [0, ∞)` (one-sided derivatives at `t = 0`, the initial velocity
`derivWithin (u x) (Ici 0) 0`), while the domain-of-dependence, energy and finite-speed theorems
of L88/L196 are stated for jointly `C^m` functions on `E × ℝ` (or on an open set containing
`E × [0, ∞)`). The **time reflection extension** `timeReflExt m u` is the reflection extension
`reflExt` across the hyperplane `{t = 0}` of `E × ℝ` (`ℓ = snd`, `v = (0, 1)`, nodes `node m`,
coefficients `coeff m`), read back as a function `E → ℝ → F`:

* `contDiff_timeReflExt` — it is jointly `C^m` on `E × ℝ`;
* `timeReflExt_of_nonneg`, `timeReflExt_slice_of_nonneg` — it equals `u` for `t ≥ 0`, so its time
  slices (hence `gradient`, `Δ`, and every spatial quantity) agree with those of `u`;
* `deriv_timeReflExt_of_nonneg` — its two-sided time derivative at `t ≥ 0` is the forward
  derivative `derivWithin (u x) (Ici 0) t` of `u` (the initial velocity at `t = 0`);
* `deriv_deriv_timeReflExt_of_pos` — second time derivatives agree for `t > 0`, so the equation
  transfers.

Encoding: a definition with its transport lemmas, so that every half-space Cauchy problem calls
the global theorems by one substitution `ũ := timeReflExt 2 u` instead of building the
reflection inline.
-/

namespace Library

namespace HyperplaneReflection

open Set Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

end HyperplaneReflection

end Library
