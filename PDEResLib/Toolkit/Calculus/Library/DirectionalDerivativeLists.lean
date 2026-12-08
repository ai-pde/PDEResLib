import Mathlib

/-! ## L345: Iterated directional derivatives along direction lists and weak derivatives along direction lists on subsets of normed spaces -/

/-!
# Iterated directional derivatives and weak derivatives along a list of directions

On a real normed space `E` (in applications finite-dimensional with Lebesgue measure, e.g.
`ℝⁿ × ℝ` or `ℝ`) and with values in `𝕜 = ℝ` or `ℂ`:

* `DerivList.derivList L g = ∂_{v₁} ⋯ ∂_{vₖ} g` for `L = [v₁, …, vₖ]` (plain functions);
* `IsWeakDerivOn U f L g`: `g` is the weak derivative `∂_{v₁} ⋯ ∂_{vₖ} f` on the set `U`, tested
  against `φ ∈ C_c^∞(E, 𝕜)` with `tsupport φ ⊆ U`;
* entrance and exit: `IsWeakDerivOn.congr_ae` (only the a.e. classes on `U` matter) and
  `isWeakDerivOn_derivList` (a `C^{|L|}` function's classical `derivList` is its weak derivative).

The Library's weak-derivative predicates (`IsWeakPartialDerivOn`, `IsWeakMultiDerivU`) are
real-valued on `Fin d → ℝ` along coordinate directions; this predicate is the complex-valued (more
generally `RCLike`) one on a general normed space along arbitrary directions, needed for
Fourier-side Sobolev theory (`H1Line.IsWeakDeriv f g ↔ IsWeakDerivOn univ f [1] g`) and for mixed
tangential/normal derivatives on half-spaces.
-/

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section

namespace DerivList

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

end DerivList

namespace DerivList

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **ordered splittings** of a direction list: all pairs `(A, B)` obtained by distributing
the entries of `L` (in order) into two sublists; `splits L` has `2^|L|` entries.
Reuse rationale: the index set of the Leibniz formula `derivList_mul`. -/
def splits : List E → List (List E × List E)
  | [] => [([], [])]
  | v :: L => (splits L).map (fun ab => (v :: ab.1, ab.2)) ++
      (splits L).map (fun ab => (ab.1, v :: ab.2))

end DerivList

/-! ### Weak derivatives along a list of directions -/

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

end

end

end Library
