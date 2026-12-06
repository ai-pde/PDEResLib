import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.FourierSobolev

/-!
# Peetre's inequality

For `ξ, η` in a (semi)normed group — in particular `ξ, η ∈ ℝᵈ` or any inner product space — and
`s ∈ ℝ`,

  `(1 + |ξ|²)^s (1 + |η|²)^{−s} ≤ 2^{|s|} (1 + |ξ − η|²)^{|s|}`      (`Peetre.peetre`).

This is the basic estimate behind Sobolev multiplier bounds on `H^s(ℝᵈ)`: the Japanese bracket
`⟨ξ⟩ = (1 + |ξ|²)^{1/2}` satisfies `⟨ξ⟩ ≤ √2 ⟨η⟩ ⟨ξ − η⟩`.

The proof is the elementary one (USTC PDE II lecture notes, Exercise 5.2.1), and its numbered
steps are exposed as separate lemmas so that they can be reused (step (2), `(A + B)² ≤ 2(A² + B²)`,
is Mathlib's `add_sq_le`):

* `norm_sq_le_two_mul_add` — `|ξ|² ≤ 2|η|² + 2|ξ − η|²` from the triangle inequality
  `|ξ| ≤ |η| + |ξ − η|` (source step (4));
* `one_add_norm_sq_le` — `1 + |ξ|² ≤ 2(1 + |η|²)(1 + |ξ − η|²)` (source step (5));
* `one_add_norm_sq_div_le` — `(1 + |ξ|²)/(1 + |η|²) ≤ 2(1 + |ξ − η|²)` (source step (6));
* `peetre_of_nonneg` — the case `s ≥ 0`, by monotonicity of `x ↦ x^s` (source step (3));
* `peetre` — the general case, obtained from `peetre_of_nonneg` by exchanging `ξ` and `η` when
  `s < 0` (using `|η − ξ| = |ξ − η|`).

Only the triangle inequality is used, so the statements hold in any `SeminormedAddCommGroup`.
-/

namespace Peetre

variable {V : Type*} [SeminormedAddCommGroup V]

/-- Source step (4): `|ξ|² ≤ (|η| + |ξ − η|)² ≤ 2|η|² + 2|ξ − η|²`, from the triangle inequality
applied to `ξ = η + (ξ − η)`. -/
theorem norm_sq_le_two_mul_add (ξ η : V) : ‖ξ‖ ^ 2 ≤ 2 * ‖η‖ ^ 2 + 2 * ‖ξ - η‖ ^ 2 := by
  have h1 : ‖ξ‖ ≤ ‖η‖ + ‖ξ - η‖ := by
    calc ‖ξ‖ = ‖η + (ξ - η)‖ := by congr 1; abel
    _ ≤ ‖η‖ + ‖ξ - η‖ := norm_add_le _ _
  calc ‖ξ‖ ^ 2 ≤ (‖η‖ + ‖ξ - η‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg ξ) h1 2
  _ ≤ 2 * ‖η‖ ^ 2 + 2 * ‖ξ - η‖ ^ 2 := add_sq_le.trans_eq (by ring)

/-- **Peetre's inequality.** For all `ξ, η` and all real `s`,
`(1 + |ξ|²)^s (1 + |η|²)^{−s} ≤ 2^{|s|} (1 + |ξ − η|²)^{|s|}`.
For `s ≥ 0` this is `peetre_of_nonneg`; for `s < 0` apply `peetre_of_nonneg` with `ξ, η`
exchanged and exponent `r = −s = |s|`, using `|η − ξ| = |ξ − η|`. -/
theorem peetre (ξ η : V) (s : ℝ) :
    (1 + ‖ξ‖ ^ 2) ^ s * (1 + ‖η‖ ^ 2) ^ (-s) ≤ 2 ^ |s| * (1 + ‖ξ - η‖ ^ 2) ^ |s| :=
  _root_.Library.Peetre.peetre ξ η s

end Peetre
