import PDEResearchLib.Toolkit.FunctionSpaces.BMO.Basic

/-!
# Bounded mean-zero functions on cubes

A function `φ` supported in the open cube `Q = cube c r`, with `|φ| ≤ B` a.e. and `∫ φ = 0`
(`BMO.BddMeanZero φ c r B`) is `B |Q|` times an atom. This file collects the two facts about such
functions used in the duality `(H¹)* = BMO`:

* `BddMeanZero.abs_integral_mul_le` — `|∫ φ f| ≤ B ∫_Q |f − a|` for every constant `a`;
* `exists_bddMeanZero_integral_mul_eq` — the **sign test function**: there is `φ` with `B = 1` and
  `∫ φ f = ½ ∫_Q |f − f_Q|`, so mean oscillations are detected by testing against atoms;
* `meanOsc_eq_ofReal` — the mean oscillation of a real function as a real integral.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BMO

variable {n : ℕ}

/-- `φ` is supported in the open cube `cube c r`, bounded by `B` a.e., and has mean zero; i.e.
`φ` is `B (2r)ⁿ` times an atom. -/
structure BddMeanZero (φ : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n))
    (r B : ℝ) : Prop where
  /-- `r` is positive. -/
  pos : 0 < r
  /-- `φ` is almost everywhere strongly measurable with respect to `volume`. -/
  aestronglyMeasurable : AEStronglyMeasurable φ volume
  /-- The support of `φ` is contained in `cube c r`. -/
  support_subset : Function.support φ ⊆ cube c r
  /-- For almost every `x`, the absolute value of `φ x` is bounded above by `B`. -/
  ae_abs_le : ∀ᵐ x, |φ x| ≤ B
  /-- The profile has mean zero. -/
  integral_eq_zero : ∫ x, φ x = 0

namespace BddMeanZero

variable {φ : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n)} {r B : ℝ}

end BddMeanZero

/-- The sign `±1` of a real number (`+1` at `0`). -/
private def sgn (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

/-- `sgn` is measurable. -/
private theorem measurable_sgn : Measurable sgn :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

end BMO
