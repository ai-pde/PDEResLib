import PDEResearchLib.Toolkit.FunctionSpaces.BMO.Hardy.MeanZero
import PDEResearchLib.Toolkit.MeasureTheory.Dyadic.CalderonZygmundDecomposition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Atomic decomposition of `L²` functions by iterated Calderón–Zygmund decompositions

Let `h` be a bounded real function supported in the cube `Q₀ = cube 0 R`, `R = 2^k`, with `∫ h = 0`.
We show that `h` is a sum of bounded mean-zero pieces on cubes, `h = Σ_i φ_i`, with
`Σ_i B_i |Q_i| ≤ C(n, R) ‖h‖₂`, where `|φ_i| ≤ B_i` on the cube `Q_i`. Stated for an abstract
size functional `P` (`AtomicGauge`: controlled on bounded mean-zero pieces, subadditive, countably
subadditive over disjoint dyadic pieces), this gives `‖h‖_{H¹} ≤ C ‖h‖₂` for the atomic Hardy
space (`AtomicGauge.le_sqrt_integral_sq`).

## Proof

For heights `l_j = 2^j l₀` let `g_j` be the Calderón–Zygmund good part of `h` at height `l_j`
(pde_ai's `CalderonZygmund.goodPart`, real part; `czGood`). Then `|g_j| ≤ 2^n l_j`, `g_j = h` for
`l_j ≥ ‖h‖_∞`, and `g_0` is a bounded mean-zero function on `cube 0 (2R)` when `l₀ ≥ ⨍_{Q₀} |h|`.
The Calderón–Zygmund cubes at height `l_{j+1}` refine those at height `l_j`, so
`g_{j+1} − g_j` vanishes off the cubes `Q` at height `l_j` and has mean zero on each of them, with
`|g_{j+1} − g_j| ≤ 3 · 2^n l_j`. Finally `|Q| ≤ l_j^{−2} ∫_Q h²` for a Calderón–Zygmund cube
(`l_j |Q| < ∫_Q |h| ≤ l_j |Q| / 2 + (2 l_j)^{−1} ∫_Q h²`), so the pieces at height `l_j` have total
size `≲ l_j^{−1} ∫ h²`, a geometric series in `j`. With `l₀ = (∫ h² / |Q₀|)^{1/2}` the total is
`≲ R^{n/2} ‖h‖₂`.
-/

open MeasureTheory Set CalderonZygmund
open scoped ENNReal

noncomputable section

namespace BMO

variable {n : ℕ}

/-! ### The real good part -/

variable {h : EuclideanSpace ℝ (Fin n) → ℝ} {l : ℝ}

/-! ### Nesting and location of the Calderón–Zygmund cubes -/

/-! ### Size of the Calderón–Zygmund cubes -/

/-! ### Atomic gauges -/

/-- A size functional `P f X` ("`f` has size at most `X`") which is at most `B (2r)ⁿ` on functions
bounded by `B` with mean zero on `cube c r`, subadditive, monotone, insensitive to null sets, and
countably subadditive over disjoint dyadic pieces. The atomic `H¹` norm is the example. -/
structure AtomicGauge (P : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ → Prop) : Prop where
  /-- For every `φ c r B`, if `BddMeanZero φ c r B`, then `P φ (B * (2 * r) ^ n)`. -/
  piece : ∀ φ c r B, BddMeanZero φ c r B → P φ (B * (2 * r) ^ n)
  /-- Adding two functions adds their admissible bounds. -/
  add : ∀ f g X Y, P f X → P g Y → P (f + g) (X + Y)
  /-- The bound is preserved by almost-everywhere equality of functions and by increasing the
  bound. -/
  mono : ∀ f g X Y, f =ᵐ[volume] g → X ≤ Y → P f X → P g Y
  /-- For an integrable function supported on a pairwise disjoint family of dyadic cubes, summable
  bounds on its restrictions give a bound on the whole function by their sum. -/
  tsum : ∀ (S : Set (DyadicCube n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) (X : DyadicCube n → ℝ),
    S.PairwiseDisjoint DyadicCube.set → Integrable f → (∀ x, (∀ Q ∈ S, x ∉ Q.set) → f x = 0) →
    (∀ Q ∈ S, P (Q.set.indicator f) (X Q)) → Summable (fun Q : S => X Q) →
    P f (∑' Q : S, X Q)

namespace AtomicGauge

variable {P : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ → Prop}

/-- The zero function has zero cost in every atomic gauge. -/
theorem zero (hP : AtomicGauge P) : P 0 0 := by
  simpa using hP.piece 0 0 1 0 ⟨one_pos, aestronglyMeasurable_const, by simp,
    ae_of_all _ fun _ => by simp, by simp⟩

/-- The atomic gauge of a finite sum is bounded by the sum of the component costs. -/
theorem sum_range (hP : AtomicGauge P) {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {X : ℕ → ℝ}
    (h : ∀ j, P (f j) (X j)) (K : ℕ) :
    P (∑ j ∈ Finset.range K, f j) (∑ j ∈ Finset.range K, X j) := by
  induction K with
  | zero => simpa using hP.zero
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact hP.add _ _ _ _ ih (h K)

end AtomicGauge

end BMO
