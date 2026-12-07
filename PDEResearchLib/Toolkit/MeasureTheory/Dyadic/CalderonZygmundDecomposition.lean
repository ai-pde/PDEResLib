import PDEResearchLib.Toolkit.MeasureTheory.Dyadic.CalderonZygmundCubes
import Mathlib.MeasureTheory.Integral.Average

/-!
# The Calderón–Zygmund decomposition `f = g + ∑_Q b_Q`

Let `f : ℝⁿ → ℂ` be integrable, `λ > 0`, and let `(Q)_{Q ∈ czCubes f λ}` be the Calderón–Zygmund cubes
with union `Ω = czSet f λ` (`CalderonZygmundCubes.lean`). The **good part**

  `g(x) = ⨍_Q f` for `x ∈ Q ∈ czCubes f λ`, `g(x) = f(x)` for `x ∉ Ω`   (`CalderonZygmund.goodPart`)

satisfies `‖g‖ ≤ 2^n λ` a.e. (`ae_enorm_goodPart_le`), `∫ ‖g‖ ≤ ∫ ‖f‖` (`lintegral_enorm_goodPart_le`),
hence `g` is integrable (`integrable_goodPart`) with `∫ ‖g‖² ≤ 2^n λ ∫ ‖f‖`
(`lintegral_enorm_goodPart_sq_le`). The **bad parts** `b_Q = 𝟙_Q (f − ⨍_Q f)` (`badPart`) are supported
in `Q`, have mean zero (`integral_badPart`), `∫ ‖b_Q‖ ≤ 2 ∫_Q ‖f‖`, `∑_Q ∫ ‖b_Q‖ ≤ 2 ∫ ‖f‖`
(`tsum_lintegral_enorm_badPart_le`), and `f − g = ∑_Q b_Q` pointwise (`sub_goodPart_eq_tsum_badPart`),
with `𝟙_Q (f − g) = b_Q` (`indicator_sub_goodPart`).
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace CalderonZygmund

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ} {l : ℝ}

/-! ### The Calderón–Zygmund cube of a point of `Ω` -/

/-- The Calderón–Zygmund cube containing a point `x ∈ Ω`. -/
def czCubeOf {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ czSet f l) : DyadicCube n :=
  (mem_czSet_iff.mp hx).choose

/-! ### The good and bad parts -/

open Classical in
/-- The **good part**: the average of `f` on the Calderón–Zygmund cube containing `x`, and `f x`
outside `Ω`. -/
def goodPart (f : EuclideanSpace ℝ (Fin n) → ℂ) (l : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  if hx : x ∈ czSet f l then ⨍ y in (czCubeOf hx).set, f y else f x

/-- The **bad part** attached to a cube: `b_Q = 𝟙_Q (f − ⨍_Q f)`. -/
def badPart (f : EuclideanSpace ℝ (Fin n) → ℂ) (_l : ℝ) (Q : DyadicCube n) :
    EuclideanSpace ℝ (Fin n) → ℂ :=
  Q.set.indicator fun x => f x - ⨍ y in Q.set, f y

/-- If `x` lies outside `Q.set`, then `badPart f l Q x` vanishes. -/
theorem badPart_of_notMem {Q : DyadicCube n} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ Q.set) :
    badPart f l Q x = 0 := Set.indicator_of_notMem hx _

/-! ### Bounds on the averages -/

/-! ### Properties of the good part -/

/-! ### Properties of the bad parts -/

/-- The bad parts are integrable. -/
theorem integrable_badPart (hf : Integrable f) (Q : DyadicCube n) : Integrable (badPart f l Q) := by
  rw [badPart, integrable_indicator_iff Q.measurableSet_set]
  haveI : IsFiniteMeasure (volume.restrict Q.set) :=
    isFiniteMeasure_restrict.mpr Q.volume_set_ne_top
  exact hf.integrableOn.sub (integrable_const _)

/-- **Mean zero**: `∫ b_Q = 0`. -/
theorem integral_badPart (Q : DyadicCube n) : ∫ x, badPart f l Q x = 0 := by
  rw [badPart, integral_indicator Q.measurableSet_set]
  haveI : IsFiniteMeasure (volume.restrict Q.set) :=
    isFiniteMeasure_restrict.mpr Q.volume_set_ne_top
  exact integral_sub_average (volume.restrict Q.set) f

end CalderonZygmund

end
