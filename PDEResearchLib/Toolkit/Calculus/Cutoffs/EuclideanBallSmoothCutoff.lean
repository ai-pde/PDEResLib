import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Support
import PDEResearchLib.Toolkit.Calculus.Library.SteklovAverages
import PDEResearchLib.Toolkit.DeclarationCompatibility

/-!
# Smooth radial cutoffs on Euclidean balls with the gradient bound `|Dη| ≤ C/R`

For `x₀ ∈ ℝⁿ = EuclideanSpace ℝ (Fin n)` and `R > 0` the cutoff

  `η(x) = H((9 − 4‖x − x₀‖²/R²)/5)`,   `H = Real.smoothTransition`,

is `C^∞`, takes values in `[0,1]`, equals `1` on `B_R(x₀)`, vanishes outside
`closedBall x₀ (3R/2) ⊆ B_{2R}(x₀)`, and its partial derivatives satisfy
`|∂ᵢη(x)| ≤ C / R` with a constant `C` depending only on `H` (not on `n`, `x₀`, `R`):
`EuclideanBallCutoff.exists_deriv_bound`. This is the standard cutoff `η ≡ 1` on `B_R`,
`supp η ⊆ B_{2R}`, `|Dη| ≤ C/R` of Caccioppoli-type estimates.
-/

open Set Filter Topology Function
open scoped ContDiff

namespace EuclideanBallCutoff

variable {n : ℕ}

/-- The real Euclidean space of dimension `n`. -/
local notation "E" => EuclideanSpace ℝ (Fin n)
/-- The smooth transition function from zero to one. -/
local notation "H" => Real.smoothTransition

/-- The argument `g(x) = (9 − 4‖x − x₀‖²/R²)/5` of the cutoff. -/
noncomputable def arg (x₀ : E) (R : ℝ) (x : E) : ℝ :=
  toolkit_unfold% (_root_.Library.EuclideanBallCutoff.arg x₀ R x)

/-- The smooth cutoff `η = H ∘ g`: `1` on `B_R(x₀)`, `0` outside `closedBall x₀ (3R/2)`. -/
noncomputable def cutoff (x₀ : E) (R : ℝ) (x : E) : ℝ :=
  toolkit_formula% (_root_.Library.EuclideanBallCutoff.cutoff x₀ R x) presenting (
    H (arg x₀ R x))

/-- `cutoff x₀ R` is smooth. -/
theorem contDiff_cutoff (x₀ : E) (R : ℝ) : ContDiff ℝ ∞ (cutoff x₀ R) :=
  _root_.Library.EuclideanBallCutoff.contDiff_cutoff x₀ R

/-- `cutoff x₀ R x` is nonnegative. -/
theorem cutoff_nonneg (x₀ : E) (R : ℝ) (x : E) : 0 ≤ cutoff x₀ R x :=
  _root_.Library.EuclideanBallCutoff.cutoff_nonneg x₀ R x

/-- `cutoff x₀ R x` is bounded above by `1`. -/
theorem cutoff_le_one (x₀ : E) (R : ℝ) (x : E) : cutoff x₀ R x ≤ 1 :=
  _root_.Library.EuclideanBallCutoff.cutoff_le_one x₀ R x

/-- `η = 1` on the ball `B_R(x₀)`. -/
theorem cutoff_eq_one {x₀ : E} {R : ℝ} (hR : 0 < R) {x : E} (hx : x ∈ Metric.ball x₀ R) :
    cutoff x₀ R x = 1 :=
  _root_.Library.EuclideanBallCutoff.cutoff_eq_one hR hx

/-- `η = 0` outside `closedBall x₀ (3R/2)`. -/
theorem cutoff_eq_zero {x₀ : E} {R : ℝ} (hR : 0 < R) {x : E} (hx : 3 * R / 2 ≤ ‖x - x₀‖) :
    cutoff x₀ R x = 0 :=
  _root_.Library.EuclideanBallCutoff.cutoff_eq_zero hR hx

/-- If `0 < R`, then the support of `cutoff x₀ R` is contained in `Metric.closedBall x₀ (3 * R /
2)`. -/
theorem support_cutoff_subset {x₀ : E} {R : ℝ} (hR : 0 < R) :
    support (cutoff x₀ R) ⊆ Metric.closedBall x₀ (3 * R / 2) :=
  _root_.Library.EuclideanBallCutoff.support_cutoff_subset hR

/-- If `0 < R`, then the topological support of `cutoff x₀ R` is contained in `Metric.closedBall
x₀ (3 * R / 2)`. -/
theorem tsupport_cutoff_subset {x₀ : E} {R : ℝ} (hR : 0 < R) :
    tsupport (cutoff x₀ R) ⊆ Metric.closedBall x₀ (3 * R / 2) :=
  _root_.Library.EuclideanBallCutoff.tsupport_cutoff_subset hR

/-- If `0 < R`, then `cutoff x₀ R` has compact support. -/
theorem hasCompactSupport_cutoff {x₀ : E} {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (cutoff x₀ R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ _)
    (support_cutoff_subset hR)

/-- **Existence of a universal gradient constant**: there is `C ≥ 0` (depending only on the smooth
step `H`) such that `|∂ᵢ (cutoff x₀ R) x| ≤ C / R` for all `x₀`, `R > 0`, `x`, `i`. -/
theorem exists_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x₀ : E) (R : ℝ), 0 < R → ∀ (x : E) (i : Fin n),
      |fderiv ℝ (cutoff x₀ R) x (EuclideanSpace.single i (1 : ℝ))| ≤ C / R :=
  _root_.Library.EuclideanBallCutoff.exists_deriv_bound

end EuclideanBallCutoff
