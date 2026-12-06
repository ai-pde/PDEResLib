import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import PDEResearchLib.Toolkit.ODE.Library.AutonomousAsymptotics
import PDEResearchLib.Toolkit.ODE.Library.ODEMethods
import PDEResearchLib.Toolkit.ODE.Stability.Library.Stability

/-!
# Uniqueness for autonomous ODEs with a `C¹` (hence locally Lipschitz) field

For a `C¹` vector field `f : E → E` on a proper (e.g. finite-dimensional) space, solutions of
`x' = f(x)` are bounded on compact time intervals, so they live in a closed ball on which `f` is
Lipschitz; Mathlib's Grönwall-based uniqueness (`ODE_solution_unique_of_mem_Icc_right`,
`ODE_solution_unique_of_mem_Icc`) then applies.

* `LocallyLipschitzODE.exists_lipschitzOnWith_closedBall` — a `C¹` field is Lipschitz on every closed ball.
* `LocallyLipschitzODE.eqOn_Icc_of_contDiff` — **forward uniqueness** on `[a, b]`: two solutions (continuous on
  `[a, b]`, right-differentiable on `[a, b)`) with the same value at `a` agree on `[a, b]`.
* `LocallyLipschitzODE.eqOn_Icc_of_contDiff_two_sided` — uniqueness on `[a, b]` from a common value at an
  interior time.
* `LocallyLipschitzODE.eq_of_contDiff_forward` — two forward solutions on `[0, ∞)` with the same initial value
  agree on `[0, ∞)`.
* `LocallyLipschitzODE.eq_of_contDiff_global` — two global solutions agreeing at one time are equal.
-/

open Set Metric
open scoped NNReal

namespace LocallyLipschitzODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- **Two-sided uniqueness on `[a, b]`** for a `C¹` field, from a common value at an interior
time `t₀ ∈ (a, b)`. -/
theorem eqOn_Icc_of_contDiff_two_sided {f : E → E} (hf : ContDiff ℝ 1 f) {x y : ℝ → E}
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hx : ContinuousOn x (Icc a b)) (hx' : ∀ t ∈ Ioo a b, HasDerivAt x (f (x t)) t)
    (hy : ContinuousOn y (Icc a b)) (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (f (y t)) t)
    (hxy : x t₀ = y t₀) : EqOn x y (Icc a b) :=
  _root_.Library.ODE.eqOn_Icc_of_contDiff_two_sided hf ht₀ hx hx' hy hy' hxy

/-- **Uniqueness of global solutions** for a `C¹` field: two solutions on `ℝ` agreeing at one
time agree everywhere. -/
theorem eq_of_contDiff_global {f : E → E} (hf : ContDiff ℝ 1 f) {x y : ℝ → E}
    (hx : ∀ t, HasDerivAt x (f (x t)) t) (hy : ∀ t, HasDerivAt y (f (y t)) t) {t₀ : ℝ}
    (hxy : x t₀ = y t₀) : x = y :=
  _root_.Library.ODE.eq_of_contDiff_global hf hx hy hxy

end LocallyLipschitzODE
