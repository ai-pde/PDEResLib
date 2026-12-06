import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import PDEResearchLib.Toolkit.ODE.Contrib.B125.Ref.Methods_ODEMethods_ContinuationCriterion
import PDEResearchLib.Toolkit.ODE.Contrib.B125.Ref.Methods_ODEMethods_LipschitzGlobalExistence
import PDEResearchLib.Toolkit.ODE.FlowDifferentiability.Library.FlowDifferentiability
import PDEResearchLib.Toolkit.ODE.Library.ODEMethods

/-!
# Existence and uniqueness for ODEs: solutions in a ball, gluing, global existence

Companion to the Picard–Lindelöf theory of Mathlib (`IsPicardLindelof`,
`exists_eq_forall_mem_Icc_hasDerivWithinAt₀`, `ODE_solution_unique`), packaged in the forms the
ODE training problems need.

* `IsPicardLindelof.exists_forall_hasDerivWithinAt_Icc_mem_closedBall` — the Picard–Lindelöf
  (contraction-mapping) solution, *together with* the information that it stays in the closed
  ball `closedBall x₀ a` on which the hypotheses were verified.
* `ODE.glue_Icc` — two solutions of the autonomous equation `x' = f x` on adjacent intervals
  `[a, b]`, `[b, c]` that match at `b` glue to a solution on `[a, c]`.
* `ODE.exists_forall_hasDerivWithinAt_Icc_of_lipschitzWith`,
  `ODE.exists_forall_hasDerivWithinAt_Ici_of_lipschitzWith` — **global existence** for the
  autonomous equation `x' = f x` with a *globally* Lipschitz field: a local step of a uniform
  length `1 / (2K + 2)` (independent of the initial point) glued finitely many times.
* `ODE.eqOn_Icc_of_lipschitzWith`, `ODE.eqOn_Ici_of_lipschitzWith` — uniqueness for globally
  Lipschitz fields (Grönwall, `ODE_solution_unique`).
* `ODE.eqOn_Icc_of_continuousOn_hasDerivAt_Ioo` — uniqueness on `[a, b]` for solutions that are
  merely continuous on `[a, b]` and differentiable on the open interval `(a, b)`, for a field
  Lipschitz on bounded sets (a limiting argument `ε → a⁺` in Grönwall's inequality).
* `ODE.contDiffOn_one_Ici_of_hasDerivWithinAt` — a solution of `x' = f x` on `[a, ∞)` with `f`
  continuous is `C¹` there.
-/

open Set Filter Topology Metric
open scoped NNReal

namespace IsPicardLindelof

open ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ x : E} {a r L K : ℝ≥0}

end IsPicardLindelof

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Neighbourhood lemmas for one-sided intervals -/

/-- For `a ≤ t < b`, the interval `[a, b]` is a neighbourhood of `t` within `[a, ∞)`. -/
theorem Icc_mem_nhdsWithin_Ici_left_of_lt {a b t : ℝ} (_hat : a ≤ t) (htb : t < b) :
    Icc a b ∈ 𝓝[Ici a] t :=
  _root_.GraduateBatchB125.Library.ODE.Icc_mem_nhdsWithin_Ici_left_of_lt _hat htb

/-- A derivative within `[a, b]` at `t < b` is a derivative within `[t, ∞)`. -/
theorem hasDerivWithinAt_Ici_of_Icc {α : ℝ → E} {α' : E} {a b t : ℝ} (hat : a ≤ t) (htb : t < b)
    (h : HasDerivWithinAt α α' (Icc a b) t) : HasDerivWithinAt α α' (Ici t) t :=
  _root_.GraduateBatchB125.Library.ODE.hasDerivWithinAt_Ici_of_Icc hat htb h

/-! ### Gluing solutions of an autonomous equation -/

/-! ### Global existence for globally Lipschitz autonomous fields -/

section Lipschitz

variable [CompleteSpace E] {f : E → E} {K : ℝ≥0}

end Lipschitz

/-! ### Uniqueness -/

/-! ### Regularity -/

end ODE
