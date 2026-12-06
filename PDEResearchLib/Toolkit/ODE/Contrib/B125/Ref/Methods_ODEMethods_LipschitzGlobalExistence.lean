import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.ODE.ExistUnique

namespace GraduateBatchB125
open _root_.Library

/-! Reference dependency of batch B125, ported from `PDE/Methods/ODEMethods/LipschitzGlobalExistence.lean`
(snapshot `../archon_harness/reference_data/source/PDE/Methods/ODEMethods/LipschitzGlobalExistence.lean`): only the declarations missing
from the Library are kept, namespaces moved under `Library`.
Reuse rationale: proof cone of the batch B125 theorems (KdV–Burgers travelling waves and the
heteroclinic bore, travelling waves of reaction–diffusion equations, periodic semilinear
comparison, semilinear entire bounds, drift and viscosity maximum principles, the Modica
estimate); it is stated on reference twins (`KdVBurgersRef`, the reference Laplacian), so it
stays in Contrib. -/

namespace Library
open _root_.Library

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

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Neighbourhood lemmas for one-sided intervals -/

/-- For `t < b`, the interval `[a, b]` is a neighbourhood of `t` within `[t, ∞)`. -/
theorem Icc_mem_nhdsWithin_Ici_of_lt {a b t : ℝ} (hat : a ≤ t) (htb : t < b) :
    Icc a b ∈ 𝓝[Ici t] t := by
  refine mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, htb, ?_⟩
  rintro s ⟨hs1, hs2⟩
  exact ⟨hat.trans hs2, hs1.le⟩

/-- For `a ≤ t < b`, the interval `[a, b]` is a neighbourhood of `t` within `[a, ∞)`. -/
theorem Icc_mem_nhdsWithin_Ici_left_of_lt {a b t : ℝ} (_hat : a ≤ t) (htb : t < b) :
    Icc a b ∈ 𝓝[Ici a] t := by
  refine mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, htb, ?_⟩
  rintro s ⟨hs1, hs2⟩
  exact ⟨hs2, hs1.le⟩

/-- A derivative within `[a, b]` at `t < b` is a derivative within `[t, ∞)`. -/
theorem hasDerivWithinAt_Ici_of_Icc {α : ℝ → E} {α' : E} {a b t : ℝ} (hat : a ≤ t) (htb : t < b)
    (h : HasDerivWithinAt α α' (Icc a b) t) : HasDerivWithinAt α α' (Ici t) t :=
  h.mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_of_lt hat htb)

/-! ### Gluing solutions of an autonomous equation -/

/-! ### Global existence for globally Lipschitz autonomous fields -/

/-! ### Uniqueness -/

/-! ### Regularity -/

end ODE

end Library

end GraduateBatchB125
