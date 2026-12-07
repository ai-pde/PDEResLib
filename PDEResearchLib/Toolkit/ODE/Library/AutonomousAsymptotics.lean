import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Order.IntermediateValue
import PDEResearchLib.Toolkit.ODE.Library.ODEMethods
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Connected.Clopen

/-! ## L291: Long-time behaviour of autonomous ODEs: Barbalat lemmas, Lyapunov functions and periodic orbits, equilibrium barriers, global flows of Lipschitz fields -/

/-!
# Long-time behaviour of autonomous ODEs

* Barbalat-type lemmas (`ODE`): `abs_sub_le_mul_abs_sub_of_hasDerivAt` (a derivative bound `M`
  is a Lipschitz bound); `tendsto_atTop_zero_of_lipschitz_of_hasDerivAt_le_neg_mul_sq` and its
  `atBot` mirror (a Lipschitz `f` with `E' ≤ −c f²` for an energy `E` bounded below/above tends to
  `0` at `±∞`); `tendsto_deriv_atTop_zero_of_tendsto_of_lipschitz` and its `atBot` mirror
  (Barbalat's lemma: `g → L` and `g'` Lipschitz force `g' → 0`).
* Lyapunov functions exclude periodic orbits: `ODE.Periodic.apply_eq_of_antitone` (an antitone
  periodic function is constant), `ODE.deriv_eq_zero_of_periodic_of_nonpos`.
* Equilibrium barriers for forward solutions on `[t₀, T)`: `ODE.hasDerivAt_of_forward_Ico`,
  `ODE.continuousOn_Icc_of_forward_Ico`, and `ODE.ne_equilibrium_of_forward` (a forward solution
  of a `C¹` field never reaches an equilibrium it did not start at).
* Global flows: `ODEFlow.IsGlobalFlow F φ`, `ODEFlow.exists_isGlobalFlow_of_lipschitzWith`,
  `IsGlobalFlow.continuous_orbit`, the Grönwall bound `IsGlobalFlow.dist_le_of_lipschitzWith`;
  `ODE.lipschitzWith_neg_field`.
* `LocallyLipschitzODE`: `exists_lipschitzOnWith_closedBall`,
  `exists_forall_mem_closedBall_of_continuousOn` and the uniqueness theorems
  `eqOn_Icc_of_contDiff_two_sided`, `eq_of_contDiff_global`.

Twin note: `ODEFlow.IsGlobalFlow` has the fields of `Library.IsODEFlow` (L36), and
`LocallyLipschitzODE.eqOn_Icc_of_contDiff_two_sided`, `LocallyLipschitzODE.eq_of_contDiff_global`
restate `Library.ODE.eqOn_Icc_of_contDiff_two_sided`, `Library.ODE.eq_of_contDiff_global` (L19).
They are kept because the KdV–Burgers apparatus (L292) is stated with them; new code uses the
L19/L36 forms.

Reference: `PDE/Methods/ODEMethods/BarbalatLemma.lean`, `LyapunovNoPeriodic.lean`,
`LocallyLipschitzUniqueness.lean`, `EquilibriumBarrierContDiff.lean`,
`LipschitzGlobalExistenceTwoSided.lean`, `GlobalFlowRegularity.lean`.
-/

namespace Library

open Set Filter Topology

namespace ODE

end ODE

end Library

namespace Library

open Filter

namespace ODE

end ODE

end Library

namespace Library

open Set Metric
open scoped NNReal

namespace LocallyLipschitzODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

end LocallyLipschitzODE

end Library

namespace Library

open Set Filter Topology

namespace ODE

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [ProperSpace E]

end General

end ODE

end Library

namespace Library

open Set Filter Topology
open scoped NNReal

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end ODE

end Library

namespace Library

open Filter Topology Set Metric
open scoped NNReal

namespace ODEFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A global flow of `F` in the ODE sense: `φ 0 = id` and `∂_t φ_t(x) = F (φ_t x)`. -/
structure IsGlobalFlow (F : E → E) (φ : ℝ → E → E) : Prop where
  /-- For every `x`, `φ 0 x` equals `x`. -/
  init : ∀ x, φ 0 x = x
  /-- For every `t x`, the derivative of `fun s => φ s x` at `t` is `F (φ t x)`. -/
  hasDerivAt : ∀ t x, HasDerivAt (fun s => φ s x) (F (φ t x)) t

/-- **Global existence**: a globally Lipschitz field on a complete space has a global flow. -/
theorem exists_isGlobalFlow_of_lipschitzWith [CompleteSpace E] {F : E → E} {K : ℝ≥0}
    (hF : LipschitzWith K F) : ∃ φ : ℝ → E → E, IsGlobalFlow F φ := by
  choose α hα using fun x => ODE.exists_forall_hasDerivAt_of_lipschitzWith hF x 0
  exact ⟨fun t x => α x t, fun x => (hα x).1, fun t x => (hα x).2 t⟩

namespace IsGlobalFlow

variable {F : E → E} {φ : ℝ → E → E}

end IsGlobalFlow

end ODEFlow

end Library

namespace Library

open Set Filter Topology
open scoped NNReal

/-! ### Scalar autonomous ODEs: backward uniqueness and equilibrium barriers -/

namespace ODE

section Scalar

variable {f : ℝ → ℝ} {K : ℝ≥0} {X : ℝ → ℝ} {a b : ℝ}

end Scalar

end ODE

end Library
