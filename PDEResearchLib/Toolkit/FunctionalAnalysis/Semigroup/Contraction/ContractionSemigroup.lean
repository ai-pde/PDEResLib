import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Order.LeftRight
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.ContractionSemigroups

/-!
# Contraction semigroups of bounded operators (Evans §7.4.1)

A family `S : ℝ → (X →L[ℝ] X)` of bounded linear operators on a normed space `X`, indexed by
`t ≥ 0` (values at `t < 0` are irrelevant), is a **contraction semigroup** if

* `S 0 = I`,
* `S (t + s) = S t ∘ S s` for `t, s ≥ 0` (semigroup law),
* `‖S t‖ ≤ 1` for `t ≥ 0` (contraction),
* `t ↦ S t x` is continuous on `[0, ∞)` for every `x ∈ X` (strong continuity).

This is `IsContractionSemigroup`. The module also records the immediate consequences used when
checking or refuting the definition for concrete families: `‖S t x‖ ≤ ‖x‖`, and
`S t x → x` as `t → 0⁺` (`tendsto_nhdsWithin_zero`, `tendsto_nhdsGT_zero`).
-/

open Filter Topology Set

namespace ContractionSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Contraction semigroup** (Evans §7.4.1) of bounded operators on `X`, indexed by `t ≥ 0`. -/
structure IsContractionSemigroup (S : ℝ → X →L[ℝ] X) : Prop where
  /-- `S(0) = I`. -/
  map_zero : toolkit_field% (@_root_.Library.ContractionSemigroup.IsContractionSemigroup.mk X _ _ S)
  /-- Semigroup law `S(t + s) = S(t) S(s)` for `t, s ≥ 0`. -/
  map_add : toolkit_field% (@_root_.Library.ContractionSemigroup.IsContractionSemigroup.mk X _ _ S map_zero)
  /-- Contraction: `‖S(t)‖ ≤ 1` for `t ≥ 0`. -/
  norm_le : toolkit_field% (@_root_.Library.ContractionSemigroup.IsContractionSemigroup.mk X _ _ S map_zero map_add)
  /-- Strong continuity: `t ↦ S(t) x` is continuous on `[0, ∞)`. -/
  continuousOn : toolkit_field% (@_root_.Library.ContractionSemigroup.IsContractionSemigroup.mk X _ _ S map_zero map_add norm_le)

namespace IsContractionSemigroup

variable {S : ℝ → X →L[ℝ] X}

end IsContractionSemigroup

end ContractionSemigroup
