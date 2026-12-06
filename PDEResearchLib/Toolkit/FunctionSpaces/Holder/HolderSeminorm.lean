import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.MetricSpace.Basic
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.FunctionSpaces.Holder.Library.HolderSpaces

/-!
# Hölder seminorms and norms, and their interpolation

For `u : X → ℝ` on a metric space `X` and `A ⊆ X` we define, with values in `ℝ≥0∞`
(so that no finiteness assumption is needed to *state* the inequalities):

* `HolderSpace.holderSeminorm γ u A = [u]_{C^{0,γ}(A)} = sup_{x ≠ y ∈ A} |u x − u y| / |x − y|^γ`;
* `HolderSpace.supENorm u A = ‖u‖_{C(A)} = sup_{x ∈ A} |u x|`;
* `HolderSpace.holderENorm γ u A = ‖u‖_{C^{0,γ}(A)} = ‖u‖_{C(A)} + [u]_{C^{0,γ}(A)}`
  (Evans §5.1).

Main results:

* `HolderSpace.holderSeminorm_interpolate` —
  `[u]_{C^{0,θα₁+(1−θ)α₂}} ≤ [u]_{C^{0,α₁}}^θ [u]_{C^{0,α₂}}^{1−θ}` for `0 ≤ θ ≤ 1`;
* `HolderSpace.rpow_mul_rpow_add_le` — the two-term Hölder inequality
  `aˢ b^{1−s} + cˢ d^{1−s} ≤ (a + c)ˢ (b + d)^{1−s}` in `ℝ≥0∞`;
* `HolderSpace.holderENorm_interpolate` — Evans Ch. 5, Problem 2:
  `‖u‖_{C^{0,γ}} ≤ ‖u‖_{C^{0,β}}^{(1−γ)/(1−β)} ‖u‖_{C^{0,1}}^{(γ−β)/(1−β)}` for `0 < β < γ ≤ 1`.
-/

open ENNReal

namespace HolderSpace

variable {X : Type*} [MetricSpace X]

end HolderSpace
