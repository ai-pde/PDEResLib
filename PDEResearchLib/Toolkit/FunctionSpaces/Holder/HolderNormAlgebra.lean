import PDEResearchLib.Toolkit.FunctionSpaces.Holder.HolderSeminorm
import PDEResearchLib.Toolkit.FunctionSpaces.Holder.Library.HolderSpaces

/-!
# Algebra of Hölder norms: sums, products, boundary values

For the extended-real Hölder quantities of `HolderSeminorm` (`supENorm`, `holderSeminorm γ`,
`holderENorm γ = supENorm + holderSeminorm γ`) on a set `A` of a metric space we record:

* `le_supENorm`, `supENorm_le`, `supENorm_le_holderENorm`, `holderSeminorm_le_holderENorm`;
* `supENorm_add_le`, `supENorm_sub_le`, `holderSeminorm_add_le`, `holderSeminorm_sub_le`,
  `holderENorm_add_le`, `holderENorm_sub_le` — subadditivity (triangle inequality);
* `supENorm_mul_le`, `holderSeminorm_mul_le`, `holderENorm_mul_le` — the **Hölder product
  inequality** `‖fg‖_{C^{0,γ}(A)} ≤ ‖f‖_{C^{0,γ}(A)} ‖g‖_{C^{0,γ}(A)}` (with constant `1` for the
  norm `‖·‖_{C⁰} + [·]_γ`);
* `enorm_le_supENorm_of_continuousOn_closure` — for `u` continuous on `Ā`, the values of `u` on
  `Ā` (in particular on `∂A`) are bounded by `sup_A |u|`.
-/

open ENNReal Filter Topology

namespace HolderSpace

section SupNorm

variable {X : Type*} {A : Set X} {u v : X → ℝ}

end SupNorm

variable {X : Type*} [MetricSpace X] {A : Set X} {γ : ℝ} {u v : X → ℝ}

/-! ### Subadditivity -/

/-! ### The Hölder product inequality -/

/-! ### Boundary values of continuous functions -/

end HolderSpace
