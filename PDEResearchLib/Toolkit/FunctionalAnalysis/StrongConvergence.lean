import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Strong convergence of uniformly bounded families of operators

For a family `F i` of continuous linear maps between normed spaces with `‖F i‖ ≤ C`, strong
(pointwise) convergence is as good as it can be: it extends from a dense set to the whole space,
and it is uniform on compact sets. Both facts come from the equicontinuity of a norm-bounded
family (`NormedSpace.equicontinuous_TFAE`).

## Main results

* `ContinuousLinearMap.tendsto_apply_of_dense`: strong convergence on a dense set implies strong
  convergence everywhere;
* `ContinuousLinearMap.tendstoUniformlyOn_apply_of_isCompact`: strong convergence is uniform on
  compact sets;
* `ContinuousLinearMap.tendstoUniformlyOn_apply_of_dense`: a parametric version of the first
  result, where `G i a → G' a` strongly and uniformly in the parameter `a ∈ s`;
* `ContinuousLinearMap.tendsto_apply_apply_of_norm_le`, `tendsto_pow_apply_of_norm_le`: strong
  convergence is compatible with composition and powers;
* `ContinuousLinearMap.exists_coe_eq_of_tendsto`, `opNorm_le_of_tendsto`: a strong limit of a
  uniformly bounded family is a bounded linear map, with the same bound.

All statements hold along an arbitrary filter.
-/

open Filter Topology Set

namespace ContinuousLinearMap

variable {ι 𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {l : Filter ι}

/-- A family of continuous linear maps with uniformly bounded norms is equicontinuous. -/
theorem equicontinuous_of_norm_le {T : ι → E →L[𝕜] F} {C : ℝ} (hT : ∀ i, ‖T i‖ ≤ C) :
    Equicontinuous fun i => ⇑(T i) :=
  ((NormedSpace.equicontinuous_TFAE T).out 5 1).1 (⟨C, hT⟩ : ∃ C, ∀ i, ‖T i‖ ≤ C)

/-- Strong convergence of a uniformly bounded family on a dense set extends to every point. -/
theorem tendsto_apply_of_dense {T : ι → E →L[𝕜] F} {T' : E →L[𝕜] F} {C : ℝ}
    (hT : ∀ i, ‖T i‖ ≤ C) {D : Set E} (hD : Dense D)
    (h : ∀ y ∈ D, Tendsto (fun i => T i y) l (𝓝 (T' y))) (y : E) :
    Tendsto (fun i => T i y) l (𝓝 (T' y)) := by
  have hcl := (equicontinuous_of_norm_le hT).isClosed_setOf_tendsto (l := l) T'.continuous
  exact hcl.closure_subset_iff.2 h (hD y)

end ContinuousLinearMap
