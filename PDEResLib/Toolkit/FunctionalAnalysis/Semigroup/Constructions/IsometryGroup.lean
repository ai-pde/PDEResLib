import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Generation.LumerPhillips
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Generation.StoneTheorem

/-!
# The isometry group from Stone's theorem as a `C₀`-semigroup

`C0Semigroup.ofIsometryGroup`: the forward half of the isometry group produced by pde_ai's Stone
theorem (`StoneTheorem.lean`), as a real `C₀`-semigroup with `‖T t‖ ≤ 1`, with its generator.
-/

open Filter Topology Set

noncomputable section

namespace C0Semigroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The forward half `t ≥ 0` of an isometry group from pde_ai's Stone theorem. -/
def ofIsometryGroup {S : ℝ → E →L[ℝ] E} (hS : StoneTheorem.IsIsometryGroup S) :
    C0Semigroup ℝ E where
  toFun := S
  map_zero' := hS.map_zero
  map_add' s t _ _ := hS.map_add s t
  continuousOn_apply' z := (hS.continuous_apply z).continuousOn

omit [CompleteSpace E] in
/-- The semigroup of an isometry group has growth bound `M = 1`, `ω = 0`. -/
theorem ofIsometryGroup_isBound {S : ℝ → E →L[ℝ] E} (hS : StoneTheorem.IsIsometryGroup S) :
    (ofIsometryGroup hS).IsBound 1 0 := fun t _ ↦ by
  rw [zero_mul, Real.exp_zero, one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    rw [one_mul]; exact (hS.norm_apply t z).le

/-- The generator of the Stone semigroup is exactly the operator `A` on `D`. (Skew-symmetry of `A`,
needed for Stone's theorem itself, is not used here: the range condition at `λ = 1` and
`IsGeneratedBy` suffice.) -/
theorem ofIsometryGroup_generator {D : Submodule ℝ E} {A : D →ₗ[ℝ] E}
    (hR : StoneTheorem.HasResolventRange A)
    {S : ℝ → E →L[ℝ] E} (hS : StoneTheorem.IsIsometryGroup S)
    (hgen : StoneTheorem.IsGeneratedBy S A) :
    (ofIsometryGroup hS).generator = ⟨D, A⟩ := by
  refine generator_eq_of_forall_hasGenAt (ofIsometryGroup_isBound hS) zero_lt_one (fun z ↦ ?_)
    (hR 1 one_ne_zero)
  simpa [HasGenAt, ofIsometryGroup, hS.map_zero] using
    (hgen.hasDerivAt 0 z).tendsto_slope_zero_right

end C0Semigroup
