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
  change ‖S t‖ ≤ 1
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
  set T := ofIsometryGroup hS
  have hgenAt : ∀ z : D, T.HasGenAt z (A z) := fun z ↦ by
    have hd := hgen.hasDerivAt 0 z
    rw [hS.map_zero, hasDerivAt_iff_tendsto_slope] at hd
    refine (hd.mono_left (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hh ↦ hh.ne'))).congr
      fun h ↦ ?_
    simp [slope, T, ofIsometryGroup, hS.map_zero]
  have hDsub : ∀ z : D, (z : E) ∈ T.generator.domain := fun z ↦
    T.mem_domain_of_hasGenAt (hgenAt z)
  have hGA : ∀ z : D, T.generator ⟨z, hDsub z⟩ = A z := fun z ↦
    T.generator_eq_of_hasGenAt _ (hgenAt z)
  have hT : T.IsBound 1 0 := ofIsometryGroup_isBound hS
  have hdom : T.generator.domain = D := by
    refine le_antisymm (fun x hx ↦ ?_) fun z hz ↦ hDsub ⟨z, hz⟩
    obtain ⟨z, hz⟩ := hR 1 one_ne_zero ((1 : ℝ) • x - T.generator ⟨x, hx⟩)
    set w : T.generator.domain := ⟨x, hx⟩ - ⟨z, hDsub z⟩
    have hw0 : (1 : ℝ) • (w : E) - T.generator w = 0 := by
      rw [LinearPMap.map_sub, hGA, Submodule.coe_sub, smul_sub,
        show (1 : ℝ) • x - (1 : ℝ) • (z : E) - (T.generator ⟨x, hx⟩ - A z)
          = ((1 : ℝ) • x - T.generator ⟨x, hx⟩) - ((1 : ℝ) • (z : E) - A z) by abel, hz,
        sub_self]
    have hw : (w : E) = 0 := by
      have := T.resolvent_smul_sub_generator hT zero_lt_one w
      rw [hw0] at this
      rw [← this]; simp [resolvent]
    rw [Submodule.coe_sub] at hw
    have hxz : x = z := sub_eq_zero.1 hw
    rw [hxz]; exact z.property
  refine LinearPMap.ext hdom fun ⦃x⦄ ⦃hf⦄ ⦃hg⦄ ↦ ?_
  exact hGA ⟨x, hg⟩

end C0Semigroup
