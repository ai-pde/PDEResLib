import PDEResLib.Toolkit.PDE.LinearEvolution.Duality.Example
import PDEResLib.Toolkit.PDE.LinearEvolution.Uniqueness

/-!
# Finite-dimensional instances of the projection and uniqueness extensions

The model problem `u' + i u + u = F` in the real plane `ℂ` of `Example.lean`, now with

* a **weaker triple** `ℂ ↪ ℂ ↪ ℂ` (`complexRotationWeakerTriple`), giving uniqueness of weak
  solutions, hence well-posedness together with the existence theorem
  (`complexRotationExample_existsUnique`);
* the skew form given as a partially defined map with trivial truncations
  (`complexRotationProjected`), for which both the existence theorem with projections and the
  corresponding uniqueness theorem apply (`complexRotationProjected_existsUnique`).

This checks that the hypotheses of `WeakerTriple`, `ProjectedEvolutionData` and of the
representation of weaker tests are satisfiable and that the interfaces compose.
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace PDEResLib.LinearEvolutionData

/-- The rotation `u ↦ i u` is skew: `⟪i u, u⟫ = 0`. -/
theorem inner_complexRotation_self (u : ℂ) : ⟪complexRotation u, u⟫ = 0 := by
  simp [complexRotation, Complex.inner]
  ring

/-- The weaker triple `ℂ ↪ ℂ ↪ ℂ` for the model problem, with the same forms. -/
def complexRotationWeakerTriple : WeakerTriple ℂ ℂ ℂ complexRotationExample.T where
  incW := ContinuousLinearMap.id ℝ ℂ
  incW_injective := Function.injective_id
  inc := ContinuousLinearMap.id ℝ ℂ
  injective := Function.injective_id
  denseRange := Function.Surjective.denseRange Function.surjective_id
  skewForm := (innerSL ℝ).comp complexRotation
  skewConst := 0
  skewConst_nonneg := le_rfl
  abs_skewForm_self_le := fun w => by
    have h : ((innerSL ℝ).comp complexRotation : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) w w = 0 :=
      inner_complexRotation_self w
    simp only [ContinuousLinearMap.id_apply, h, abs_zero, zero_mul, le_refl]
  gardingForm := fun _ => innerSL ℝ
  memLp_gardingForm := memLp_const (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
  gardingConst := 1
  gardingConst_nonneg := zero_le_one
  gardingCoeff := 0
  integrableOn_gardingCoeff := integrableOn_zero
  gardingCoeff_nonneg := Eventually.of_forall fun _ => le_rfl
  garding := Eventually.of_forall fun _ w => by
    simp only [ContinuousLinearMap.id_apply, one_mul, Pi.zero_apply, zero_mul, sub_zero]
    exact (real_inner_self_eq_norm_sq w).ge

/-- The span of `univ` is dense. -/
private theorem dense_span_univ : Dense (Submodule.span ℝ (univ : Set ℂ) : Set ℂ) := by
  rw [Submodule.span_univ, Submodule.top_coe]
  exact dense_univ

/-- **Well-posedness of the model problem** `u' + i u + u = F`, `u(0) = u₀`: there is a weak
solution in `L²(0, 1; ℂ)`, and every weak solution in `L²(0, 1; ℂ)` agrees with it a.e. -/
theorem complexRotationExample_existsUnique (u₀ : ℂ) {F : ℝ → StrongDual ℝ ℂ}
    (hF : MemLp F 2 (volume.restrict (Ioo 0 1))) :
    ∃ u : Lp ℂ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
      complexRotationExample.IsWeakSolution u₀ F u ∧
      ∀ v : ℝ → ℂ, MemLp v 2 (volume.restrict (Ioo 0 1)) →
        complexRotationExample.IsWeakSolution u₀ F v → v =ᵐ[volume.restrict (Ioo 0 1)] u := by
  obtain ⟨u, hu, -, -⟩ := complexRotationExample_exists_weak_solution u₀ hF
  refine ⟨u, hu, fun v hv hsol => ?_⟩
  exact complexRotationExample.ae_eq_of_isWeakSolution complexRotationWeakerTriple
    dense_span_univ (fun φ _ => ⟨φ, fun _ => rfl, fun _ => rfl, Eventually.of_forall
      fun _ _ => rfl⟩) hv (Lp.memLp u) hsol hu

/-- The model problem with the skew form given as a partially defined map on `ℂ` (domain `ℂ`)
and trivial truncations `P N = 1`. -/
def complexRotationProjected : ProjectedEvolutionData ℂ ℂ ℂ where
  T := 1
  T_pos := one_pos
  incVW := ContinuousLinearMap.id ℝ ℂ
  incWH := ContinuousLinearMap.id ℝ ℂ
  injective := Function.injective_id
  denseRange := Function.Surjective.denseRange Function.surjective_id
  proj := fun _ => ContinuousLinearMap.id ℝ ℂ
  proj_proj := fun _ _ => rfl
  inner_proj_left := fun _ _ _ => rfl
  tendsto_proj := fun _ => tendsto_const_nhds
  projV := fun _ => LinearMap.id
  incWH_incVW_projV := fun _ _ => rfl
  skewForm := ((innerSL ℝ).comp complexRotation : ℂ →L[ℝ] StrongDual ℝ ℂ).toLinearMap.toPMap ⊤
  projV_mem_domain := fun _ _ => Submodule.mem_top
  skewForm_projV := fun _ _ _ => rfl
  exists_norm_skewForm_projV_le := fun _ =>
    ⟨‖((innerSL ℝ).comp complexRotation : ℂ →L[ℝ] StrongDual ℝ ℂ)‖, fun v => by
      exact ContinuousLinearMap.le_opNorm
        ((innerSL ℝ).comp complexRotation : ℂ →L[ℝ] StrongDual ℝ ℂ) v⟩
  skewConst := 0
  skewConst_nonneg := le_rfl
  abs_skewForm_self_le := fun d => by
    change |((innerSL ℝ).comp complexRotation : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) d d| ≤ 0 * ‖(d : ℂ)‖ ^ 2
    rw [show ((innerSL ℝ).comp complexRotation : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) d d = 0 from
      inner_complexRotation_self d, abs_zero, zero_mul]
  gardingForm := fun _ => innerSL ℝ
  memLp_gardingForm :=
    memLp_const (μ := volume.restrict (Ioo (0 : ℝ) 1)) (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
  gardingConst := 1
  gardingConst_pos := one_pos
  gardingCoeff := 0
  integrableOn_gardingCoeff := integrableOn_zero
  gardingCoeff_nonneg := Eventually.of_forall fun _ => le_rfl
  garding := Eventually.of_forall fun _ v => by
    simp only [ContinuousLinearMap.id_apply, one_mul, Pi.zero_apply, zero_mul, sub_zero]
    exact (real_inner_self_eq_norm_sq v).ge

/-- **Well-posedness through the projection version**: the model problem with the partially
defined skew form has a weak solution in `L²(0, 1; ℂ)` with `|u(t)|² ≤ E` a.e., and every weak
solution in `L²(0, 1; ℂ)` agrees with it a.e. -/
theorem complexRotationProjected_existsUnique (u₀ : ℂ) {F : ℝ → StrongDual ℝ ℂ}
    (hF : MemLp F 2 (volume.restrict (Ioo 0 1))) :
    ∃ u : Lp ℂ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
      complexRotationProjected.IsWeakSolution u₀ F u ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        ‖u t‖ ^ 2 ≤ ‖u₀‖ ^ 2 + ∫ s in Ioo 0 1, ‖F s‖ ^ 2) ∧
      ∀ v : ℝ → ℂ, MemLp v 2 (volume.restrict (Ioo 0 1)) →
        complexRotationProjected.IsWeakSolution u₀ F v →
          v =ᵐ[volume.restrict (Ioo 0 1)] u := by
  have hE : complexRotationProjected.energyBound u₀ F =
      ‖u₀‖ ^ 2 + ∫ s in Ioo 0 1, ‖F s‖ ^ 2 := by
    simp [ProjectedEvolutionData.energyBound, complexRotationProjected]
  obtain ⟨u, hu, h1, -⟩ := complexRotationProjected.exists_weak_solution u₀ (F := F) hF
  rw [hE] at h1
  refine ⟨u, hu, h1, fun v hv hsol => ?_⟩
  exact complexRotationProjected.ae_eq_of_isWeakSolution complexRotationWeakerTriple
    dense_span_univ (fun φ _ => ⟨φ, Submodule.mem_top, fun _ => rfl, fun _ => rfl,
      Eventually.of_forall fun _ _ => rfl⟩) hv (Lp.memLp u) hsol hu

end PDEResLib.LinearEvolutionData
