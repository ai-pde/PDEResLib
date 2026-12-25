import PDEResLib.Toolkit.PDE.LinearEvolution.Positivity.Limit

/-!
# A sanity instance of the positivity theorems in `L²(ν)`

The relaxation equation `u' + u = F` on `(0, 1)` in `L²(ν)`, `ν` an arbitrary measure:
`V = W = H = L²(ν)` with identity inclusions, skew form `σ = 0`, Gårding form
`b(t; u, v) = ⟪u, v⟫` (`c = 1`, `a = 0`), and the negative part `v ↦ min(v, 0)` of `L²(ν)`
(`LinearEvolutionData.l2NegPart`). All structural hypotheses of the positivity theorems are
verified (off-diagonal positivity is the orthogonality `⟪v₊, v₋⟫ = 0`), so a nonnegative initial
value and a source nonpositive on nonpositive functions give a nonnegative weak solution
(`LinearEvolutionData.l2RelaxationExample_exists_nonneg_weak_solution`).
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

noncomputable section

namespace PDEResLib.LinearEvolutionData

variable {α : Type*} [MeasurableSpace α] (ν : Measure α)

/-- The relaxation problem `u' + u = F` on `(0, 1)` in `L²(ν)`. -/
def l2RelaxationExample : LinearEvolutionData (Lp ℝ 2 ν) (Lp ℝ 2 ν) (Lp ℝ 2 ν) where
  T := 1
  T_pos := one_pos
  incVW := ContinuousLinearMap.id ℝ _
  incWH := ContinuousLinearMap.id ℝ _
  injective := Function.injective_id
  denseRange := Function.Surjective.denseRange Function.surjective_id
  skewForm := 0
  skewConst := 0
  skewConst_nonneg := le_rfl
  abs_skewForm_self_le := fun v => by simp
  gardingForm := fun _ => innerSL ℝ
  memLp_gardingForm := memLp_const (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (innerSL ℝ : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν →L[ℝ] ℝ)
  gardingConst := 1
  gardingConst_pos := one_pos
  gardingCoeff := 0
  integrableOn_gardingCoeff := integrableOn_zero
  gardingCoeff_nonneg := Filter.Eventually.of_forall fun _ => le_rfl
  garding := Filter.Eventually.of_forall fun _ v => by
    simp only [ContinuousLinearMap.id_apply, one_mul, Pi.zero_apply, zero_mul, sub_zero]
    exact (real_inner_self_eq_norm_sq v).ge

/-- The negative part `v ↦ min(v, 0)` of `L²(ν)`, for the identity inclusion. -/
def l2NegPart : NegPart (l2RelaxationExample ν).ι where
  negPart v := v ⊓ 0
  continuous_negPart := continuous_id.inf continuous_const
  negPartConst := 1
  norm_negPart_le v := by
    simpa using norm_inf_sub_inf_le_norm v 0 0
  ι_negPart _ := rfl

/-- **The relaxation equation preserves positivity**: for `u₀ ≥ 0` in `L²(ν)` and
`F ∈ L²(0, 1; L²(ν)')` with `⟨F(t), w⟩ ≤ 0` for `w ≤ 0` (a.e. `t`), the problem `u' + u = F`,
`u(0) = u₀` has a weak solution with `u(t) ≥ 0` for a.e. `t ∈ (0, 1)`. -/
theorem l2RelaxationExample_exists_nonneg_weak_solution {u₀ : Lp ℝ 2 ν} (hu₀ : 0 ≤ u₀)
    {F : ℝ → StrongDual ℝ (Lp ℝ 2 ν)} (hF : MemLp F 2 (volume.restrict (Ioo 0 1)))
    (hF0 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ w : Lp ℝ 2 ν, w ≤ 0 → F t w ≤ 0) :
    ∃ u : Lp (Lp ℝ 2 ν) 2 (volume.restrict (Ioo (0 : ℝ) 1)),
      (l2RelaxationExample ν).IsWeakSolution u₀ F u ∧
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ u t := by
  obtain ⟨u, hu, -, -, hpos⟩ := (l2NegPart ν).exists_nonneg_weak_solution
    (P := l2RelaxationExample ν) hF (fun v => by simp [l2RelaxationExample])
    (Filter.Eventually.of_forall fun t v => (L2.inner_sub_inf_zero_inf_zero v).ge)
    (fun v => (L2.inner_sub_inf_zero_inf_zero v).ge)
    (fun v => (L2.inner_sub_inf_zero_inf_zero v).ge)
    (hF0.mono fun t ht v => ht _ inf_le_right) hu₀
  exact ⟨u, hu, hpos⟩

end PDEResLib.LinearEvolutionData
