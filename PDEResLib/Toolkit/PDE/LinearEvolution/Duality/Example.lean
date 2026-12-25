import PDEResLib.Toolkit.PDE.LinearEvolution.Duality.Limit
import Mathlib.Analysis.Complex.Basic

/-!
# A finite-dimensional instance of the abstract linear evolution setting

The ODE `u' + i u + u = F` in `ℂ` viewed as the real plane: `V = W = H = ℂ` (as a real inner
product space), the skew form `σ(u, h) = ⟪i u, h⟫` (rotation by a right angle), the Gårding form
`b(t; u, v) = ⟪u, v⟫` (`c = 1`, `a = 0`), horizon `T = 1`. This checks that the hypotheses of
`LinearEvolutionData` are satisfiable and the interface is usable: the existence theorem
`LinearEvolutionData.exists_weak_solution` applies with any initial value and any source in
`L²(0, 1; ℂ')` (`complexRotationExample_exists_weak_solution`).
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

noncomputable section

namespace PDEResLib.LinearEvolutionData

/-- The rotation `u ↦ i u` of the real plane `ℂ`. -/
def complexRotation : ℂ →L[ℝ] ℂ :=
  Complex.I • ContinuousLinearMap.id ℝ ℂ

/-- The problem `u' + i u + u = F` on `(0, 1)` in the real plane `ℂ`. -/
def complexRotationExample : LinearEvolutionData ℂ ℂ ℂ where
  T := 1
  T_pos := one_pos
  incVW := ContinuousLinearMap.id ℝ ℂ
  incWH := ContinuousLinearMap.id ℝ ℂ
  injective := Function.injective_id
  denseRange := Function.Surjective.denseRange Function.surjective_id
  skewForm := (innerSL ℝ).comp complexRotation
  skewConst := 0
  skewConst_nonneg := le_rfl
  abs_skewForm_self_le := abs_apply_self_le_zero_of_skew fun v => by
    simp [complexRotation, Complex.inner]; ring
  gardingForm := fun _ => innerSL ℝ
  memLp_gardingForm :=
    memLp_const (μ := volume.restrict (Ioo (0 : ℝ) 1)) (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
  gardingConst := 1
  gardingConst_pos := one_pos
  gardingCoeff := 0
  integrableOn_gardingCoeff := integrableOn_zero
  gardingCoeff_nonneg := Filter.Eventually.of_forall fun _ => le_rfl
  garding := Filter.Eventually.of_forall fun _ v => by
    simp only [ContinuousLinearMap.id_apply, one_mul, Pi.zero_apply, zero_mul, sub_zero]
    exact (real_inner_self_eq_norm_sq v).ge

/-- The model problem `u' + i u + u = F`, `u(0) = u₀`, has a weak solution `u ∈ L²(0, 1; ℂ)` with
`|u(t)|² ≤ E` a.e. and `∫₀¹ |u|² ≤ E`, `E = |u₀|² + ∫₀¹ ‖F‖²`. -/
theorem complexRotationExample_exists_weak_solution (u₀ : ℂ) {F : ℝ → StrongDual ℝ ℂ}
    (hF : MemLp F 2 (volume.restrict (Ioo 0 1))) :
    ∃ u : Lp ℂ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
      complexRotationExample.IsWeakSolution u₀ F u ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        ‖u t‖ ^ 2 ≤ ‖u₀‖ ^ 2 + ∫ s in Ioo 0 1, ‖F s‖ ^ 2) ∧
      ∫ t in Ioo 0 1, ‖u t‖ ^ 2 ≤ ‖u₀‖ ^ 2 + ∫ s in Ioo 0 1, ‖F s‖ ^ 2 := by
  have hE : complexRotationExample.energyBound u₀ F = ‖u₀‖ ^ 2 + ∫ s in Ioo 0 1, ‖F s‖ ^ 2 := by
    simp [energyBound, backwardRate, complexRotationExample]
  obtain ⟨u, hu, h1, h2⟩ := complexRotationExample.exists_weak_solution u₀ hF
  rw [hE] at h1 h2
  have hc : complexRotationExample.gardingConst = 1 := rfl
  rw [hc, one_mul] at h2
  exact ⟨u, hu, h1, h2⟩

end PDEResLib.LinearEvolutionData
