import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.RealPhaseInclusions
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Iteration.Contraction

/-! # The bounded high-weight lift of the lower-weight iteration limit -/

open Filter MeasureTheory Set PDEResLib WeakConv
open scoped NNReal ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

section

variable {V Y E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ν : Measure ℝ}

/-- A Cauchy sequence from (7.25) lifts at the original weight with the
uniform (L²) and essential-supremum bounds of the iteration. -/
theorem exists_iteration_lift_of_cauchy
    (L : Lp V 2 ν →L[ℝ] Y) (I : V →L[ℝ] E) {u : ℕ → Lp V 2 ν} {M δ : ℝ}
    (hu : CauchySeq fun n => L (u n)) (hM : ∀ n, ‖u n‖ ≤ M)
    (hδ : ∀ n, ∀ᵐ t ∂ν, ‖I.compLpL 2 ν (u n) t‖ ≤ δ) :
    ∃ U : Lp V 2 ν, Tendsto (fun n => L (u n)) atTop (𝓝 (L U)) ∧ ‖U‖ ≤ M ∧
      ∀ᵐ t ∂ν, ‖I.compLpL 2 ν U t‖ ≤ δ := by
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hu
  let C := (I.compLpL 2 ν) ⁻¹' aeBoundedSet ν 2 E δ
  have hC : IsClosed C := (isClosed_aeBoundedSet δ).preimage (I.compLpL 2 ν).continuous
  have hConv : Convex ℝ C := (convex_aeBoundedSet δ).linear_preimage (I.compLpL 2 ν).toLinearMap
  obtain ⟨U, hU, hUn, hUδ⟩ :=
    exists_mem_lift_of_tendsto_of_norm_le L hM hC hConv hδ hy
  exact ⟨U, hU.symm ▸ hy, hUn, hUδ⟩

end

end KineticTheory.Boltzmann.AMSY
