import PDEResearchLib.Toolkit.PDE.LinearEvolution.Duality.EnergyEstimate

/-!
# Exact energy balance for the spatial viscous approximation

For the viscous approximation of the framework with an exactly skew transport form, the energy
identity holds with equality: the energy at time `t` plus twice the integrated Gårding diagonal and
viscous dissipation equals the initial energy plus twice the work of the source. This is the
regularized form of the identity (6.10).

## Main results

* `viscousEnergy_exact_balance`: the exact balance.
-/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- With exactly skew transport, the regularized energy balance retains the
full signed collision diagonal and the work of the prescribed forcing. -/
theorem viscousEnergy_exact_balance
    {V W H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : LinearEvolutionData V W H) (hSkew : ∀ v, P.skewForm v (P.ι v) = 0)
    {κ : ℝ} {u₀ : H} {F : ℝ → StrongDual ℝ W} {u : ℝ → V}
    (hF : MemLp F 2 P.μ) (hu : MemLp u 2 P.μ) {M : ℝ}
    (hM : ∀ᵐ t ∂P.μ, ‖P.gardingForm t‖ ≤ M)
    (hE : P.IsViscousWeakSolution κ (innerSL ℝ) u₀ F u)
    {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    ‖P.gelfand.continuousRep 0 P.T u t‖ ^ 2 = ‖u₀‖ ^ 2 +
      2 * ∫ s in 0..t, (F s (P.incVW (u s)) -
        P.gardingForm s (P.incVW (u s)) (u s) - κ * ‖u s‖ ^ 2) := by
  have hW := P.memW_of_isViscousWeakSolution hF hu hM hE
  have h₀ := P.continuousRep_zero_of_isViscousWeakSolution hF hu hM hE
  have h := hW.norm_continuousRep_sq_eq P.T_pos ⟨le_rfl, P.T_pos.le⟩ ht
  rw [h₀] at h
  have hi (v : V) : ((innerSL ℝ) v) v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  simpa only [P.viscousDeriv_apply, hSkew, add_zero, hi] using h

end KineticTheory.Boltzmann.AMUXY.JFA
