import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Energy.WeightedMixed
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Linearized.ComponentYoung
/-! # The weighted linearized coercivity hierarchy -/
open MeasureTheory PDEResLib
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
local notation "W" => FixedDissipation
local notation "P" => PlainCollisionGraph
local notation "X" => smoothCollisionCore
local notation "G" => fixedDissipationCore
local notation "D" => phaseCollisionNorm
/-- In the hard range the two linearized terms jointly control each fixed-weight component.
The losses lie in the unweighted spatial component or in strictly lower velocity orders. -/
theorem exists_fixedLinearizedComponent_coercive {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hℓ : 0 ≤ ℓ) (a : Ix (I n n))
    (B₁ B₂ : W K n ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (h₁ : ∀ f h : X, B₁ (G hK n ℓ f) (hK.smoothGraphLinear 0 0 0 h) =
      FixedCollisionInput.first.derivativeComponentCore hK a.val ℓ f h)
    (h₂ : ∀ f h : X, B₂ (G hK n ℓ f) (hK.smoothGraphLinear 0 0 0 h) =
      FixedCollisionInput.second.derivativeComponentCore hK a.val ℓ f h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W K n ℓ,
      let z := u.plainComponent a
      let l := fixedLowerCollisionNorm (velocityOrder a.val) u
      let R := if velocityOrder a.val = 0 then
        D ((restrictFixedDissipation hK hℓ u).plainComponent a) else 0
      (1 / 20 : ℝ) * D z ^ 2 ≤ B₁ u z + B₂ u z + C * (l ^ 2 + R ^ 2) := by
  obtain ⟨M, hM⟩ := exists_plainWeightedL2 (q := γ) hK (by linarith [hK.s_pos])
  obtain ⟨A, R, hA, _, hParticle⟩ := exists_hardParticleComponent_coercive hK hℓ a M hM B₁ h₁
  obtain ⟨B, hB, hMixed⟩ := exists_fixedMixedComponent_le hK a M hM B₂ h₂
  obtain ⟨δ, C, hδ, hC, hYoung⟩ := component_linearized_young (c := 1 / 10) (R := R)
    (by norm_num) hA hB
  obtain ⟨J, hJ, hAbs⟩ := exists_fixedVelocityRemainder_absorb hK hℓ hδ a M hM
  refine ⟨C * (1 + J), by positivity, fun u => ?_⟩
  intro z l r
  have he : ‖M z‖ ^ 2 ≤ δ * D z ^ 2 + J * (l ^ 2 + r ^ 2) := by
    refine (hAbs u).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hJ))
    by_cases ha : velocityOrder a.val = 0
    · change (if velocityOrder a.val = 0 then
        D ((restrictFixedDissipation hK hℓ u).plainComponent a)
        else l) ^ 2 ≤ _
      rw [if_pos ha]
      rw [show r = D ((restrictFixedDissipation hK hℓ u).plainComponent a) by
        simp only [r, if_pos ha]]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · change (if velocityOrder a.val = 0 then
        D ((restrictFixedDissipation hK hℓ u).plainComponent a)
        else l) ^ 2 ≤ _
      rw [if_neg ha]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have h := hYoung (r := J * (l ^ 2 + r ^ 2)) (by positivity)
    (hParticle u) (hMixed u z) he
  have hR : l ^ 2 + J * (l ^ 2 + r ^ 2) ≤ (1 + J) * (l ^ 2 + r ^ 2) := by
    rw [add_mul, one_mul]
    exact add_le_add (le_add_of_nonneg_right (sq_nonneg r)) le_rfl
  calc
    _ ≤ B₁ u z + B₂ u z + C * (l ^ 2 + J * (l ^ 2 + r ^ 2)) := by norm_num at h ⊢; exact h
    _ ≤ _ := by rw [mul_assoc]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hR hC)
end KineticTheory.Boltzmann.AMUXY.AA
