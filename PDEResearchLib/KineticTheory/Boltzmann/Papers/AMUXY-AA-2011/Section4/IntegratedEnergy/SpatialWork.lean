import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.IntegratedEnergy.WeightedWork
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Nonlinear.ConservationTest
/-! # The spatial energy estimate (4.7) -/
open Finset MeasureTheory PDEResLib
open scoped ENNReal
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "W" => FixedDissipation
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
local notation "D" => phaseCollisionNorm
/-- The nonlinear envelope in the combined energy estimate. -/
def fixedEnergyEnvelope {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hℓ : 0 ≤ ℓ) (u : W K n ℓ) : ℝ :=
  spatialDissipationSum hK (spatialDissipationRestriction hK (fun _ _ => hℓ) u) ^ 2 +
    ∑ b, fixedSelectedDissipation hK hℓ b u
/-- The spatial linearized diagonal dissipates the microscopic part. For the quadratic term all
positive spatial derivatives are controlled by the spatial dissipation. At order zero this uses
conservation, which removes the macroscopic part of the test. -/
theorem exists_fixedSpatialWork_le {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) (hℓ : 0 ≤ ℓ) (hn : 0 < n)
    (F : (a : Ix (I n 0)) → FixedComponentForms hK ℓ 0 (spatialInclusion a)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ u : W K n ℓ,
      let R := spatialDissipationRestriction hK (N := n) (M := n)
        (p := fun _ => ℓ) (fun _ _ => hℓ) u
      (∑ a : Ix (I n 0), ((F a).Q u u (R.plainComponent a) -
        (F a).L .first u (R.plainComponent a) - (F a).L .second u (R.plainComponent a))) +
        c * spatialMicroscopicDissipation R ≤ C * ‖u.toEnergy‖ * fixedEnergyEnvelope hK hℓ u := by
  obtain ⟨c, hc, hd⟩ := exists_hardMicroscopicCoercivity hK hhard
  let a₀ : Ix (I n 0) := ⟨0, (I n 0).zero_mem⟩
  have hN (a : Ix (I n 0)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W K n ℓ,
      let R := spatialDissipationRestriction hK (N := n) (M := n)
        (p := fun _ => ℓ) (fun _ _ => hℓ) u
      (F a).Q u u (R.plainComponent a) ≤ C * ‖u.toEnergy‖ * fixedEnergyEnvelope hK hℓ u := by
    obtain ⟨C, hC, h⟩ := exists_fixedNonlinearWork_le hK hℓ hn (F a)
    suffices ∃ B : ℝ, 0 ≤ B ∧ ∀ u : W K n ℓ,
        let R := spatialDissipationRestriction hK (N := n) (M := n)
          (p := fun _ => ℓ) (fun _ _ => hℓ) u
        ∃ v : PlainCollisionGraph K, (F a).Q u u (R.plainComponent a) = (F a).Q u u v ∧
          D v ≤ B * spatialDissipationSum hK R by
      obtain ⟨B, hB, he⟩ := this
      refine ⟨C * (1 + B ^ 2), by positivity, fun u => ?_⟩
      obtain ⟨v, hv, hD⟩ := he u
      dsimp only
      rw [hv]
      let E := fixedEnergyEnvelope hK hℓ u
      have hS := pow_le_pow_left₀ (norm_nonneg _) hD 2
      change D v ^ 2 ≤ _ at hS
      have hE : 0 ≤ (∑ b, fixedSelectedDissipation hK hℓ b u) :=
        sum_nonneg fun _ _ => sq_nonneg _
      have he' : D v ^ 2 + E ≤ (1 + B ^ 2) * E := by
        dsimp only [E, fixedEnergyEnvelope]
        nlinarith only [hS, mul_nonneg hE (sq_nonneg B)]
      calc
        _ ≤ ‖(F a).Q u u v‖ := le_abs_self _
        _ ≤ C * ‖u.toEnergy‖ * (D v ^ 2 + E) := by
          simpa only [E, fixedEnergyEnvelope, add_assoc] using h u v
        _ ≤ _ := (mul_le_mul_of_nonneg_left he' (mul_nonneg hC (norm_nonneg _))).trans_eq (by ring)
    by_cases ha : a = a₀
    · subst a
      refine ⟨1, zero_le_one, fun u => ?_⟩
      intro R
      let m := spatialMicroPart hK R
      have hv := fixedZeroCollision_macro_eq_zero hK hhard hℓ (F a₀) u
      have he : R.plainComponent a₀ = m.plainComponent a₀ +
          (spatialMacroPart hK R).plainComponent a₀ := by
        let P₀ := PhaseDissipationSpace.plainComponentCLM (K := K)
          (w := fun _ => ContinuousWeight.bracketRpow (Vel 3) 0) a₀
        change P₀ R = P₀ m + P₀ (spatialMacroPart hK R)
        rw [← map_add, show m + spatialMacroPart hK R = R from sub_add_cancel _ _]
      refine ⟨m.plainComponent a₀, ?_, ?_⟩
      · rw [he, map_add, show (F a₀).Q u u ((spatialMacroPart hK R).plainComponent a₀) = 0
          from hv, add_zero]
      · rw [one_mul]
        exact ((phaseCollisionNorm_plainComponent m a₀).le.trans
          (PiLp.norm_apply_le _ _)).trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)
    · have hpos : spatialPartIndex a.val ≠ 0 := fun h => ha (Subtype.ext (by
        funext i
        cases i with
        | inl j => exact congrFun h j
        | inr j =>
          exact Nat.eq_zero_of_le_zero ((single_le_sum (f := fun k : Fin 3 => a.val (.inr k))
            (fun _ _ => Nat.zero_le _) (mem_univ j)).trans a.property.2)))
      obtain ⟨B, hB, he⟩ := hK.exists_spatialComponentCollisionNorm_le a hpos
      exact ⟨B, hB, fun u => ⟨_, rfl, he _⟩⟩
  choose C hC hB using hN
  refine ⟨c, ∑ a, C a, hc, sum_nonneg fun a _ => hC a, fun u => ?_⟩
  intro R
  rw [spatialMicroscopicDissipation, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_mul]
  refine sum_le_sum fun a _ => ?_
  have h₁ := fixedSpatialDerivative_eq_plain hK (hhard.trilinear_range hK) hℓ (spatialInclusion a)
    (Nat.eq_zero_of_le_zero a.property.2) .first ((F a).L .first) ((F a).linear_core .first)
    u (R.plainComponent a)
  have h₂ := fixedSpatialDerivative_eq_plain hK (hhard.trilinear_range hK) hℓ (spatialInclusion a)
    (Nat.eq_zero_of_le_zero a.property.2) .second ((F a).L .second) ((F a).linear_core .second)
    u (R.plainComponent a)
  rw [spatialRestriction_plainComponent hK hℓ] at h₁ h₂
  rw [h₁, h₂]
  linarith only [hB a u, hd (R.plainComponent a)]
end KineticTheory.Boltzmann.AMUXY.AA
