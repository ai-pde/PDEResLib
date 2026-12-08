import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Spaces.FixedSpaces
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Balance.WeightedEnergyComparison
import PDEResearchLib.KineticTheory.Boltzmann.MacroMicro.EnergyCombination
/-! # Energy and dissipation of AA Proposition 4.1 -/
open PDEResLib
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
/-- The macroscopic-gradient and fixed-weight microscopic dissipation. -/
def hardMacroMicroDissipation {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (u : FixedDissipation K n ℓ) : ℝ :=
  let R := spatialDissipationRestriction hK (p := fun _ => ℓ) (N := n) (M := n)
    (fun _ _ => hℓ)
  (spatialMacroCoefficientGradient (R u)).toReal ^ 2 +
    phaseCollisionNorm (weightedMicroPart hK (p := fun _ => ℓ) (fun _ _ => hℓ) u) ^ 2
/-- The macroscopic-gradient and weighted microscopic dissipation are nonnegative. -/
theorem hardMacroMicroDissipation_nonneg {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (u : FixedDissipation K n ℓ) : 0 ≤ hardMacroMicroDissipation hK hℓ u := by
  unfold hardMacroMicroDissipation
  positivity
/-- The spatial interaction correction and the selected fixed-weight
components define an equivalent energy. This uses the same coordinate
projection as Part I with a constant velocity exponent. -/
theorem exists_hardEnergy_compare {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} (hn : 0 < n) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (δ r : ℝ) (hr : |r| * ‖spatialMacroInteractionBilin hn δ‖ ≤ 1 / 2)
    (η : Ix (I n n) → ℝ) (hη : ∀ a, 0 < η a) :
    let hp : ∀ a ∈ (I n 0).indices, 0 ≤ (fun _ => ℓ) a := fun _ _ => hℓ
    let R := spatialEnergyRestriction (p := fun _ => ℓ) (M := n) hp
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : FixedEnergy n ℓ,
      let E := ‖R u‖ ^ 2 + r * spatialMacroInteraction hn δ (R u) +
        ∑ a, η a * ‖weightedEnergyComponent hK hp a u‖ ^ 2
      c * ‖u‖ ^ 2 ≤ E ∧ E ≤ C * ‖u‖ ^ 2 := by
  intro hp R
  let H := PhaseSobolevSpace (I n 0) (fun _ => ContinuousWeight.bracketRpow (Vel 3) 0)
  let B := spatialMacroInteractionBilin hn δ
  let E (v : H) := ‖v‖ ^ 2 + r * B v v
  have hE (v : H) : (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ E v ∧ E v ≤ (3 / 2 : ℝ) * ‖v‖ ^ 2 := by
    have hb := ((B v).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (B.le_opNorm v) (norm_nonneg _))
    have hB : |r * B v v| ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans (by
        rw [show (‖B‖ * ‖v‖) * ‖v‖ = ‖B‖ * ‖v‖ ^ 2 by ring, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hr (sq_nonneg _))
    have he := abs_le.mp hB
    unfold E
    exact ⟨by linarith only [he.1], by linarith only [he.2]⟩
  exact exists_weightedEnergy_compare hK hp η hη E (by norm_num) hE
end KineticTheory.Boltzmann.AMUXY.AA
