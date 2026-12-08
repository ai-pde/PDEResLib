import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Nonlinear.MacroTrilinear
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Tests.DerivativeCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Energy.HardCollisionNorm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Projection.MacroGraphLift
/-! # The nonlinear source contribution to (4.7) and (4.8) -/
open MeasureTheory PDEResLib
open scoped ENNReal
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "D" => phaseCollisionNorm
local notation "X" => smoothCollisionCore
local notation "W" => FixedDissipation
local notation "P" => PlainCollisionGraph
/-- The differentiated nonlinear source has one small energy factor and one dissipation factor.
The purely Gaussian inputs contribute a spatial derivative of their coefficients, and every
other term contains a microscopic collision norm. The same bound works at both test weights. -/
theorem exists_fixedNonlinearComponent_bounds {K : CollisionKernel 3} {s γ ℓ r : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) (hn : 6 ≤ n)
    (hℓ : 3 / 2 + 2 * s + γ < ℓ) (hr₀ : 0 ≤ r) (hr : r ≤ ℓ)
    (a : PhaseDerivativeIndex (derivativeOrders n n)) :
    let hp : ∀ b ∈ (derivativeOrders n 0).indices, 0 ≤ (fun _ => ℓ) b :=
      fun _ _ => hr₀.trans hr
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∃ Q : W K n ℓ →L[ℝ] W K n ℓ →L[ℝ] P K →L[ℝ] ℝ,
      (∀ f g h : X, Q (fixedDissipationCore hK n ℓ f) (fixedDissipationCore hK n ℓ g)
        (hK.smoothGraphLinear 0 0 0 h) = fixedDerivativeCollisionCore hK a r f g h) ∧
      (∀ u v z, ‖Q u v z‖ ≤ A * ‖u.toEnergy‖ * D v * D z) ∧
      ∀ (u : W K n ℓ) (z : P K),
        let uₓ := spatialDissipationRestriction hK hp u
        let m : W K n ℓ := weightedMicroPart hK hp u
        ‖Q u u z‖ ≤ C * ‖u.toEnergy‖ *
          (D m + (spatialMacroCoefficientGradient uₓ).toReal) * D z := by
  intro hp
  obtain ⟨C, hC, Q, hQ, hCore⟩ := exists_fixedDerivativeCollisionForm hK hhard hn hℓ hr a
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by
    have hz : 0 < γ + 2 * s := hhard
    linarith
  obtain ⟨B, hB, hQQ⟩ := exists_hardProjectedTrilinearMacro_le hK hβ (by omega)
    (hr₀.trans hr) hr₀ a Q (fun f g h => hCore f g h)
  obtain ⟨A, hA, hP⟩ := exists_weightedMacroPart_norm_le hK hp (M := n)
  obtain ⟨J, hJ, hD⟩ := exists_hardEnergyNorm_le_collisionNorm hK hhard
  let R := spatialEnergyRestriction (M := n) hp
  refine ⟨C + C * J * A + B * ‖R‖, C, by positivity, hC, Q, hCore, hQ, fun u z => ?_⟩
  intro uₓ m
  let p : W K n ℓ := weightedMacroPart hK hp u
  let E := ‖u.toEnergy‖
  let G := (spatialMacroCoefficientGradient uₓ).toReal
  have he : p + m = u := by
    change p + (u - p) = u
    abel
  have hm : 0 ≤ D m := norm_nonneg _
  have hz : 0 ≤ D z := norm_nonneg _
  have hG : 0 ≤ G := ENNReal.toReal_nonneg
  have hE₀ : 0 ≤ E := norm_nonneg _
  have hSplit : Q u u z = Q u m z + Q m p z + Q p p z := by
    calc
      _ = Q u (p + m) z := congrArg (fun v => Q u v z) he.symm
      _ = Q u p z + Q u m z := by rw [map_add, add_apply]
      _ = _ := by
        rw [show Q u p z = Q p p z + Q m p z by
          rw [← he, map_add, add_apply, add_apply]]
        ring
  have h₁ : ‖Q u m z‖ ≤ C * E * D m * D z := hQ _ _ _
  have hpD : D p ≤ A * E := ((le_add_of_nonneg_left (norm_nonneg p.toEnergy)) :
    D p ≤ ‖p.toEnergy‖ + D p).trans (hP u)
  have h₂ : ‖Q m p z‖ ≤ C * J * A * E * D m * D z := by
    refine (hQ _ _ _).trans ?_
    calc
      _ ≤ C * (J * D m) * (A * E) * D z := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left (hD m) hC) hpD
            (norm_nonneg _) (by positivity)) hz
      _ = _ := by ring
  have h₃ : ‖Q p p z‖ ≤ B * ‖R‖ * E * G * D z := by
    have hE : ‖uₓ.toEnergy‖ ≤ ‖R‖ * E := by
      rw [spatialDissipationRestriction_toEnergy]
      exact R.le_opNorm u.toEnergy
    refine (hQQ u z).trans ?_
    calc
      _ ≤ B * (‖R‖ * E) * G * D z :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hB) hG) hz
      _ = _ := by ring
  rw [hSplit]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans ?_
  have h₄ : 0 ≤ (C + C * J * A) * E * G * D z := by positivity
  have h₅ : 0 ≤ B * ‖R‖ * E * D m * D z := by positivity
  nlinarith only [h₄, h₅]
/-- The differentiated nonlinear source has one small energy factor and one dissipation factor.
The purely Gaussian inputs contribute a spatial derivative of their coefficients, and every
other term contains a microscopic collision norm. The same bound works at both test weights. -/
theorem exists_fixedNonlinearComponent_le {K : CollisionKernel 3} {s γ ℓ r : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) (hn : 6 ≤ n)
    (hℓ : 3 / 2 + 2 * s + γ < ℓ) (hr₀ : 0 ≤ r) (hr : r ≤ ℓ)
    (a : PhaseDerivativeIndex (derivativeOrders n n)) :
    let hp : ∀ b ∈ (derivativeOrders n 0).indices, 0 ≤ (fun _ => ℓ) b :=
      fun _ _ => hr₀.trans hr
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Q : W K n ℓ →L[ℝ] W K n ℓ →L[ℝ] P K →L[ℝ] ℝ,
      (∀ f g h : X, Q (fixedDissipationCore hK n ℓ f) (fixedDissipationCore hK n ℓ g)
        (hK.smoothGraphLinear 0 0 0 h) = fixedDerivativeCollisionCore hK a r f g h) ∧
      ∀ (u : W K n ℓ) (z : P K),
        let uₓ := spatialDissipationRestriction hK hp u
        let m : W K n ℓ := weightedMicroPart hK hp u
        ‖Q u u z‖ ≤ C * ‖u.toEnergy‖ *
          (D m + (spatialMacroCoefficientGradient uₓ).toReal) * D z := by
  intro hp
  obtain ⟨C, A, hC, hA, Q, hCore, _, hQ⟩ :=
    exists_fixedNonlinearComponent_bounds hK hhard hn hℓ hr₀ hr a
  exact ⟨C, hC, Q, hCore, hQ⟩
end KineticTheory.Boltzmann.AMUXY.AA
