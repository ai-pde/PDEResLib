import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.Collision.ScaledCollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.Evolution.ScaledLinearEvolution
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.Evolution.SemilinearIteration
/-! # Local solution of the nonlinear energy equation in Section 3 -/
open MeasureTheory PDEResLib
open scoped ENNReal
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
local notation "S" => smoothCollisionCore
local notation "D" => phaseCollisionNorm
/-- The fixed-weight nonlinear energy equation has a small solution on a
prescribed finite horizon, with a data threshold depending on the horizon.
The linearized form and the nonlinear source use the same equivalent
Hilbert norm. -/
theorem exists_localFixedEnergySolution {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ)
    {n : ℕ} (hn : 6 ≤ n) {ℓ : ℝ} (hℓ : 3 / 2 + 2 * s + γ < ℓ) :
    ∃ (c : PhaseMultiIndex 3 3 → ℝ) (hc : ∀ a, 0 < c a),
      let wt := scalePhaseWeight c hc (fun _ => ContinuousWeight.bracketRpow (Vel 3) ℓ)
      let H := PhaseSobolevSpace (I n n) wt
      let W := PhaseDissipationSpace K (I n n) wt
      let core (f : S) := scaleDissipation c hc (fixedDissipationCore hK n ℓ f)
      ∃ (L₁ L₂ : W →L[ℝ] W →L[ℝ] ℝ) (Γ : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ),
        (∀ f g : S, L₁ (core f) (core g) = ∑ a : Ix (I n n), c a.val ^ 2 *
          FixedCollisionInput.first.energyComponentCore hK a.val ℓ f g) ∧
        (∀ f g : S, L₂ (core f) (core g) = ∑ a : Ix (I n n), c a.val ^ 2 *
          FixedCollisionInput.second.energyComponentCore hK a.val ℓ f g) ∧
        (∀ f g h : S, Γ (core f) (core g) (core h) = ∑ a : Ix (I n n), c a.val ^ 2 *
          collisionFixedComponentCore hK a.val ℓ f g h) ∧
        ∀ {T cap : ℝ}, 0 < T → 0 < cap →
          ∃ P : LinearEvolutionData (FixedTest n ℓ s γ) W H,
            P.T = T ∧ P.incWH = PhaseDissipationSpace.toEnergy ∧
            P.ι = (scaleEnergy c hc).comp (fixedTestToEnergy n ℓ s γ) ∧
            (∀ u v, -P.skewForm v (P.ι u) =
              @inner ℝ _ _ (scaleEnergy c hc (fixedTransport n ℓ s γ u)) (P.ι v)) ∧
            (∀ t u v, P.gardingForm t u v = (L₁ + L₂) u (P.incVW v)) ∧
            ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ r ≤ cap ∧
              ∀ u₀ : FixedEnergy n ℓ, ‖u₀‖ ≤ δ →
                ∃ u : Lp W 2 P.μ,
                  P.IsWeakSolution (scaleEnergy c hc u₀) (fun t => Γ (u t) (u t)) u ∧
                  phaseTimeEnergySize P.μ u ≤ ENNReal.ofReal r := by
  have hl : 0 ≤ ℓ := by linarith [show 0 < γ + 2 * s from hhard]
  obtain ⟨c, hc, L₁, L₂, h₁, h₂, _, _, hP⟩ := exists_scaledLinearEvolutionData hK (n := n) hl
  obtain ⟨C, hC, Γ, hΓ, hCore⟩ := exists_scaledFixedCollisionForm hK hhard hn hℓ c hc
  refine ⟨c, hc, L₁, L₂, Γ, h₁, h₂, hCore, fun {T cap} hT hcap => ?_⟩
  obtain ⟨P, hPT, hInc, _, hι, _, _, hSk, hForm⟩ := hP hT
  have hBound (f g h) : ‖Γ f g h‖ ≤
      C * (‖f.toEnergy‖ * D g + D f * ‖g.toEnergy‖) * D h := by
    refine (hΓ f g h).trans ?_
    rw [mul_assoc C]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ hC) (norm_nonneg _)
    exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  obtain ⟨δ, r, hδ, hr, hrcap, hSol⟩ := exists_semilinearEnergySolution P hInc Γ hC hcap hBound
  let E := scaleEnergy c hc («I» := I n n)
    (w := fun _ => ContinuousWeight.bracketRpow (Vel 3) ℓ)
  let δ₀ := δ / (‖E‖ + 1)
  have hδ₀ : 0 < δ₀ := div_pos hδ (by positivity)
  refine ⟨P, hPT, hInc, hι, hSk, hForm, δ₀, r, hδ₀, hr, hrcap, fun u₀ hu₀ => ?_⟩
  have hSmall : ‖E u₀‖ ≤ δ := by
    refine (E.le_opNorm u₀).trans ((mul_le_mul_of_nonneg_left hu₀ (norm_nonneg _)).trans ?_)
    dsimp only [δ₀]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  exact hSol (E u₀) hSmall
end KineticTheory.Boltzmann.AMUXY.AA
