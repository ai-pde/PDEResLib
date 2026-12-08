import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Transport.MacroTransportWeak
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Linearized.LinearizedPairing

/-!
# The thirteen weak moment equations of AMUXY JFA (2012)

The macroscopic system (6.3) (p. 990): testing (6.1) with the thirteen dual Gaussian tests `e*_j` of
(6.2) gives, for the coefficients `A = (a, b, c)` of `P g`, `∇_x c = −∂_t r_c + l_c + h_c`,
`∂_t c + ∂ᵢ bᵢ = −∂_t rᵢ + lᵢ + hᵢ`, `∂ᵢ bⱼ + ∂ⱼ bᵢ = −∂_t r_{ij} + l_{ij} + h_{ij}` (`i ≠ j`),
`∂_t bᵢ + ∂ᵢ a = −∂_t r_{bᵢ} + l_{bᵢ} + h_{bᵢ}`, `∂_t a = −∂_t r_a + l_a + h_a`, with `r, l, h` as
in (6.4). This file proves the weak form of this system for the local spatial solution.

## Main results

* `spatialNonlinearWeakSolution_macroMomentSystem`: the weak macroscopic system.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "X" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex
local notation "D" => fun N => RegularizedTestSpace N 0 (fun _ => 0)
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "m" => velocityMoment (volume : Measure V)

/-- The weak spatial solution satisfies (6.3) on the thirteen Gaussian
dual tests. The linearized collision term involves only the microscopic
component, with the signs of (6.4). -/
theorem spatialNonlinearWeakSolution_macroMomentSystem
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (P : LinearEvolutionData (D N) (W K N) (H N)) {T c R : ℝ}
    (L₁ L₂ : W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (Γ : W K N →L[ℝ] W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (hP : FrozenIterationData isTransportWeight_spatial T c R L₁ Γ 0 P)
    (h₁ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₁ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.first.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (h₂ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₂ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.second.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (hΓ : ∀ f g h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      Γ (L f) (L g) (L h) = ∑ a : Ix (derivativeOrders N 0), spatialEnergyCoreTerm hK a f g h)
    {u₀ : H N} {u : ℝ → W K N} (hu : MemLp u 2 P.μ)
    (hF : MemLp (fun t => Γ (u t) (u t) - L₂ (u t)) 2 P.μ)
    (hSol : P.IsWeakSolution u₀ (fun t => Γ (u t) (u t) - L₂ (u t)) u)
    (η : 𝓢(ℝ × V, ℝ)) (hη : ∀ t ≥ P.T, ∀ x, η (t, x) = 0) (i : MacroMomentIdx) :
    let g (t : ℝ) := (u t).toEnergy.representative
    let p (t : ℝ) (x : V) := MacroCoefficients.ofVelocity (fun v => g t (x, v))
    let q (t : ℝ) := g t - phaseMacroProjection (g t)
    let ψ := macroMomentDual i
    (∫ t, -weakMacroTransport (p t) η t i - weakMomentTransport (q t) η ψ t -
      (∫ x, η (t, x) * microscopicLinearizedMoment K (q t) ψ x) -
      (∫ x, η (t, x) * collisionForm K (fun v => g t (x, v)) (fun v => g t (x, v)) ψ)
        ∂P.μ) = ∫ x, η (0, x) * m u₀.representative ψ x := by
  intro g p q ψ
  have hgM (t : ℝ) : Measurable (g t) := by
    change Measurable (u t).toEnergy.representative
    rw [← rawSpatialField_eq_representative]
    exact rawSpatialField_measurable _
  have hg (t : ℝ) : MemLp (g t) 2 volume ∧ sliceDissipation K (g t) ≠ ⊤ := by
    change MemLp (u t).toEnergy.representative 2 volume ∧
      sliceDissipation K (u t).toEnergy.representative ≠ ⊤
    rw [← rawSpatialField_eq_representative]
    exact rawSpatialField_finite _
  have he := spatialNonlinearWeakSolution_velocityMoment hK hsoft hγ hN P L₁ L₂ Γ hP h₁ h₂ hΓ
    hu hF hSol η hη ψ
  let φ (t : ℝ) (z : Phase) := η (t, z.1) * ψ z.2
  change (∫ t, -weakMomentTransport (g t) η ψ t + physicalLinearizedPairing K (g t) (φ t) -
    physicalPhaseCollision K (g t) (g t) (φ t) ∂P.μ) = _ at he
  rw [← he]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    have ha : MemLp (fun x => η (t, x)) 2 volume := (schwartzTimeSlice η t).memLp 2 volume
    have hL := hK.physicalLinearizedPairing_eq_microscopicMoment hγ (hgM t) (hg t).1 (hg t).2 ha ψ
    have hQ := hK.physicalPhaseCollision_eq_integral_moment hγ (hgM t) (hgM t)
      (hg t).1 (hg t).1 (hg t).2 (hg t).2 (fun x => η (t, x)) ψ
    change physicalLinearizedPairing K (g t) (φ t) = _ at hL
    change physicalPhaseCollision K (g t) (g t) (φ t) = _ at hQ
    dsimp only
    rw [show ψ = macroMomentDual i from rfl,
      weakMomentTransport_split_macroMicro (hgM t) (hg t).1, hL, hQ]
    change _ - _ - _ - _ = -(_ + _) + (-_) - _
    ring

end KineticTheory.Boltzmann.AMUXY.JFA
