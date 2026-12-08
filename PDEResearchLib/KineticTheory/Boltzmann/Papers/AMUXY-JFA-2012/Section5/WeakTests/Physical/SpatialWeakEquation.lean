import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.SpatialLinearizedLift
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Iteration.IterationData

/-!
# The spatial weak equation on products of time and phase tests

The local spatial solution of Section 5.2 solves the framework weak equation with the summed spatial
forms. Combining `SpatialTestIdentity` (time, transport and initial terms), `SpatialLinearizedLift`
(linear terms) and `SpatialCollisionLift` (nonlinear term), this file shows that for separated tests
`θ(t) φ(x, v)` it satisfies the paper's physical weak identity, including the initial term.

## Main results

* `spatialNonlinearWeakSolution_separated_test`: the physical identity on separated tests.
-/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ContDiff RealInnerProductSpace SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "S" => 𝓢(Phase, ℝ)
local notation "X" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex
local notation "V" => fun N => RegularizedTestSpace N 0 (fun _ => 0)
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))

/-- Testing the nonlinear spatial framework equation on separated time
and Schwartz phase tests gives the physical equation including its
initial term. -/
theorem spatialNonlinearWeakSolution_separated_test
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (P : LinearEvolutionData (V N) (W K N) (H N)) {T c R : ℝ}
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
    (φ : S) {η : ℝ → ℝ} (hη : η ∈ backwardTests ℝ P.T) :
    let g (t : ℝ) := (u t).toEnergy.representative
    (∫ t in Ioo 0 P.T,
      -deriv η t * (∫ z, g t z * φ z) -
      η t * (∫ z, g t z * schwartzPhaseTransport φ z) +
      η t * (physicalLinearizedPairing K (g t) φ - physicalPhaseCollision K (g t) (g t) φ)) =
      η 0 * (∫ z, u₀.representative z * φ z) := by
  intro g
  let v := spatialBackwardTestLift N φ
  let j := P.incVW
  let F (t : ℝ) : StrongDual ℝ (W K N) := Γ (u t) (u t) - L₂ (u t)
  have hj : PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy N 0 (fun _ => 0) := by
    rw [← hP.inc_eq, ← hP.test_eq]
    rfl
  obtain ⟨hi, he⟩ := spatialWeakSolution_separated_test P hP.test_eq hP.skew_eq hSol hu φ hη
  simp only [hP.inc_eq, hP.form_eq, Pi.zero_apply, map_zero, zero_apply, sub_zero] at hi he
  have hm : MemLp (fun t => η t • j v) 2 P.μ :=
    memLp_of_continuousOn_Icc ((differentiable_of_mem_backwardTests hη).continuous.smul
      continuous_const).continuousOn
  have hfI : Integrable (fun t => η t * F t (j v)) P.μ := by
    simpa only [map_smul, smul_eq_mul] using integrable_dual_apply hF hm
  have hL := spatialEnergyLinearizedForms_eq_physical hK hsoft hγ j hj L₁ L₂ h₁ h₂
  have hG := spatialEnergyCollisionForm_eq_physical hK hsoft hγ hN j hj Γ hΓ
  have hEq (t : ℝ) : -deriv η t * (∫ z, g t z * φ z) -
      η t * (∫ z, g t z * schwartzPhaseTransport φ z) +
      η t * (physicalLinearizedPairing K (g t) φ - physicalPhaseCollision K (g t) (g t) φ) =
      (-deriv η t * (∫ z, g t z * φ z) -
        η t * (∫ z, g t z * schwartzPhaseTransport φ z) +
        η t * L₁ (u t) (j v)) - η t * F t (j v) := by
    change _ = _
    rw [← hL (u t) φ, ← hG (u t) (u t) φ]
    simp only [F, sub_apply]
    ring
  simp_rw [hEq]
  rw [integral_sub hi hfI, he]
  change _ + (∫ t, η t * F t (j v) ∂P.μ) - _ = _
  ring

end KineticTheory.Boltzmann.AMUXY.JFA
