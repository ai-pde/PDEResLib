import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Spaces.FixedSpaces
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Spaces.ComponentScaling
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.LinearRieszLift
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.TransportTest
/-! # Physical transport tests for the scaled fixed-weight energy -/
open MeasureTheory PDEResLib
open scoped RealInnerProductSpace
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA
local notation "A" => PhaseMultiIndex 3 3
local notation "S" => smoothCollisionCore
local notation "I" => derivativeOrders
private theorem isTransportWeight_fixed (ℓ : ℝ) : IsTransportWeight (fun _ => ℓ) :=
  ⟨fun _ _ => rfl, fun _ _ _ => le_rfl⟩
/-- The auxiliary test embedding and its transport map agree with the corresponding
core operators. -/
private theorem fixedTransport_core (n : ℕ) (ℓ s γ : ℝ) (f : S) :
    let v := smoothEnergyLinear (I (n + 1) (n + 1)) (fun _ => ℓ + fixedTestShift s γ) f
    fixedTestToEnergy n ℓ s γ v = smoothEnergyLinear (I n n) (fun _ => ℓ) f ∧
    fixedTransport n ℓ s γ v = smoothEnergyLinear (I n n) (fun _ => ℓ) (phaseTransportCore f) := by
  intro v
  refine ⟨PhaseSobolevSpace.ext_ae (((fixedTestToEnergy_representative n ℓ s γ v).trans
    (smoothEnergyLinear_spec _ _ f).1).trans (smoothEnergyLinear_spec _ _ f).1.symm), ?_⟩
  let F := compactCoreSchwartz f
  let V₀ := schwartzPhaseEnergy (I (n + 1) (n + 1)) (fun _ => ℓ + 1) F
  have hv : fixedTestToRegularized n ℓ s γ v = V₀ := by
    apply PhaseSobolevSpace.ext_ae
    exact ((energyRestriction_representative _ _ v).trans (smoothEnergyLinear_spec _ _ f).1).trans
      (schwartzPhaseEnergy_representative _ _ F).symm
  change regularizedTransport (isTransportWeight_fixed ℓ)
    (fixedTestToRegularized n ℓ s γ v) = _
  rw [hv, regularizedTransport_schwartzPhaseEnergy, ← compactCoreSchwartz_phaseTransportCore]
  apply PhaseSobolevSpace.ext_ae
  exact (schwartzPhaseEnergy_representative _ _ _).trans (smoothEnergyLinear_spec _ _ _).1.symm
/-- Compact physical tests recover free transport under the component-scaled pairing. -/
theorem fixedRiesz_transport_agreement {n : ℕ} {ℓ s γ : ℝ}
    (c : A → ℝ) (hc : ∀ a, 0 < c a)
    (σ : FixedTest n ℓ s γ →L[ℝ]
      PhaseSobolevSpace (I n n) (scalePhaseWeight c hc
        (fun _ => ContinuousWeight.bracketRpow (Vel 3) ℓ)) →L[ℝ] ℝ)
    (hσ : ∀ v u,
      -σ v (scaleEnergy c hc (fixedTestToEnergy n ℓ s γ u)) =
        ⟪scaleEnergy c hc (fixedTransport n ℓ s γ u),
          scaleEnergy c hc (fixedTestToEnergy n ℓ s γ v)⟫)
    (φ : S) (v : FixedTest n ℓ s γ)
    (hφ : ∀ u, ⟪scaleEnergy c hc (fixedTestToEnergy n ℓ s γ v), scaleEnergy c hc u⟫ =
      phasePhysicalTestDual φ u)
    (u : FixedEnergy n ℓ) :
    σ v (scaleEnergy c hc u) = phasePhysicalTestDual (phaseTransportCore φ) u := by
  refine (denseRange_smoothEnergyLinear (I n n) (p := fun _ => ℓ) antitone_const).induction_on u
    (isClosed_eq ((σ v).continuous.comp (scaleEnergy c hc).continuous)
      (phasePhysicalTestDual (phaseTransportCore φ)).continuous) fun f => ?_
  obtain ⟨σ₀, _, hs₀⟩ := exists_regularizedTransportForm (N := n) (M := n)
    antitone_const (isTransportWeight_fixed ℓ)
  let V₀ := schwartzPhaseEnergy (I (n + 1) (n + 1)) (fun _ => ℓ + 1) (compactCoreSchwartz f)
  let U₀ := weightedRieszLiftLinear (N := n) (M := n) (p := fun _ => ℓ) antitone_const φ
  have hU (g : S) :
      schwartzPhaseEnergy (I n n) (fun _ => ℓ) (compactCoreSchwartz g) =
        smoothEnergyLinear (I n n) (fun _ => ℓ) g :=
    PhaseSobolevSpace.ext_ae ((schwartzPhaseEnergy_representative _ _ _).trans
      (smoothEnergyLinear_spec _ _ g).1.symm)
  have h₀ := hs₀ U₀ V₀
  have ha : σ₀ U₀ (regularizedToEnergy n n (fun _ => ℓ) V₀) =
      phasePhysicalTestDual (phaseTransportCore φ)
        (regularizedToEnergy n n (fun _ => ℓ) V₀) :=
    weightedRieszLift_transport_eq antitone_const (isTransportWeight_fixed ℓ)
      σ₀ hs₀ φ U₀ (weightedRieszLiftLinear_spec antitone_const φ) _
  rw [ha, real_inner_comm, weightedRieszLiftLinear_spec] at h₀
  simp only [V₀, regularizedToEnergy_schwartzPhaseEnergy, regularizedTransport_schwartzPhaseEnergy,
    ← compactCoreSchwartz_phaseTransportCore, hU] at h₀
  have h := hσ v (smoothEnergyLinear (I (n + 1) (n + 1))
    (fun _ => ℓ + fixedTestShift s γ) f)
  rw [(fixedTransport_core n ℓ s γ f).1, (fixedTransport_core n ℓ s γ f).2, real_inner_comm,
    hφ, ← h₀] at h
  exact neg_injective h
end KineticTheory.Boltzmann.AMUXY.AA
