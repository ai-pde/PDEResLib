import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Time.SpatialMomentSource
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Time.SchwartzMomentPrimitive
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Transport.MacroMomentSystem

/-!
# Time primitives for the thirteen moment equations of the local solution

Each equation of (6.3) comes from testing (6.1) with `e*_j` and integrating in `v` (p. 990). For the
weak solution this gives, for each of the thirteen dual Gaussian tests, a scalar spacetime weak
equation. This file converts it into a time primitive in `L²(ℝ³_x)`: the total moment `(g(t), e*)`
equals its initial value plus the time integral of the source `−∇_x·(flux) + l + h` predicted by the
Boltzmann equation.

## Main results

* `moment_ae_primitive_of_velocityMomentTests`: the primitive on any energy space that restricts to
  the spatial graph.
* `spatialNonlinearWeakSolution_moment_ae_primitive`: the primitives for the local spatial solution.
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
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "m" => velocityMoment (volume : Measure V)

/-- At order zero, the spatial pairing of the moment source with `η` is the sum of the flux, the
linearized and the quadratic moments paired with `η`, in the form of the physical moment equation.
-/
private theorem integral_spatialMomentSource_zero {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (h₀ : (∑ j : Fin 3, (0 : Fin 3 → ℕ) j) < N) (i : MacroMomentIdx)
    (u : W K N) {η : V → ℝ} (hη : MemLp η 2 volume) :
    let ψ := macroMomentDual i
    let g := u.toEnergy.representative
    let φ (z : Phase) := η z.1 * ψ z.2
    (∫ x, η x * hK.spatialMomentSource hsoft hγ hN h₀ i u x) =
      -(∫ x, η x * spatialFluxDivergence u ψ 0 x) -
      physicalLinearizedPairing K g φ + physicalPhaseCollision K g g φ := by
  intro ψ g φ
  let j : Ix (derivativeOrders N 0) := ⟨0, (derivativeOrders N 0).zero_mem⟩
  let F := spatialFluxDivergenceCLM ψ h₀ u
  let L := hK.linearizedSpatialMomentCLM hγ ψ j u
  let Q := hK.quadraticDualMomentCLM hsoft hγ hN j i u u
  have hEq : hK.spatialMomentSource hsoft hγ hN h₀ i u = -F + L + Q := by
    simp only [IsPowerLawNonCutoff.spatialMomentSource, momentSpatialIndex_zero, ψ, j, F, L, Q]
  have hG : Measurable g ∧ MemLp g 2 volume ∧ sliceDissipation K g ≠ ⊤ := by
    change Measurable u.toEnergy.representative ∧ MemLp u.toEnergy.representative 2 volume ∧
      sliceDissipation K u.toEnergy.representative ≠ ⊤
    rw [← rawSpatialField_eq_representative]
    exact ⟨rawSpatialField_measurable _, rawSpatialField_finite _⟩
  have hF := spatialFluxDivergenceCLM_apply_ae u ψ h₀
  have hL := hK.linearizedSpatialMomentCLM_zero_ae hγ ψ u
  have hQ := (hK.quadraticDualMomentCLM_ae hsoft hγ hN j i u u).trans
    (hK.differentiatedCollisionMoment_zero_ae hγ ψ u u)
  have hF' : (∫ x, η x * F x) = ∫ x, η x * spatialFluxDivergence u ψ 0 x :=
    integral_congr_ae (hF.mono fun x hx => congrArg (η x * ·) hx)
  have hL' : (∫ x, η x * L x) = -physicalLinearizedPairing K g φ := by
    rw [hK.physicalLinearizedPairing_eq_microscopicMoment hγ hG.1 hG.2.1 hG.2.2 hη ψ, neg_neg]
    exact integral_congr_ae (hL.mono fun x hx => congrArg (η x * ·) hx)
  have hQ' : (∫ x, η x * Q x) = physicalPhaseCollision K g g φ := by
    rw [hK.physicalPhaseCollision_eq_integral_moment hγ hG.1 hG.1 hG.2.1 hG.2.1
      hG.2.2 hG.2.2 η ψ]
    exact integral_congr_ae (hQ.mono fun x hx => congrArg (η x * ·) hx)
  have hI₁ : Integrable (fun x => η x * -(F x)) volume := hη.integrable_mul (Lp.memLp F).neg
  have hI₂ : Integrable (fun x => η x * L x) volume := hη.integrable_mul (Lp.memLp L)
  have hI₃ : Integrable (fun x => η x * Q x) volume := hη.integrable_mul (Lp.memLp Q)
  rw [hEq]
  have hS : (∫ x, η x * (-F + L + Q : Z) x) =
      ∫ x, (η x * -(F x) + η x * L x) + η x * Q x := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (-F + L) Q, Lp.coeFn_add (-F) L, Lp.coeFn_neg F]
      with x hx hy hz
    simp only [hx, hy, hz, Pi.add_apply, Pi.neg_apply, mul_add]
  have hI : (∫ x, η x * -(F x) + η x * L x + η x * Q x) =
      ((∫ x, η x * -(F x)) + ∫ x, η x * L x) + ∫ x, η x * Q x :=
    (integral_add (hI₁.add hI₂) hI₃).trans
      (congrArg (· + ∫ x, η x * Q x) (integral_add hI₁ hI₂))
  rw [hS, hI, hQ', hL']
  simp only [mul_neg, integral_neg, hF', sub_eq_add_neg]

/-- The physical scalar moment equation determines its primitive on
any energy space that restricts to the spatial collision graph. -/
theorem moment_ae_primitive_of_velocityMomentTests
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) {T M : ℝ}
    (hT : 0 < T) {u₀ : H N} {u : ℝ → W K N} (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 T)))
    (hM : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ‖(u t).toEnergy‖ ≤ M) (i : MacroMomentIdx)
    (hTest : ∀ η : 𝓢(ℝ × V, ℝ), (∀ t ≥ T, ∀ x, η (t, x) = 0) →
      VelocityMomentTestIdentity K T u₀.representative (fun t => (u t).toEnergy.representative)
        η (macroMomentDual i)) :
    let ψ := macroMomentDual i
    let j : Ix (derivativeOrders N 0) := ⟨0, (derivativeOrders N 0).zero_mem⟩
    let h₀ : (∑ j : Fin 3, (0 : Fin 3 → ℕ) j) < N := by simp; omega
    let q (t : ℝ) := spatialMomentCLM ψ j (u t)
    let r (t : ℝ) := hK.spatialMomentSource hsoft hγ hN h₀ i (u t)
    let q₀ := spatialEnergyMomentCLM ψ j u₀
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), q t = q₀ + ∫ s in 0..t, r s := by
  intro ψ j h₀ q r q₀
  have hq : MemLp q 2 (volume.restrict (Set.Ioo 0 T)) := (spatialMomentCLM ψ j).comp_memLp' hu
  have hr : MemLp r 2 (volume.restrict (Set.Ioo 0 T)) := hK.memLp_spatialMomentSource hsoft hγ hN
    h₀ i hu hM
  have hQ (t : ℝ) : (q t : V → ℝ) =ᵐ[volume] m (u t).toEnergy.representative ψ := by
    have h := spatialMomentCLM_apply_ae (u t) ψ h₀.le
    simpa only [spatialMomentDerivative_zero, momentSpatialIndex_zero] using h
  apply ae_eq_moment_primitive_of_schwartz_tests hT (hq.integrable one_le_two)
    (hr.integrable one_le_two) hQ (fun _ => EventuallyEq.rfl)
    (spatialEnergyMomentCLM_zero_apply_ae u₀ ψ)
  intro η hη
  have h := hTest η hη
  unfold VelocityMomentTestIdentity at h
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_)) h
  have hηL : MemLp (fun x => η (t, x)) 2 volume := (schwartzTimeSlice η t).memLp 2 volume
  have hR := integral_spatialMomentSource_zero hK hsoft hγ hN h₀ i (u t) hηL
  dsimp only at hR ⊢
  rw [hR, weakMomentTransport_eq_fluxDivergence (u t) (by omega)]
  ring

/-- The weak equation gives the time primitives of the thirteen total
moments. Their sources are computed on the same spatial solution graph. -/
theorem spatialNonlinearWeakSolution_moment_ae_primitive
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
    {u₀ : H N} {u : ℝ → W K N} (hu : MemLp u 2 P.μ) {M : ℝ}
    (hM : ∀ᵐ t ∂P.μ, ‖(u t).toEnergy‖ ≤ M)
    (hF : MemLp (fun t => Γ (u t) (u t) - L₂ (u t)) 2 P.μ)
    (hSol : P.IsWeakSolution u₀ (fun t => Γ (u t) (u t) - L₂ (u t)) u)
    (hT : 0 < P.T) (i : MacroMomentIdx) :
    let ψ := macroMomentDual i
    let j : Ix (derivativeOrders N 0) := ⟨0, (derivativeOrders N 0).zero_mem⟩
    let h₀ : (∑ j : Fin 3, (0 : Fin 3 → ℕ) j) < N := by simp; omega
    let q (t : ℝ) := spatialMomentCLM ψ j (u t)
    let r (t : ℝ) := hK.spatialMomentSource hsoft hγ hN h₀ i (u t)
    let q₀ := spatialEnergyMomentCLM ψ j u₀
    ∀ᵐ t ∂P.μ, q t = q₀ + ∫ s in 0..t, r s := by
  exact moment_ae_primitive_of_velocityMomentTests hK hsoft hγ hN hT hu hM i
    (fun η hη => spatialNonlinearWeakSolution_velocityMoment hK hsoft hγ hN P L₁ L₂ Γ hP
      h₁ h₂ hΓ hu hF hSol η hη (macroMomentDual i))

end KineticTheory.Boltzmann.AMUXY.JFA
