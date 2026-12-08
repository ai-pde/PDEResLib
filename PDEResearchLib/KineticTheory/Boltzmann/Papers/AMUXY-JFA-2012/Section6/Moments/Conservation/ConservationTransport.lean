import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Transport.FluxIntegration
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Conservation.ConservedMoments

/-!
# The conserved spatial moments of AMUXY JFA (2012)

Testing (6.1) with `μ^{1/2}`, `vᵢ μ^{1/2}` and `|v|² μ^{1/2}` times a spatial factor kills the
linearized and nonlinear collision terms, by conservation. What remains are the local conservation
laws for the five hydrodynamic moments, the rows `μ^{1/2}`, `vᵢ μ^{1/2}` of (6.3) before the
macro–micro splitting. This file derives them for the local spatial solution.

## Main results

* `conservedMoment_of_velocityMomentTest`: the collision terms drop out of the physical moment
  identity.
* `spatialNonlinearWeakSolution_conservedMoment`: the conservation equations.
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

/-- Conservation removes the two collision terms from the physical
moment identity, independent of the energy space used by the solver. -/
theorem conservedMoment_of_velocityMomentTest {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {N : ℕ} (hN : 1 ≤ N) {T : ℝ} {u₀ : H N} {u : ℝ → W K N}
    (η : 𝓢(ℝ × V, ℝ)) (i : HydroIdx 3)
    (hTest : VelocityMomentTestIdentity K T u₀.representative
      (fun t => (u t).toEnergy.representative) η (macroBasisSchwartz i)) :
    let ψ := macroBasisSchwartz i
    let g (t : ℝ) := (u t).toEnergy.representative
    (∫ t, -(∫ x, fderiv ℝ η (t, x) (1, 0) * m (g t) ψ x) +
      (∫ x, η (t, x) * spatialFluxDivergence (u t) ψ 0 x) ∂volume.restrict (Set.Ioo 0 T)) =
      ∫ x, η (0, x) * m u₀.representative ψ x := by
  intro ψ g
  have hψ : (ψ : V → ℝ) = macroProj 0 1 (macroBasis 0 1 i) := by
    funext v
    rw [macroProj_macroBasis one_pos (by decide : 0 < 3), macroBasisSchwartz_apply]
  have hgM (t : ℝ) : Measurable (g t) := by
    change Measurable (u t).toEnergy.representative
    rw [← rawSpatialField_eq_representative]
    exact rawSpatialField_measurable _
  have hg (t : ℝ) : MemLp (g t) 2 volume ∧ sliceDissipation K (g t) ≠ ⊤ := by
    change MemLp (u t).toEnergy.representative 2 volume ∧
      sliceDissipation K (u t).toEnergy.representative ≠ ⊤
    rw [← rawSpatialField_eq_representative]
    exact rawSpatialField_finite _
  have he := hTest
  unfold VelocityMomentTestIdentity at he
  let φ (t : ℝ) (z : Phase) := η (t, z.1) * ψ z.2
  change (∫ t, -weakMomentTransport (g t) η ψ t + physicalLinearizedPairing K (g t) (φ t) -
    physicalPhaseCollision K (g t) (g t) (φ t) ∂(volume.restrict (Set.Ioo 0 T))) = _ at he
  rw [← he]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    obtain ⟨hL, hQ⟩ := hK.physicalCollisionMoments_eq_zero hγ (hgM t) (hg t).1 (hg t).2
      (fun x => η (t, x)) ψ hψ
    change physicalLinearizedPairing K (g t) (φ t) = 0 at hL
    change physicalPhaseCollision K (g t) (g t) (φ t) = 0 at hQ
    dsimp only
    rw [hL, hQ, add_zero, sub_zero, weakMomentTransport_eq_fluxDivergence (u t) (by omega),
      neg_sub]
    abel

/-- Testing against the normalized collision invariants gives the
conservation equations of the five hydrodynamic moments. -/
theorem spatialNonlinearWeakSolution_conservedMoment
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
    (η : 𝓢(ℝ × V, ℝ)) (hη : ∀ t ≥ P.T, ∀ x, η (t, x) = 0) (i : HydroIdx 3) :
    let ψ := macroBasisSchwartz i
    let g (t : ℝ) := (u t).toEnergy.representative
    (∫ t, -(∫ x, fderiv ℝ η (t, x) (1, 0) * m (g t) ψ x) +
      (∫ x, η (t, x) * spatialFluxDivergence (u t) ψ 0 x) ∂P.μ) =
      ∫ x, η (0, x) * m u₀.representative ψ x := by
  exact conservedMoment_of_velocityMomentTest hK hγ (by omega) η i
    (spatialNonlinearWeakSolution_velocityMoment hK hsoft hγ hN P L₁ L₂ Γ hP h₁ h₂ hΓ
      hu hF hSol η hη (macroBasisSchwartz i))

end KineticTheory.Boltzmann.AMUXY.JFA
