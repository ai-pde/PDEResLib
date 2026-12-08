import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.SpatialCollisionLift
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Spatial.FixedInputPhysicalForm

/-!
# Physical linearized tests for the spatial energy formulation

This file converts the linear terms of the spatial energy equation into the paper's physical
linearized pairing: for a physical Schwartz test `φ` with energy lift `ψ`, the two differentiated
linearized forms evaluated on `(g, ψ)` sum to `(L g, φ)` with `L = L₁ + L₂` in physical coordinates.
As for the collision term, the proof goes through the compact smooth core and continuity.

## Main results

* `spatialEnergyLinearizedForms_eq_physical_of_ae`: the identity for any measurable representative.
* `spatialEnergyLinearizedForms_eq_physical`: the identity on the stored representative.
-/

open Filter MeasureTheory PDEResLib
open scoped SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "S" => 𝓢(Phase, ℝ)
local notation "X" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex
local notation "V" => fun N => RegularizedTestSpace N 0 (fun _ => 0)
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))

/-- The order-zero field of the spatial graph, as an element of the plain collision graph. -/
private def plainSpatialField {K : CollisionKernel 3} (N : ℕ) : W K N →L[ℝ] PlainCollisionGraph K :=
  PhaseDissipationSpace.plainComponentCLM ⟨0, (derivativeOrders N 0).zero_mem⟩

/-- The plain order-zero field has the same representative as the energy element. -/
private theorem plainSpatialField_representative {K : CollisionKernel 3} {N : ℕ} (u : W K N) :
    (plainSpatialField N u).toEnergy.representative = u.toEnergy.representative := by
  rw [← plainCollisionGraph_component_eq (plainSpatialField N u) plainZeroIndex,
    ← rawSpatialField_eq_representative u]
  rfl

/-- A summed spatial linearized form that agrees with the core pairings on smooth fields satisfies
`B(u, ψ) = (L_i u, A* ψ)` for every graph element `u` and Schwartz lift `ψ`, by density and
continuity. -/
private theorem spatialEnergyLinearizedForm_eq_adjoint
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ}
    (j : V N →L[ℝ] W K N)
    (hj : PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy N 0 (fun _ => 0))
    (side : FixedCollisionInput) (B : W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (hB : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      B (L f) (L h) = ∑ a : Ix (derivativeOrders N 0),
        -side.pairing K [] [] (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (u : W K N) (φ : S) :
    B u (spatialSchwartzGraph j φ) = spatialFixedInputForm hK hγ side (plainSpatialField N u)
      (plainSpatialField N (spatialSchwartzGraph j
        (phaseEnergyTestAdjoint (derivativeOrders N 0) (fun _ => 0) φ))) := by
  let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
  let J := spatialSchwartzGraph j
  let C := plainSpatialField (K := K) N
  let E := phaseEnergyTestAdjoint (derivativeOrders N 0) (fun _ => 0)
  let B₀ := spatialFixedInputForm hK hγ side
  have hRep (q : X) : (C (L q)).toEnergy.representative =ᵐ[volume] q := by
    rw [plainSpatialField_representative, hK.smoothDissipationLinear_toEnergy]
    exact (smoothEnergyLinear_spec _ _ _).1
  have hCore (f h : X) : B (L f) (J (compactCoreSchwartz h)) =
      B₀ (C (L f)) (C (J (E (compactCoreSchwartz h)))) := by
    rw [spatialSchwartzGraph_compactCore hK j hj, hB, hK.spatialLinearizedPairing_eq_coreAdjoint]
    let h' := phaseEnergyTestAdjointCore (derivativeOrders N 0) (fun _ => 0) h
    have he : E (compactCoreSchwartz h) = compactCoreSchwartz h' :=
      (compactCoreSchwartz_phaseEnergyTestAdjointCore _ _ h).symm
    rw [he, spatialSchwartzGraph_compactCore hK j hj]
    have hb := spatialFixedInputForm_eq_physical hK hγ side (C (L f)) (C (L h'))
      f.property.1.continuous.measurable h'.property.1.continuous.measurable (hRep f) (hRep h')
    exact (hb.trans (congrArg Neg.neg (hK.physicalFixedPairing_eq_core side f h'))).symm
  have htest (f : X) : B (L f) (J φ) = B₀ (C (L f)) (C (J (E φ))) :=
    congrFun (denseRange_compactCoreSchwartz.equalizer ((B (L f)).continuous.comp J.continuous)
      ((continuous_spatialFixedInputForm_right hK hγ side (C (L f))).comp
        (C.continuous.comp (J.continuous.comp
        (continuous_energyTestAdjoint _ _)))) (funext (hCore f))) φ
  have hL : DenseRange L := denseRange_spatialDissipationLinear hK hsoft N
  exact congrFun (hL.equalizer ((B.flip (J φ)).continuous)
    ((continuous_spatialFixedInputForm_left hK hγ side (C (J (E φ)))).comp C.continuous)
      (funext htest)) u

/-- The two differentiated linearized pairings on a lifted test sum
to the ordinary linearized weak form. -/
theorem spatialEnergyLinearizedForms_eq_physical_of_ae
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ}
    (j : V N →L[ℝ] W K N)
    (hj : PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy N 0 (fun _ => 0))
    (L₁ L₂ : W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (h₁ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₁ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.first.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (h₂ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₂ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.second.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (u : W K N) (φ : S) {f : Phase → ℝ} (hf : Measurable f)
    (hu : u.toEnergy.representative =ᵐ[volume] f) :
    L₁ u (j (spatialBackwardTestLift N φ)) + L₂ u (j (spatialBackwardTestLift N φ)) =
      physicalLinearizedPairing K f φ := by
  change L₁ u (spatialSchwartzGraph j (spatialPhysicalTestLift N φ)) +
    L₂ u (spatialSchwartzGraph j (spatialPhysicalTestLift N φ)) = _
  rw [spatialEnergyLinearizedForm_eq_adjoint hK hsoft hγ j hj .first L₁ h₁,
    spatialEnergyLinearizedForm_eq_adjoint hK hsoft hγ j hj .second L₂ h₂,
    spatialPhysicalTestLift_adjoint]
  let U := plainSpatialField N u
  let Φ := plainSpatialField N (spatialSchwartzGraph j φ)
  have hU : U.toEnergy.representative =ᵐ[volume] f :=
    (EventuallyEq.of_eq (plainSpatialField_representative u)).trans hu
  have hΦ : Φ.toEnergy.representative =ᵐ[volume] φ :=
    (EventuallyEq.of_eq (plainSpatialField_representative _)).trans
      (spatialSchwartzGraph_representative j hj φ)
  rw [spatialFixedInputForm_eq_physical hK hγ .first U Φ hf φ.continuous.measurable hU hΦ,
    spatialFixedInputForm_eq_physical hK hγ .second U Φ hf φ.continuous.measurable hU hΦ]
  simp only [physicalLinearizedPairing, neg_add]

/-- The linearized test identity on the stored energy representative. -/
theorem spatialEnergyLinearizedForms_eq_physical
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ}
    (j : V N →L[ℝ] W K N)
    (hj : PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy N 0 (fun _ => 0))
    (L₁ L₂ : W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (h₁ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₁ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.first.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (h₂ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₂ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.second.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (u : W K N) (φ : S) :
    L₁ u (j (spatialBackwardTestLift N φ)) + L₂ u (j (spatialBackwardTestLift N φ)) =
      physicalLinearizedPairing K u.toEnergy.representative φ :=
  spatialEnergyLinearizedForms_eq_physical_of_ae hK hsoft hγ j hj L₁ L₂ h₁ h₂ u φ
    (rawSpatialField_eq_representative u ▸ rawSpatialField_measurable u) EventuallyEq.rfl

end KineticTheory.Boltzmann.AMUXY.JFA
