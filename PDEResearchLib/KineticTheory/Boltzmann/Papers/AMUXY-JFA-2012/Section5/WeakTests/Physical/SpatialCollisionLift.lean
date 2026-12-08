import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.CompactSchwartzApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.SpatialCollisionAdjoint
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.SpatialTestIdentity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Spatial.CollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Spatial.PhysicalCollisionForm

/-!
# Physical nonlinear collision tests for the spatial energy equation

This file converts the nonlinear term of the spatial energy equation into the paper's physical
collision pairing. For a physical Schwartz test `φ` with energy lift `ψ` (so that `A* ψ = φ`), the
continuous spatial energy collision form evaluated on `(f, g, ψ)` equals
`∫ (Γ(f(x, ·), g(x, ·)), φ(x, ·)) dx` for every `f, g` in the spatial dissipation graph. The proof
checks the identity on the compact smooth core (`SpatialCollisionAdjoint`) and extends it by density
(`CompactSchwartzApproximation`) and continuity of both sides.

## Main results

* `spatialSchwartzGraph`: the continuous lift of Schwartz fields to the spatial graph.
* `continuous_energyTestAdjoint`: continuity of the adjoint on Schwartz tests.
* `spatialEnergyCollisionForm_eq_adjoint`, `spatialEnergyCollisionForm_eq_physical_of_ae`,
  `spatialEnergyCollisionForm_eq_physical`: the identity on the graph.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "S" => 𝓢(Phase, ℝ)
local notation "X" => smoothCollisionCore
local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "V" => fun N => RegularizedTestSpace N 0 (fun _ => 0)
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))

/-- A continuous lift of a Schwartz field to the spatial graph. The
inclusion used here is the same one as in the weak evolution equation. -/
def spatialSchwartzGraph {K : CollisionKernel 3} {N : ℕ} (j : V N →L[ℝ] W K N) : S →L[ℝ] W K N :=
  j.comp (schwartzPhaseEnergy (derivativeOrders (N + 1) 1) (fun _ => (0 : ℝ) + 1))

/-- The lift of a Schwartz field to the spatial graph represents that field. -/
theorem spatialSchwartzGraph_representative {K : CollisionKernel 3} {N : ℕ}
    (j : V N →L[ℝ] W K N)
    (hj : PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy N 0 (fun _ => 0)) (f : S) :
    (spatialSchwartzGraph j f).toEnergy.representative =ᵐ[volume] f := by
  let u := schwartzPhaseEnergy (derivativeOrders (N + 1) 1) (fun _ => (0 : ℝ) + 1) f
  have h := DFunLike.congr_fun hj u
  change (j u).toEnergy = regularizedToEnergy N 0 (fun _ => 0) u at h
  change (j u).toEnergy.representative =ᵐ[volume] f
  rw [h]
  exact (regularizedToEnergy_representative u).trans (schwartzPhaseEnergy_representative _ _ _)

/-- On the compact smooth core, the Schwartz lift coincides with the smooth core embedding into the
dissipation graph. -/
theorem spatialSchwartzGraph_compactCore {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (j : V N →L[ℝ] W K N)
    (hj : PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy N 0 (fun _ => 0)) (f : X) :
    spatialSchwartzGraph j (compactCoreSchwartz f) =
      hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0) f := by
  apply PhaseDissipationSpace.toEnergy_injective
  rw [hK.smoothDissipationLinear_toEnergy]
  apply PhaseSobolevSpace.ext_ae
  exact (spatialSchwartzGraph_representative j hj _).trans
    (smoothEnergyLinear_spec _ _ _).1.symm

/-- The differential energy adjoint maps Schwartz tests continuously. -/
theorem continuous_energyTestAdjoint (I : PhaseDerivativeSet 3 3) (p : A → ℝ) :
    Continuous (phaseEnergyTestAdjoint I p) := by
  unfold phaseEnergyTestAdjoint
  apply continuous_finsetSum
  intro a _
  have h := (schwartzPhaseDerivativeWord
    ((exists_phaseWordIndex_eq a.val).choose.reverse)).continuous.comp
      ((bracketPhaseSchwartz (p a.val)).continuous.comp
        ((bracketPhaseSchwartz (p a.val)).continuous.comp
          (schwartzPhaseDerivative a.val).continuous))
  have hc : Continuous (fun _ : S => (-1 : ℝ) ^ (∑ j, a.val j)) := continuous_const
  exact hc.smul h

/-- The physical graph pairing is continuous in its first slot. -/
private theorem continuous_spatialPhysicalGraphPairing_zero
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) (v z : W K N) :
    Continuous (fun u => spatialPhysicalGraphPairing hK hγ ![u, v, z]) := by
  have he (u : W K N) : Function.update (![0, v, z] : Fin 3 → W K N) 0 u = ![u, v, z] := by
    ext i
    fin_cases i <;> rfl
  simpa only [he] using continuous_spatialPhysicalGraphPairing_slot hK hsoft hγ hN ![0, v, z] 0

/-- The physical graph pairing is continuous in its second slot. -/
private theorem continuous_spatialPhysicalGraphPairing_one
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) (u z : W K N) :
    Continuous (fun v => spatialPhysicalGraphPairing hK hγ ![u, v, z]) := by
  have he (v : W K N) : Function.update (![u, 0, z] : Fin 3 → W K N) 1 v = ![u, v, z] := by
    ext i
    fin_cases i <;> rfl
  simpa only [he] using continuous_spatialPhysicalGraphPairing_slot hK hsoft hγ hN ![u, 0, z] 1

/-- The physical graph pairing is continuous in its third slot. -/
private theorem continuous_spatialPhysicalGraphPairing_two
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) (u v : W K N) :
    Continuous (fun z => spatialPhysicalGraphPairing hK hγ ![u, v, z]) := by
  have he (z : W K N) : Function.update (![u, v, 0] : Fin 3 → W K N) 2 z = ![u, v, z] := by
    ext i
    fin_cases i <;> rfl
  simpa only [he] using continuous_spatialPhysicalGraphPairing_slot hK hsoft hγ hN ![u, v, 0] 2

/-- Taking the spatial Sobolev adjoint of a test transfers the weighted
energy collision form to the physical, undifferentiated pairing. -/
theorem spatialEnergyCollisionForm_eq_adjoint {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (j : V N →L[ℝ] W K N)
    (hj : PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy N 0 (fun _ => 0))
    (Γ : W K N →L[ℝ] W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (hΓ : ∀ f g h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      Γ (L f) (L g) (L h) = ∑ a : Ix (derivativeOrders N 0), spatialEnergyCoreTerm hK a f g h)
    (u v : W K N) (φ : S) :
    Γ u v (spatialSchwartzGraph j φ) =
      spatialPhysicalGraphPairing hK hγ ![u, v,
        spatialSchwartzGraph j (phaseEnergyTestAdjoint (derivativeOrders N 0) (fun _ => 0) φ)] := by
  let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
  let J := spatialSchwartzGraph j
  let B := spatialPhysicalGraphPairing hK hγ (N := N)
  let E := phaseEnergyTestAdjoint (derivativeOrders N 0) (fun _ => 0)
  have hc : ∀ f g h : X, Γ (L f) (L g) (J (compactCoreSchwartz h)) =
      B ![L f, L g, J (E (compactCoreSchwartz h))] := by
    intro f g h
    rw [spatialSchwartzGraph_compactCore hK j hj, hΓ, hK.spatialEnergyCoreTerm_eq_coreAdjoint]
    let h' := phaseEnergyTestAdjointCore (derivativeOrders N 0) (fun _ => 0) h
    have he : E (compactCoreSchwartz h) = compactCoreSchwartz h' :=
      (compactCoreSchwartz_phaseEnergyTestAdjointCore _ _ h).symm
    rw [he, spatialSchwartzGraph_compactCore hK j hj]
    symm
    have hMeas (q : X) : Measurable (q : Phase → ℝ) := q.property.1.continuous.measurable
    have hRep (q : X) : (L q).toEnergy.representative =ᵐ[volume] q := by
      dsimp only [L]
      rw [hK.smoothDissipationLinear_toEnergy]
      exact (smoothEnergyLinear_spec _ _ _).1
    refine spatialPhysicalGraphPairing_eq_physical hK hγ ![L f, L g, L h'] ![f, g, h'] ?_ ?_
    · intro i
      fin_cases i <;> exact hMeas _
    · intro i
      fin_cases i <;> exact hRep _
  have hg (f g : X) : Γ (L f) (L g) (J φ) = B ![L f, L g, J (E φ)] :=
    congrFun (denseRange_compactCoreSchwartz.equalizer
      ((Γ (L f) (L g)).continuous.comp J.continuous)
      ((continuous_spatialPhysicalGraphPairing_two hK hsoft hγ hN (L f) (L g)).comp
        (J.continuous.comp (continuous_energyTestAdjoint _ _))) (funext (hc f g))) φ
  have hL : DenseRange L := denseRange_spatialDissipationLinear hK hsoft N
  have hf (f : X) : Γ (L f) v (J φ) = B ![L f, v, J (E φ)] :=
    congrFun (hL.equalizer (((Γ (L f)).flip (J φ)).continuous)
      (continuous_spatialPhysicalGraphPairing_one hK hsoft hγ hN (L f) (J (E φ)))
      (funext (hg f))) v
  have hΓu : Continuous (fun u => Γ u v (J φ)) :=
    (Γ.continuous.clm_apply continuous_const).clm_apply continuous_const
  exact congrFun (hL.equalizer hΓu
    (continuous_spatialPhysicalGraphPairing_zero hK hsoft hγ hN v (J (E φ))) (funext hf)) u

/-- Testing the spatial energy form with the inverse Sobolev symbol
recovers the physical weak collision integral. -/
theorem spatialEnergyCollisionForm_eq_physical_of_ae {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (j : V N →L[ℝ] W K N)
    (hj : PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy N 0 (fun _ => 0))
    (Γ : W K N →L[ℝ] W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (hΓ : ∀ f g h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      Γ (L f) (L g) (L h) = ∑ a : Ix (derivativeOrders N 0), spatialEnergyCoreTerm hK a f g h)
    (u v : W K N) (φ : S) {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hu : u.toEnergy.representative =ᵐ[volume] f)
    (hv : v.toEnergy.representative =ᵐ[volume] g) :
    Γ u v (j (spatialBackwardTestLift N φ)) = physicalPhaseCollision K f g φ := by
  change Γ u v (spatialSchwartzGraph j (spatialPhysicalTestLift N φ)) = _
  rw [spatialEnergyCollisionForm_eq_adjoint hK hsoft hγ hN j hj Γ hΓ,
    spatialPhysicalTestLift_adjoint]
  refine spatialPhysicalGraphPairing_eq_physical hK hγ ![u, v, spatialSchwartzGraph j φ]
    ![f, g, φ] ?_ ?_
  · intro i
    fin_cases i
    · exact hf
    · exact hg
    · exact φ.continuous.measurable
  · intro i
    fin_cases i
    · exact hu
    · exact hv
    · exact spatialSchwartzGraph_representative j hj φ

/-- The physical collision identity on the stored energy representatives. -/
theorem spatialEnergyCollisionForm_eq_physical {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (j : V N →L[ℝ] W K N)
    (hj : PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy N 0 (fun _ => 0))
    (Γ : W K N →L[ℝ] W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (hΓ : ∀ f g h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      Γ (L f) (L g) (L h) = ∑ a : Ix (derivativeOrders N 0), spatialEnergyCoreTerm hK a f g h)
    (u v : W K N) (φ : S) :
    Γ u v (j (spatialBackwardTestLift N φ)) =
      physicalPhaseCollision K u.toEnergy.representative v.toEnergy.representative φ :=
  spatialEnergyCollisionForm_eq_physical_of_ae hK hsoft hγ hN j hj Γ hΓ u v φ
    (rawSpatialField_eq_representative u ▸ rawSpatialField_measurable u)
    (rawSpatialField_eq_representative v ▸ rawSpatialField_measurable v)
    EventuallyEq.rfl EventuallyEq.rfl

end KineticTheory.Boltzmann.AMUXY.JFA
