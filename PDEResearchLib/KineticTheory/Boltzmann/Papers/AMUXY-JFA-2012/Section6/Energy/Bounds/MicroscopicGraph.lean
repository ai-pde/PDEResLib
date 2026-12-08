import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Bounds.LinearizedEnergyMap
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Bounds.MicroscopicCoercivity

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Spatial.CollisionForm

/-!
# The microscopic coercivity on the phase graph, (6.10)

This file extends the microscopic coercivity of `MicroscopicCoercivity` from the compact smooth core
to the spatial dissipation graph: for every graph element,
`∑_{|α|≤N} (L ∂^α_x g, ∂^α_x g) ≥ η₀ ∑_{|α|≤N} ‖(I − P) ∂^α_x g‖²_{X⁰}`, with the same continuous
linearized forms as in the local existence theory of §5.2.

## Main results

* `IsPowerLawNonCutoff.phaseLinearizedEnergy_toReal_eq_graphPairings`: the continuous linearized
  form has the Dirichlet diagonal.
* `IsPowerLawNonCutoff.exists_microscopicCoercivity_graph`: the coercivity on the plain graph.
* `spatialMicroscopicDissipation`, `spatialLinearizedEnergy_eq_graphSum`: the summed dissipation.
* `IsPowerLawNonCutoff.exists_spatialMicroscopicCoercivity`: the coercivity at arbitrary order.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "S" => PlainCollisionGraph
local notation "C" => smoothCollisionCore

/-- The continuous linearized form on the order-zero graph has the
Dirichlet diagonal. Agreement on compact smooth phase fields determines it. -/
theorem NonCutoff.IsPowerLawNonCutoff.phaseLinearizedEnergy_toReal_eq_graphPairings
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (L₁ L₂ : S K →L[ℝ] S K →L[ℝ] ℝ)
    (hCore : ∀ f : C,
      let z := hK.smoothGraphLinear 0 0 0 f
      L₁ z z + L₂ z z =
        -(FixedCollisionInput.first.pairing K [] [] f f +
          FixedCollisionInput.second.pairing K [] [] f f)) (u : S K) :
    (phaseLinearizedEnergy K u.toEnergy.representative).toReal = L₁ u u + L₂ u u := by
  have hL := hK.denseRange_smoothGraphLinear hsoft 0 (ρ := 0) (by norm_num) 0
  have hCont : Continuous (fun v : S K =>
      (phaseLinearizedEnergy K v.toEnergy.representative).toReal) := by
    simp_rw [phaseLinearizedEnergy_toReal_eq_norm_sq hK]
    exact ((phaseLinearizedEnergyMap hK).continuous.norm.pow 2).const_mul _
  refine hL.induction_on (p := fun v =>
    (phaseLinearizedEnergy K v.toEnergy.representative).toReal = L₁ v v + L₂ v v) u
    (isClosed_eq hCont
      ((L₁.continuous.clm_apply continuous_id).add (L₂.continuous.clm_apply continuous_id))) ?_
  · intro f
    rw [hK.phaseLinearizedEnergy_congr_ae
      (measurable_plainRepresentative _) f.property.1.continuous.measurable
      (hK.smoothGraphLinear_spec 0 0 0 f).1,
      hK.phaseLinearizedEnergy_toReal_eq_fixedPairings f, hCore f]

/-- The microscopic coercivity of (6.10) holds on the ordinary collision
graph, with the sum of its two continuous linearized forms. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_microscopicCoercivity_graph
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (L₁ L₂ : S K →L[ℝ] S K →L[ℝ] ℝ)
    (hCore : ∀ f : C,
      let z := hK.smoothGraphLinear 0 0 0 f
      L₁ z z + L₂ z z =
        -(FixedCollisionInput.first.pairing K [] [] f f +
          FixedCollisionInput.second.pairing K [] [] f f)) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : S K,
      let f := u.toEnergy.representative
      c * (sliceDissipation K (f - phaseMacroProjection f)).toReal ≤
        L₁ u u + L₂ u u := by
  obtain ⟨A, hA, hAt, hBound⟩ := hK.exists_phaseMicroscopicEnergy_le
  have hAr : 0 < A.toReal := ENNReal.toReal_pos hA.ne' hAt
  refine ⟨A.toReal⁻¹, by positivity, fun u => ?_⟩
  let i : PhaseDerivativeIndex (derivativeOrders 0 0) := ⟨0, (derivativeOrders 0 0).zero_mem⟩
  let f := u.toEnergy.representative
  have hf₂ : MemLp f 2 volume := by
    change MemLp u.toEnergy.representative 2 volume
    rw [← plainCollisionGraph_component_eq u i]
    exact Lp.memLp _
  have hfD : sliceDissipation K f ≠ ⊤ := by
    change sliceDissipation K u.toEnergy.representative ≠ ⊤
    rw [sliceDissipation_plainRepresentative]
    finiteness
  have hf := measurable_plainRepresentative u
  obtain ⟨hLin, hParticle⟩ := hK.phaseLinearizedEnergy_le_two_mul_phaseParticleEnergy hf
  have hFin := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top hfD hParticle)) hLin
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hAt hFin) (hBound hf hf₂ hfD)
  rw [ENNReal.toReal_mul, hK.phaseLinearizedEnergy_toReal_eq_graphPairings hsoft L₁ L₂ hCore u]
    at h
  have hh := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hAr.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hAr.ne', one_mul] at hh

local notation "Ix" => PhaseDerivativeIndex
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow (Vel 3) ∘ (fun _ => 0))

/-- Sum of the microscopic collision energies of the spatial derivatives. -/
def AMUXY.JFA.spatialMicroscopicDissipation {K : CollisionKernel 3} {N : ℕ} (u : W K N) : ℝ :=
  ∑ a : Ix (derivativeOrders N 0),
    let f := (u.plainComponent a).toEnergy.representative
    (sliceDissipation K (f - phaseMacroProjection f)).toReal

/-- The full spatial linearized diagonal is the sum of velocity Dirichlet forms. -/
theorem AMUXY.JFA.spatialLinearizedEnergy_eq_graphSum {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {N : ℕ}
    (L₁ L₂ : W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (hL₁ : ∀ f h : C,
      let z := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₁ (z f) (z h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.first.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (hL₂ : ∀ f h : C,
      let z := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₂ (z f) (z h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.second.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (u : W K N) :
    L₁ u u + L₂ u u = ∑ a : Ix (derivativeOrders N 0),
      (phaseLinearizedEnergy K (u.plainComponent a).toEnergy.representative).toReal := by
  let I := derivativeOrders N 0
  let q (v : W K N) := ∑ a : Ix I,
    (phaseLinearizedEnergy K (v.plainComponent a).toEnergy.representative).toReal
  have hCont : Continuous q := by
    unfold q
    simp_rw [phaseLinearizedEnergy_toReal_eq_norm_sq hK]
    exact continuous_finsetSum _ fun a _ =>
      (((phaseLinearizedEnergyMap hK).continuous.comp
        (PhaseDissipationSpace.plainComponentCLM a).continuous).norm.pow 2).const_mul _
  refine (denseRange_spatialDissipationLinear hK hsoft N).induction_on
    (p := fun v => L₁ v v + L₂ v v = q v) u
    (isClosed_eq ((L₁.continuous.clm_apply continuous_id).add
      (L₂.continuous.clm_apply continuous_id)) hCont) ?_
  intro f
  change L₁ _ _ + L₂ _ _ = ∑ a : Ix I, _
  rw [hL₁, hL₂, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  let F := smoothCollisionCoreDerivative a.val f
  rw [plainComponent_smoothSpatial, hK.phaseLinearizedEnergy_congr_ae
    (measurable_plainRepresentative _) F.property.1.continuous.measurable
    (hK.smoothGraphLinear_spec 0 0 0 F).1, hK.phaseLinearizedEnergy_toReal_eq_fixedPairings]
  rw [neg_add_rev, add_comm]
  rfl

/-- The coercivity inequality from (6.10) holds for the spatial collision
graph at arbitrary order, including the same linearized forms as in §5.2. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_spatialMicroscopicCoercivity
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {N : ℕ}
    (L₁ L₂ : W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (hL₁ : ∀ f h : C,
      let z := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₁ (z f) (z h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.first.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (hL₂ : ∀ f h : C,
      let z := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₂ (z f) (z h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.second.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val)) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : W K N, c * spatialMicroscopicDissipation u ≤ L₁ u u + L₂ u u := by
  obtain ⟨A, hA, hAt, hBound⟩ := hK.exists_phaseMicroscopicEnergy_le
  have hAr : 0 < A.toReal := ENNReal.toReal_pos hA.ne' hAt
  refine ⟨A.toReal⁻¹, by positivity, fun u => ?_⟩
  rw [spatialLinearizedEnergy_eq_graphSum hK hsoft L₁ L₂ hL₁ hL₂, spatialMicroscopicDissipation,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  let v := u.plainComponent a
  let f := v.toEnergy.representative
  have hf := measurable_plainRepresentative v
  let i : Ix (derivativeOrders 0 0) := ⟨0, (derivativeOrders 0 0).zero_mem⟩
  have hf₂ : MemLp v.toEnergy.representative 2 volume := by
    rw [← plainCollisionGraph_component_eq v i]
    exact Lp.memLp _
  have hfD : sliceDissipation K v.toEnergy.representative ≠ ⊤ := by
    rw [sliceDissipation_plainRepresentative]
    finiteness
  obtain ⟨hLin, hParticle⟩ := hK.phaseLinearizedEnergy_le_two_mul_phaseParticleEnergy hf
  have hFin := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top hfD hParticle)) hLin
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hAt hFin) (hBound hf hf₂ hfD)
  rw [ENNReal.toReal_mul] at h
  have hh := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hAr.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hAr.ne', one_mul] at hh

end KineticTheory.Boltzmann
