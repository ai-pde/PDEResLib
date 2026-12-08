import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.MacroProjectionEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Bounds.MicroscopicGraph
import PDEResearchLib.KineticTheory.Boltzmann.MacroMicro.WeakMomentDerivative

/-!
# The macroscopic decomposition on the spatial solution graph

The macro–micro decomposition `g = g₁ + g₂`, `g₁ = P g`, of Section 6.1 (p. 989) on the spatial
dissipation graph: `P` commutes with every spatial weak derivative, and `P g` has finite collision
energy in every coordinate, so both parts are again graph elements.

## Main results

* `spatialDerivativeRepresentative`: the stored spatial derivatives.
* `IsPowerLawNonCutoff.exists_spatialMacroProjection_graph`: the projection commutes with
  derivatives and has finite collision energy.
* `spatialMacroPart`, `spatialMicroPart`: the two parts.
* `phaseDissipation_spatialMicroPart_toReal`: the microscopic dissipation.
-/

open Filter MeasureTheory PDEResLib TopologicalSpace
open scoped ENNReal SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "w" => ContinuousWeight.bracketRpow V
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (w ∘ (fun _ => 0))
local notation "m" => velocityMoment (volume : Measure V)

/-- The phase macroscopic projection commutes with weak spatial derivatives. -/
private theorem phaseMacroProjection_hasWeakLineDeriv {f g : Phase → ℝ} (d : V)
    (h : HasWeakLineDeriv volume ⊤ f (d, 0) g) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    HasWeakLineDeriv volume ⊤ (phaseMacroProjection f) (d, 0) (phaseMacroProjection g) := by
  have hM (i : HydroIdx 3) :=
    (HasWeakLineDeriv.velocityMoment h hf hg (macroBasisSchwartz i)).velocityTensor
      (memLp_velocityMoment hf (macroBasisSchwartz i))
      (memLp_velocityMoment hg (macroBasisSchwartz i)) ((macroBasisSchwartz i).memLp 2 volume)
  have hSum := hasWeakLineDeriv_finset_sum Finset.univ (fun i _ => hM i)
  have he (f : Phase → ℝ) : (fun z : Phase => ∑ i : HydroIdx 3,
      m f (macroBasisSchwartz i) z.1 * macroBasisSchwartz i z.2) = phaseMacroProjection f := by
    funext z
    simp only [phaseMacroProjection, macroProj, velocityMoment,
      macroBasisSchwartz_apply]
  rwa [he f, he g] at hSum

/-- The unweighted phase derivatives stored by the spatial graph. -/
def spatialDerivativeRepresentative {K : CollisionKernel 3} {N : ℕ} (u : W K N)
    (a : A) : Phase → ℝ := phaseComponentRepresentative (w ∘ (fun _ => 0)) u.toEnergy.components a

/-- The stored representative at a graph index is the corresponding component. -/
theorem spatialDerivativeRepresentative_component {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) (a : Ix (derivativeOrders N 0)) :
    spatialDerivativeRepresentative u a.val = u.toEnergy.components a := by
  rw [spatialDerivativeRepresentative, phaseComponentRepresentative_apply]
  funext z
  change (bracket z.2 ^ (0 : ℝ))⁻¹ * u.toEnergy.components a z = _
  rw [Real.rpow_zero, inv_one, one_mul]

/-- The stored spatial derivatives form a family of weak phase derivatives. -/
theorem spatialDerivativeRepresentative_hasWeakDerivatives {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) : HasPhaseWeakDerivatives (derivativeOrders N 0)
      (spatialDerivativeRepresentative u) :=
  (mem_phaseSobolevGraph_iff _ _).mp u.toEnergy.ofGraph.property

/-- The macroscopic projection commutes with every derivative in the
pure spatial graph and has finite collision energy in every coordinate. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_spatialMacroProjection_graph
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (u : W K N) :
    ∃ v : W K N,
      v.toEnergy.representative =ᵐ[volume] phaseMacroProjection u.toEnergy.representative ∧
      ∀ a : Ix (derivativeOrders N 0),
        (v.toEnergy.components a : Phase → ℝ) =ᵐ[volume]
          phaseMacroProjection (u.toEnergy.components a) := by
  let D := spatialDerivativeRepresentative u
  let E (a : A) := phaseMacroProjection (D a)
  let I := derivativeOrders N 0
  have hD := spatialDerivativeRepresentative_hasWeakDerivatives u
  have hL (a : A) (ha : a ∈ I.indices) : MemLp (D a) 2 volume := by
    change MemLp (spatialDerivativeRepresentative u (⟨a, ha⟩ : Ix I).val) 2 volume
    rw [spatialDerivativeRepresentative_component]
    exact Lp.memLp _
  have hm (a : A) (ha : a ∈ I.indices) : Measurable (D a) := by
    change Measurable (spatialDerivativeRepresentative u (⟨a, ha⟩ : Ix I).val)
    rw [spatialDerivativeRepresentative_component]
    exact (Lp.stronglyMeasurable _).measurable
  have hE : HasPhaseWeakDerivatives I E := by
    intro a i ha
    have ha' : a ∈ I.indices := I.downward_closed
      (le_add_of_nonneg_right (show 0 ≤ (Pi.single i 1 : A) from fun _ => Nat.zero_le _)) ha
    cases i with
    | inl j =>
      exact phaseMacroProjection_hasWeakLineDeriv (EuclideanSpace.single j 1)
        (hD a (.inl j) ha) (hL a ha') (hL _ ha)
    | inr j =>
      have h0 := ha.2
      have h1 : 1 ≤ (a + (Pi.single (.inr j) 1 : A)) (.inr j) := by
        simp
      have h2 := Finset.single_le_sum
        (f := fun k : Fin 3 => (a + (Pi.single (.inr j) 1 : A)) (.inr k))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      exact False.elim (by unfold velocityOrder at h0; omega)
  have hz (a : A) : (fun z : Phase => (w ∘ (fun _ => (0 : ℝ))) a z.2 * E a z) = E a := by
    funext z
    change bracket z.2 ^ (0 : ℝ) * E a z = _
    rw [Real.rpow_zero, one_mul]
  obtain ⟨C, hC, hBound⟩ := hK.exists_sliceDissipation_phaseMacroProjection_le
  obtain ⟨v, hv, hV⟩ := exists_dissipation_representative (K := K) hE
    (fun a ha => measurable_phaseMacroProjection (hm a ha)) (fun a ha => by
      rw [hz]
      refine (phaseComponentNorm_ne_top (measurable_phaseMacroProjection (hm a ha))).2
        ⟨memLp_phaseMacroProjection (hm a ha) (hL a ha), ?_⟩
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (ENNReal.pow_ne_top (hL a
        ha).eLpNorm_ne_top))
        (hBound (hm a ha)))
  refine ⟨v, hv, fun a => ?_⟩
  have h := hV a
  rw [hz] at h
  change _ =ᵐ[volume] phaseMacroProjection (spatialDerivativeRepresentative u a.val) at h
  rwa [spatialDerivativeRepresentative_component] at h

/-- Macroscopic projection in the same solution graph. -/
def spatialMacroPart {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {N : ℕ} (u : W K N) : W K N :=
  (hK.exists_spatialMacroProjection_graph u).choose

/-- Every derivative of the macroscopic graph field is the velocity
projection of the corresponding derivative of the original field. -/
theorem spatialMacroPart_component {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (u : W K N) (a : Ix (derivativeOrders N 0)) :
    ((spatialMacroPart hK u).toEnergy.components a : Phase → ℝ) =ᵐ[volume]
      phaseMacroProjection (u.toEnergy.components a) :=
  (hK.exists_spatialMacroProjection_graph u).choose_spec.2 a

/-- Microscopic part of the solution, with the same spatial derivatives. -/
def spatialMicroPart {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {N : ℕ} (u : W K N) : W K N := u - spatialMacroPart hK u

/-- Each component of the microscopic part is the component minus its velocity projection. -/
theorem spatialMicroPart_component
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {N : ℕ} (u : W K N) (a : Ix (derivativeOrders N 0)) :
    ((spatialMicroPart hK u).toEnergy.components a : Phase → ℝ) =ᵐ[volume]
      (u.toEnergy.components a : Phase → ℝ) - phaseMacroProjection (u.toEnergy.components a) := by
  change ((u.toEnergy.components a - (spatialMacroPart hK u).toEnergy.components a : PhaseL2 3 3) :
      Phase → ℝ) =ᵐ[volume] _
  exact (Lp.coeFn_sub _ _).trans (EventuallyEq.rfl.sub
    (spatialMacroPart_component hK u a))

/-- The microscopic dissipation in (6.10) is the ordinary graph
dissipation of the microscopic field. -/
theorem phaseDissipation_spatialMicroPart_toReal {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (u : W K N) :
    (phaseDissipation K (spatialMicroPart hK u).toEnergy).toReal =
      spatialMicroscopicDissipation u := by
  rw [spatialMicroscopicDissipation, phaseDissipation, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    let f := (u.plainComponent a).toEnergy.representative
    have hf' : f = u.toEnergy.components a :=
      (plainCollisionGraph_component_eq (u.plainComponent a) plainZeroIndex).symm
    change _ = (sliceDissipation K (f - phaseMacroProjection f)).toReal
    rw [hf']
    have hp := measurable_phaseMacroProjection (Lp.stronglyMeasurable
      (u.toEnergy.components a)).measurable
    rw [sliceDissipation_eq_eLpNorm_sq K (Lp.stronglyMeasurable _).measurable,
      sliceDissipation_eq_eLpNorm_sq K ((Lp.stronglyMeasurable _).measurable.sub hp),
      eLpNorm_congr_ae (phaseCollisionVector_congr_ae K (spatialMicroPart_component hK u a))]
  · intro a ha
    exact (ENNReal.lt_top_of_sum_ne_top (spatialMicroPart hK u).finite_dissipation ha).ne

end KineticTheory.Boltzmann.AMUXY.JFA
