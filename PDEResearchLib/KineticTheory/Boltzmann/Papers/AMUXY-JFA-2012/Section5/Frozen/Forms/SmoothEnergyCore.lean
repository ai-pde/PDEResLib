import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.SmoothCollisionCore
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.EnergyDensity

/-! # A common linear core for the three spaces of the frozen equation

The frozen linear equation of Section 5 of [AMUXY12] involves the energy space `H`, the
energy-dissipation space `W` and the regularized test space `V`, each a weighted phase Sobolev
space. This file lifts the smooth compactly supported phase functions linearly into every phase
energy space and every phase dissipation space, with components the classical weighted
derivatives. The lift into the energy space has dense range for antitone weights.

## Main definitions

* `smoothEnergyLinear I p`: the lift into `PhaseSobolevSpace I (⟨v⟩^p)`.
* `IsPowerLawNonCutoff.smoothDissipationLinear hK I p`: the lift into the dissipation space.

## Main results

* `smoothEnergyLinear_spec`: the lift is represented by `f`, with components `⟨v⟩^{p(a)} ∂^a f`.
* `denseRange_smoothEnergyLinear`: density for antitone `p`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "S" => smoothCollisionCore

/-- The energy-space element of a core function, chosen from its classical derivatives. -/
private def smoothEnergyLift (I : PhaseDerivativeSet 3 3) (p : A → ℝ) (f : S) :
    PhaseSobolevSpace I (w ∘ p) :=
  (exists_smooth_energy_representative (I := I) p f.property.1 f.property.2).choose

/-- The chosen element is represented by `f` and has components `⟨v⟩^{p(a)} ∂^a f`. -/
private theorem smoothEnergyLift_spec (I : PhaseDerivativeSet 3 3) (p : A → ℝ) (f : S) :
    (smoothEnergyLift I p f).representative =ᵐ[volume] f ∧
      ∀ a : PhaseDerivativeIndex I, ⇑((smoothEnergyLift I p f).components a) =ᵐ[volume]
        phaseBracketMul (p a.val) (smoothPhaseDerivatives f a.val) :=
  (exists_smooth_energy_representative (I := I) p f.property.1 f.property.2).choose_spec

/-- Representatives are additive almost everywhere. -/
private theorem representative_add {I : PhaseDerivativeSet 3 3} {wt : PhaseWeight 3 3}
    (u v : PhaseSobolevSpace I wt) :
    (u + v).representative =ᵐ[volume] u.representative + v.representative := by
  let a : PhaseDerivativeIndex I := ⟨0, I.zero_mem⟩
  simp only [PhaseSobolevSpace.representative,
    show (0 : A) = a.val from rfl, phaseComponentRepresentative_apply wt _ a]
  filter_upwards [Lp.coeFn_add (u.components a) (v.components a)] with z hz
  change unweightPhase (wt 0) (u.components a + v.components a) z =
    (unweightPhase (wt 0) (u.components a) + unweightPhase (wt 0) (v.components a)) z
  simp only [unweightPhase, hz, Pi.add_apply, mul_add]

/-- Representatives are homogeneous almost everywhere. -/
private theorem representative_smul {I : PhaseDerivativeSet 3 3} {wt : PhaseWeight 3 3}
    (c : ℝ) (u : PhaseSobolevSpace I wt) :
    (c • u).representative =ᵐ[volume] c • u.representative := by
  let a : PhaseDerivativeIndex I := ⟨0, I.zero_mem⟩
  simp only [PhaseSobolevSpace.representative,
    show (0 : A) = a.val from rfl, phaseComponentRepresentative_apply wt _ a]
  filter_upwards [Lp.coeFn_smul c (u.components a)] with z hz
  change unweightPhase (wt 0) (c • u.components a) z =
    (c • unweightPhase (wt 0) (u.components a)) z
  simp [unweightPhase, hz, mul_left_comm]

/-- The compact smooth fields lift linearly into each phase energy space. -/
def smoothEnergyLinear (I : PhaseDerivativeSet 3 3) (p : A → ℝ) :
    S →ₗ[ℝ] PhaseSobolevSpace I (w ∘ p) where
  toFun := smoothEnergyLift I p
  map_add' f g := PhaseSobolevSpace.ext_ae ((smoothEnergyLift_spec I p (f + g)).1.trans
    (((representative_add _ _).trans
      ((smoothEnergyLift_spec I p f).1.add (smoothEnergyLift_spec I p g).1))).symm)
  map_smul' c f := PhaseSobolevSpace.ext_ae ((smoothEnergyLift_spec I p (c • f)).1.trans
    ((representative_smul c _).trans ((smoothEnergyLift_spec I p f).1.const_smul c)).symm)

/-- The lift retains the physical field and all weighted derivatives. -/
theorem smoothEnergyLinear_spec (I : PhaseDerivativeSet 3 3) (p : A → ℝ) (f : S) :
    (smoothEnergyLinear I p f).representative =ᵐ[volume] f ∧
      ∀ a : PhaseDerivativeIndex I, ⇑((smoothEnergyLinear I p f).components a) =ᵐ[volume]
        phaseBracketMul (p a.val) (smoothPhaseDerivatives f a.val) :=
  smoothEnergyLift_spec I p f

/-- The linear lift of the common phase core has dense range in the energy space. -/
theorem denseRange_smoothEnergyLinear (I : PhaseDerivativeSet 3 3) {p : A → ℝ}
    (hp : Antitone p) : DenseRange (smoothEnergyLinear I p) := by
  apply (dense_smooth_energySpace I hp).mono
  rintro u ⟨f, hf, hfc, hu⟩
  let g : S := ⟨f, hf, hfc⟩
  exact ⟨g, PhaseSobolevSpace.ext_ae ((smoothEnergyLinear_spec I p g).1.trans hu.symm)⟩

/-- Core lifts have finite dissipation. -/
private theorem smoothEnergyLinear_finiteDissipation {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (I : PhaseDerivativeSet 3 3) (p : A → ℝ) (f : S) :
    phaseDissipation K (smoothEnergyLinear I p f) ≠ ⊤ := by
  apply (phaseDissipation_ne_top_iff _ _).2
  intro a
  let F := phaseBracketMul (p a.val) (smoothPhaseDerivatives f a.val)
  have hF := contDiff_phaseBracketMul (p a.val) (contDiff_smoothPhaseDerivatives f.property.1 a.val)
  have hFc := hasCompactSupport_phaseBracketMul (p a.val)
    (hasCompactSupport_smoothPhaseDerivatives f.property.2 a.val)
  have hfin := (hK.exists_smoothSliceEnergy_le (hF.of_le (by simp)) hFc).1
  exact ((memLp_phaseCollisionVector_iff K hF.continuous.measurable).2 hfin).ae_eq
    (phaseCollisionVector_congr_ae K ((smoothEnergyLinear_spec I p f).2 a).symm)

/-- The dissipation-space element over the energy lift. -/
private def smoothDissipationLift {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (I : PhaseDerivativeSet 3 3) (p : A → ℝ) (f : S) :
    PhaseDissipationSpace K I (w ∘ p) :=
  (PhaseDissipationSpace.exists_toEnergy_eq _
    (smoothEnergyLinear_finiteDissipation hK I p f)).choose

/-- The dissipation lift lies over the energy lift. -/
private theorem smoothDissipationLift_toEnergy {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (I : PhaseDerivativeSet 3 3) (p : A → ℝ) (f : S) :
    (smoothDissipationLift hK I p f).toEnergy = smoothEnergyLinear I p f :=
  (PhaseDissipationSpace.exists_toEnergy_eq _
    (smoothEnergyLinear_finiteDissipation hK I p f)).choose_spec

/-- Lift the same compact smooth fields into the collision graph. -/
def _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.smoothDissipationLinear
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (I : PhaseDerivativeSet 3 3) (p : A → ℝ) :
    S →ₗ[ℝ] PhaseDissipationSpace K I (w ∘ p) where
  toFun := smoothDissipationLift hK I p
  map_add' f g := PhaseDissipationSpace.toEnergy_injective (by
    simp only [map_add, smoothDissipationLift_toEnergy])
  map_smul' c f := PhaseDissipationSpace.toEnergy_injective (by
    simp only [map_smul, smoothDissipationLift_toEnergy, RingHom.id_apply])

/-- The dissipation lift followed by the inclusion `W → H` is the energy lift. -/
@[simp] theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.smoothDissipationLinear_toEnergy
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (I : PhaseDerivativeSet 3 3) (p : A → ℝ) (f : S) :
    (hK.smoothDissipationLinear I p f).toEnergy = smoothEnergyLinear I p f :=
  smoothDissipationLift_toEnergy hK I p f

end KineticTheory.Boltzmann.AMUXY.JFA
