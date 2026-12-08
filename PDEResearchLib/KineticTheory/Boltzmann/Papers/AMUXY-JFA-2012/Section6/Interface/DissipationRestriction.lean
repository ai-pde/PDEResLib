import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Transport.EnergyRestriction
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightAllocation.WeightedSpatialComponents

/-!
# Restricting collision graphs to fewer derivatives and smaller weights

The energy spaces of the formalization are phase Sobolev graphs `W(K, I, p)` indexed by a derivative
set `I` and weight exponents `p`. If `I ⊆ J` and the smaller weights are dominated, an element of
the larger graph restricts to the smaller one. This is used to apply the spatial (Section 6.1)
moment and energy estimates to the weighted mixed-derivative graphs of Theorem 1.5 (Section 6.2),
whose energy `E_{N,ℓ} = E_N + ‖g‖²_{H̃^N_ℓ}` contains `E_N`.

## Main results

* `finite_dissipation_energyRestriction`: retained components have finite collision energy.
* `dissipationRestriction`, `dissipationRestriction_toEnergy`,
  `dissipationRestriction_representative`: the restriction map, which preserves the physical field.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "W" => fun K I p => PhaseDissipationSpace K I (w ∘ p)

variable {K : CollisionKernel 3} {s γ : ℝ} {I J : PhaseDerivativeSet 3 3} {p q : A → ℝ}
  (hK : IsPowerLawNonCutoff K s γ) (hI : I.indices ⊆ J.indices) (hp : ∀ a ∈ I.indices, p a ≤ q a)

include hK in
/-- The velocity multiplier bound gives finite collision energy in
each retained derivative component. -/
theorem finite_dissipation_energyRestriction (u : W K J q) :
    phaseDissipation K (energyRestriction hI hp u.toEnergy) ≠ ⊤ := by
  unfold phaseDissipation
  apply ENNReal.sum_ne_top.mpr
  intro a ha
  let a' : PhaseDerivativeIndex J := ⟨a.val, hI a.property⟩
  let F := u.toEnergy.components a'
  let G := (energyRestriction hI hp u.toEnergy).components a
  let r := p a.val - q a.val
  have hF := (Lp.stronglyMeasurable F).measurable
  have hG := (Lp.stronglyMeasurable G).measurable
  have hR : Measurable (fun z : Phase => bracket z.2 ^ r * F z) :=
    ((continuous_bracket_rpow r).measurable.comp measurable_snd).mul hF
  have he : (G : Phase → ℝ) =ᵐ[volume] fun z => bracket z.2 ^ r * F z :=
    energyRestriction_component hI hp u.toEnergy a
  have hD : sliceDissipation K F ≠ ⊤ :=
    (ENNReal.lt_top_of_sum_ne_top u.finite_dissipation (Finset.mem_univ a')).ne
  obtain ⟨C, hC, hBound⟩ := hK.exists_sliceDissipation_mul_nonposWeight_le r
    (sub_nonpos.mpr (hp a.val a.property))
  change sliceDissipation K G ≠ ⊤
  have hEq : sliceDissipation K G = sliceDissipation K (fun z => bracket z.2 ^ r * F z) := by
    rw [sliceDissipation_eq_eLpNorm_sq K hG, sliceDissipation_eq_eLpNorm_sq K hR]
    rw [eLpNorm_congr_ae (phaseCollisionVector_congr_ae K he)]
  rw [hEq]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hD) (hBound hF)

include hK in
/-- Every element of the larger graph has a restriction in the smaller graph with the restricted
energy components. -/
private theorem exists_dissipationRestriction (u : W K J q) :
    ∃ v : W K I p, v.toEnergy = energyRestriction hI hp u.toEnergy :=
  PhaseDissipationSpace.exists_toEnergy_eq _ (finite_dissipation_energyRestriction hK hI hp u)

/-- The inclusion used to apply spatial moment and energy estimates to a
mixed-derivative weighted graph. It preserves the physical field. -/
def dissipationRestriction : W K J q →L[ℝ] W K I p := by
  let g (u : W K J q) := (exists_dissipationRestriction hK hI hp u).choose
  let R := (energyRestriction hI hp).comp (PhaseDissipationSpace.toEnergy (K := K))
  have hg (u : W K J q) : (g u).toEnergy = R u :=
    (exists_dissipationRestriction hK hI hp u).choose_spec
  let B : W K J q →ₗ[ℝ] W K I p :=
    { toFun := g
      map_add' := fun u v => PhaseDissipationSpace.toEnergy_injective (by
        rw [map_add, hg, hg, hg, map_add])
      map_smul' := fun c u => PhaseDissipationSpace.toEnergy_injective (by
        rw [RingHom.id_apply, map_smul, hg, hg, map_smul]) }
  refine ⟨B, B.continuous_of_isClosed_graph ?_⟩
  have hGraph : (B.graph : Set (W K J q × W K I p)) =
      {z | z.2.toEnergy = R z.1} := by
    ext z
    change z ∈ B.graph ↔ _
    rw [LinearMap.mem_graph_iff]
    change z.2 = g z.1 ↔ z.2.toEnergy = R z.1
    rw [← hg]
    exact PhaseDissipationSpace.toEnergy_injective.eq_iff.symm
  rw [hGraph]
  exact isClosed_eq (PhaseDissipationSpace.toEnergy.continuous.comp continuous_snd)
    (R.continuous.comp continuous_fst)

/-- The energy part of the restriction is the energy restriction. -/
theorem dissipationRestriction_toEnergy (u : W K J q) :
    (dissipationRestriction hK hI hp u).toEnergy = energyRestriction hI hp u.toEnergy :=
  (exists_dissipationRestriction hK hI hp u).choose_spec

/-- The restriction has the same physical field. -/
theorem dissipationRestriction_representative (u : W K J q) :
    (dissipationRestriction hK hI hp u).toEnergy.representative =ᵐ[volume]
      u.toEnergy.representative := by
  rw [dissipationRestriction_toEnergy]
  exact energyRestriction_representative hI hp u.toEnergy

end KineticTheory.Boltzmann.AMUXY.JFA
