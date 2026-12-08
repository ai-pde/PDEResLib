import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.GlobalRepresentative
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.WeightedPhysicalTest

/-! # Measurable representatives for the modified weighted graph

This file puts the local solution of Remark 5.3 in the paper's physical weak formulation.

## Main results

* `modifiedWeight_nonneg_of_spatialIndex`: for `ℓ ≥ N`, the modified exponent is nonnegative on
  purely spatial derivative indices. This is what lets the weighted spaces restrict to the
  unweighted spatial spaces of Section 6.1.
* `measurable_modifiedEnergyRepresentative`: phase representatives are measurable.
* `IsPowerLawNonCutoff.exists_modifiedLocalPhysicalSolution`: the local solution of Remark 5.3 has a
  jointly measurable representative `g(t, z)` that satisfies the physical weak equation on `[0, T]`,
  with a size bound in `L^∞_t B̃^N_ℓ ∩ L²_t`.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "aWeight" => modifiedWeightExponent
local notation "W" => MixedDerivativeGraph
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun n r => PhaseSobolevSpace (derivativeOrders n n) (w ∘ r)

/-- For `ℓ ≥ N`, every index in `derivativeOrders N 0`, i.e. every purely spatial derivative of
order at most `N`, has a nonnegative modified exponent `|2s + γ| ℓ`. So the weight `W̃_ℓ ≥ 1` on
these components, as used on p. 1000 for the equivalence `ℰ_{N,ℓ} ∼ ...`. -/
theorem AMUXY.JFA.modifiedWeight_nonneg_of_spatialIndex {n : ℕ} {s γ ℓ : ℝ} (hℓ : (n : ℝ) ≤ ℓ) :
    ∀ a ∈ (derivativeOrders n 0).indices, 0 ≤ aWeight s γ ℓ a := by
  intro a ha
  exact weightBudget_nonneg (abs_nonneg (2 * s + γ)) hℓ
    (⟨a, spatialDerivativeOrders_subset n n ha⟩ : PhaseDerivativeIndex (derivativeOrders n n))

/-- Phase representatives of elements of the weighted energy space `H̃^N_ℓ` are measurable on phase
space. -/
theorem AMUXY.JFA.measurable_modifiedEnergyRepresentative {n : ℕ} {s γ ℓ : ℝ}
    (u : H n (aWeight s γ ℓ)) : Measurable u.representative := by
  let a : PhaseDerivativeIndex (derivativeOrders n n) := ⟨0, (derivativeOrders n n).zero_mem⟩
  change Measurable (phaseComponentRepresentative _ u.components a.val)
  simp only [phaseComponentRepresentative_apply]
  exact (((continuous_bracket_rpow (aWeight s γ ℓ a.val)).inv₀
    (fun z => (bracket_rpow_pos z _).ne')).measurable.comp measurable_snd).mul
    (Lp.stronglyMeasurable _).measurable

/-- The local solution of Remark 5.3 (p. 987) has a jointly measurable representative `g(t, z)` that
satisfies the paper's weak equation on `[0, T]`. Its graph curve is square integrable in time, and
its time–energy size is at most `r ≤ cap`. The solution is that of
`exists_modifiedNonlinearEnergySolution_below`. Its spatial `L²` part has a joint representative `g`
(`exists_spatialJointRepresentative`), and `modifiedNonlinearWeakSolution_physical_test` gives the
physical weak equation. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_modifiedLocalPhysicalSolution
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {n : ℕ} (hn : 4 ≤ n)
    {ℓ : ℝ} (hℓ : (n : ℝ) ≤ ℓ) {cap : ℝ} (hcap : 0 < cap) :
    ∃ T δ r : ℝ, 0 < T ∧ 0 < δ ∧ 0 < r ∧ r ≤ cap ∧
      ∀ u₀ : H n (aWeight s γ ℓ), ‖u₀‖ ≤ δ →
        ∃ (g : ℝ × Phase → ℝ) (u : ℝ → W K n |2 * s + γ| ℓ),
          IsPhysicalWeakSolution K T u₀.representative (fun t z => g (t, z)) ∧
          MemLp u 2 (volume.restrict (Ioo 0 T)) ∧
          (∀ᵐ t ∂volume.restrict (Ioo 0 T),
            (u t).toEnergy.representative =ᵐ[volume] fun z => g (t, z)) ∧
          phaseTimeEnergySize (volume.restrict (Ioo 0 T)) u ≤ ENNReal.ofReal r := by
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by
    have h := (le_max_right (-3 : ℝ) (-3 / 2 - 2 * s)).trans_lt hγ
    linarith
  have hn' : 3 ≤ n := by omega
  obtain ⟨L₁, L₂, Γ, h₁, h₂, hΓ, T, δ, r, R, hT, hδ, hr, hr', hLocal⟩ :=
    hK.exists_modifiedNonlinearEnergySolution_below hsoft hβ hn hℓ hcap
  refine ⟨T, δ, r, hT, hδ, hr, hr', fun u₀ h₀ => ?_⟩
  obtain ⟨P, hP, u, hu, hF, hSol, hSize⟩ := hLocal u₀ h₀
  let J := spatialDissipationRestriction hK (M := n)
    (modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ)
  have hMem : MemLp (fun t => J (u t)) 2 P.μ := J.comp_memLp' hu
  obtain ⟨g, hg, hRep⟩ := exists_spatialJointRepresentative hMem
  have hRep' : ∀ᵐ t ∂P.μ, (u t).toEnergy.representative =ᵐ[volume] fun z => g (t, z) := by
    filter_upwards [hRep] with t ht
    exact (dissipationRestriction_representative hK _ _ (u t)).symm.trans ht
  have hPhysical : IsPhysicalWeakSolution K P.T u₀.representative (fun t z => g (t, z)) :=
    ⟨measurable_modifiedEnergyRepresentative u₀, hg, fun φ =>
      hK.modifiedNonlinearWeakSolution_physical_test hsoft hγ hn' hℓ P L₁ L₂ Γ hP h₁ h₂ hΓ
        hu hF hSol (fun t z => g (t, z)) (fun t => hg.comp (by fun_prop)) hRep' φ⟩
  rw [hP.time_eq] at hPhysical
  rw [hP.measure_eq] at hu hRep' hSize
  exact ⟨g, u, hPhysical, hu, hRep', hSize⟩

end KineticTheory.Boltzmann
