import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».VelocityEstimates
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Forms.WeightedFrozen
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.GlobalSpatialExistence
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.GlobalModifiedExistence

/-!
# AMUXY JFA 2012: main results

This file collects the public entry points of the formalization of R. Alexandre, Y. Morimoto, S.
Ukai, C.-J. Xu and T. Yang, *The Boltzmann equation without angular cutoff in the whole space: I,
Global existence for soft potential*, J. Funct. Anal. 262 (2012) 915–1010.

## Main results

* Theorem 1.1: `linearized_coercivity` on the non-isotropic form domain.
* Theorem 1.2: `IsPowerLawNonCutoff.exists_norm_collisionForm_le`.
* Theorem 1.3: `IsPowerLawNonCutoff.local_weighted_existence_of_moderate_softPotential` on the range
  `γ + 2s > -3/2`.
* Theorem 1.4: `IsPowerLawNonCutoff.globalExistence_L2`.
* Theorem 1.5: `IsPowerLawNonCutoff.globalExistence_classical`.

The existence results use the paper's physical weak equation.

## Implementation notes

* Theorem 1.1 is a repackaging of `exists_microscopic_energy_bounds_on_formDomain`: the lower
  constant is the inverse of the comparison constant, and the upper constant is `2`, coming from
  `(L g, g) ≤ 2 (L₁ g, g)`.
* Theorem 1.3 is proved here from the weighted local energy solution of Section 5
  (`exists_weightedNonlinearEnergySolution`, the paper's Theorem 5.2) by choosing a jointly
  measurable representative and checking the physical test equation. The paper states Theorem 1.3
  for all `γ > -3`; the very soft range `-3 < γ ≤ -3/2 - 2s` is not covered here.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "W" => MixedDerivativeGraph
local notation "H" => fun n p => PhaseSobolevSpace (derivativeOrders n n)
  (ContinuousWeight.bracketRpow V ∘ p)

/-- Theorem 1.1. The linearized form is equivalent to the non-isotropic energy
on the microscopic subspace, with the upper bound on the full form domain. -/
theorem AMUXY.JFA.linearized_coercivity {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ c C : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ 0 < C ∧ C ≠ ⊤ ∧
      ∀ g : V → ℝ, Measurable g → MemLp g 2 volume → nonIsotropicEnergy K g ≠ ⊤ →
      c * nonIsotropicEnergy K (fun v => g v - macroProj 0 1 g v) ≤ linearizedDirichletForm K g ∧
        linearizedDirichletForm K g ≤ C * nonIsotropicEnergy K g := by
  obtain ⟨A, hA, hAfin, h⟩ := exists_microscopic_energy_bounds_on_formDomain hK
  refine ⟨A⁻¹, 2, ENNReal.inv_pos.mpr hAfin, ENNReal.inv_ne_top.mpr hA.ne',
    by norm_num, by simp, fun g hg hL hE => ?_⟩
  obtain ⟨hl, hu⟩ := h g hg hL hE
  exact ⟨(ENNReal.inv_mul_le_iff hA.ne' hAfin).mpr hl, hu⟩

/-- Theorem 1.3 on the moderate soft-potential range. The energy solution in
the polynomial weight satisfies the physical test equation and belongs to
the finite-time spaces of Theorem 5.2. -/
theorem NonCutoff.IsPowerLawNonCutoff.local_weighted_existence_of_moderate_softPotential
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hsoft : SoftPotential s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {n : ℕ} (hn : 6 ≤ n) {ℓ : ℝ} (hℓ : (n : ℝ) ≤ ℓ) :
    let p := fun a => 1 * polynomialWeightExponent ℓ a
    ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ ∀ u₀ : H n p, ‖u₀‖ ≤ ε →
      ∃ (g : ℝ × Phase → ℝ) (u : ℝ → W K n 1 ℓ),
        IsPhysicalWeakSolution K T u₀.representative (fun t z => g (t, z)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), (u t).toEnergy.representative =ᵐ[volume] fun z =>
          g (t, z)) ∧ MemLp u 2 (volume.restrict (Ioo 0 T)) ∧
        MemLp (fun t => (u t).toEnergy) ⊤ (volume.restrict (Ioo 0 T)) := by
  intro p
  obtain ⟨L₁, L₂, Γ, h₁, h₂, hΓ, T, ε, r, R, hT, hε, hr, hLoc⟩ :=
    hK.exists_weightedNonlinearEnergySolution hsoft hn hℓ
  refine ⟨T, ε, hT, hε, fun u₀ h₀ => ?_⟩
  obtain ⟨P, ⟨hTransport, hP⟩, u, hu, hF, hSol, hSize⟩ := hLoc u₀ h₀
  have hstep : ∀ a i, p a + (s + γ / 2) ≤ p (a + Pi.single (Sum.inr i) 1) + 1 := by
    intro a i
    have hBudget : p a ≤ p (a + Pi.single (Sum.inr i) 1) + 1 := by
      simpa only [p, one_mul] using polynomialWeightExponent_add_velocity ℓ a i
    linarith [show γ + 2 * s ≤ 0 from hsoft]
  let J := spatialDissipationRestriction hK (N := n) (M := n) (p := p) fun a ha =>
    weightBudget_nonneg zero_le_one hℓ
      (⟨a, spatialDerivativeOrders_subset n n ha⟩ : PhaseDerivativeIndex (derivativeOrders n n))
  obtain ⟨g, hg, hRep⟩ := exists_spatialJointRepresentative (J.comp_memLp' hu)
  have hRep' : ∀ᵐ t ∂P.μ, (u t).toEnergy.representative =ᵐ[volume] fun z => g (t, z) := by
    filter_upwards [hRep] with t ht
    exact (dissipationRestriction_representative hK _ _ (u t)).symm.trans ht
  have hMeas₀ : Measurable u₀.representative := by
    let a : PhaseDerivativeIndex (derivativeOrders n n) :=
      ⟨0, (derivativeOrders n n).zero_mem⟩
    change Measurable (phaseComponentRepresentative _ u₀.components a.val)
    simp only [phaseComponentRepresentative_apply]
    exact (((continuous_bracket_rpow (p a.val)).inv₀
      (fun z => (bracket_rpow_pos z _).ne')).measurable.comp measurable_snd).mul
      (Lp.stronglyMeasurable _).measurable
  have hPhysical : IsPhysicalWeakSolution K P.T u₀.representative (fun t z => g (t, z)) := by
    refine ⟨hMeas₀, hg, fun φ => ?_⟩
    exact hK.weightedNonlinearWeakSolution_physical_test hsoft hγ (by omega) hℓ zero_le_one
      hstep P L₁ L₂ Γ hP (by simpa only [one_mul] using h₁) (by simpa only [one_mul] using h₂)
      (by simpa only [one_mul] using hΓ) hu hF hSol (fun t z => g (t, z))
      (fun t => hg.comp (by fun_prop)) hRep' φ
  have hTop : MemLp (fun t => (u t).toEnergy) ⊤ P.μ :=
    ⟨(PhaseDissipationSpace.toEnergy.comp_memLp' hu).1,
      lt_of_le_of_lt ((le_max_left _ _).trans hSize) ENNReal.ofReal_lt_top⟩
  rw [hP.time_eq] at hPhysical
  rw [hP.measure_eq] at hu hRep' hTop
  exact ⟨g, u, hPhysical, hRep', hu, hTop⟩

end KineticTheory.Boltzmann
