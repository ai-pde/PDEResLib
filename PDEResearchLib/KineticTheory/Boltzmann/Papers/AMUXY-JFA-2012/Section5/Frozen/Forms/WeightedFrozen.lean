import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Iteration.IterationAssembly
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Forms.FrozenEnergyBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Forms.WeightedCollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedPhase.MixedFormExtension

/-!
# Hahn–Banach existence for the weighted frozen equation

This file specializes the Section 5 iteration to the polynomially weighted space `H^N_ℓ` (Section
5.1 of the paper, Proposition 5.1 and Theorem 5.2). The weight exponent of the component `∂^α_β` is
`ℓ − |β|`, so that one velocity derivative uses one power of `⟨v⟩`. The frozen equation (5.1) is
solved by the abstract linear evolution framework, whose existence proof is a Hahn–Banach (Lions)
argument, and the nonlinear iteration of `IterationAssembly` then gives the local solution.

## Main results

* `antitone_polynomialWeightExponent`, `polynomialWeightExponent_add_velocity`: the weight exponents
  `ℓ − |β|`.
* `IsPowerLawNonCutoff.exists_weightedFrozenEnergySolution`: the frozen equation in `H^N_ℓ` with a
  viscosity-independent energy bound (the analogue of (5.5)).
* `IsPowerLawNonCutoff.exists_weightedNonlinearEnergySolution`: the local nonlinear solution of
  Theorem 5.2 for small data.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "D" => phaseCollisionNorm
local notation "W" => MixedDerivativeGraph
local notation "S" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex

/-- The polynomial weight decreases as the velocity derivative order increases. -/
private theorem AMUXY.JFA.antitone_polynomialWeightExponent (ℓ : ℝ) :
    Antitone (polynomialWeightExponent ℓ) :=
  fun _ _ h => sub_le_sub_left (Nat.cast_le.mpr (velocityOrder_mono h)) _

/-- One velocity derivative uses one power of the polynomial weight in Theorem 5.2. -/
theorem AMUXY.JFA.polynomialWeightExponent_add_velocity (ℓ : ℝ) (a : PhaseMultiIndex 3 3)
    (i : Fin 3) :
    polynomialWeightExponent ℓ a ≤ polynomialWeightExponent ℓ
      (a + Pi.single (Sum.inr i) 1) + 1 := by
  have h : velocityOrder (a + Pi.single (Sum.inr i) 1) = velocityOrder a + 1 := by
    simp only [velocityOrder, Pi.add_apply, Finset.sum_add_distrib]
    congr 1
    simp [Pi.single_apply]
  simp only [polynomialWeightExponent, h, Nat.cast_add, Nat.cast_one]
  linarith

/-- For the soft-potential parameters of Theorem 1.3, furnish the forms
for the weighted version of (5.1) and solve the frozen equation in the
framework. The energy bound is independent of the viscosity. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedFrozenEnergySolution
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {n : ℕ} {ℓ : ℝ}
    (hn : 6 ≤ n) (hℓ : (n : ℝ) ≤ ℓ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L₁ L₂ : W K n 1 ℓ →L[ℝ] W K n 1 ℓ →L[ℝ] ℝ,
      ∃ Γ : W K n 1 ℓ →L[ℝ] W K n 1 ℓ →L[ℝ] W K n 1 ℓ →L[ℝ] ℝ,
      (∀ f h : S, L₁ (hK.smoothGraphLinear n 1 ℓ f) (hK.smoothGraphLinear n 1 ℓ h) =
        ∑ a : Ix (derivativeOrders n n), FixedCollisionInput.first.energyComponentCore hK a.val
          (polynomialWeightExponent ℓ a.val) f h) ∧
      (∀ f h : S, L₂ (hK.smoothGraphLinear n 1 ℓ f) (hK.smoothGraphLinear n 1 ℓ h) =
        ∑ a : Ix (derivativeOrders n n), FixedCollisionInput.second.energyComponentCore hK a.val
          (polynomialWeightExponent ℓ a.val) f h) ∧
      (∀ f g h : S, Γ (hK.smoothGraphLinear n 1 ℓ f) (hK.smoothGraphLinear n 1 ℓ g)
        (hK.smoothGraphLinear n 1 ℓ h) =
        ∑ a : Ix (derivativeOrders n n),
          (-1 : ℝ) ^ (∑ i, a.val i) * phaseBackgroundPairing K (maxwellianDerivative []) f g
            (smoothPhaseDerivatives (phaseBracketMul (2 * polynomialWeightExponent ℓ a.val)
              (smoothPhaseDerivatives h a.val)) a.val)) ∧
      ∀ {T : ℝ}, 0 < T → ∀ {f : ℝ → W K n 1 ℓ},
      MemLp f 2 (volume.restrict (Ioo 0 T)) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(f t).toEnergy‖ ≤ ε) →
      ∀ u₀ : PhaseSobolevSpace (derivativeOrders n n)
        (ContinuousWeight.bracketRpow (Vel 3) ∘ (fun a => 1 * polynomialWeightExponent ℓ a)),
      ∃ P : LinearEvolutionData
          (RegularizedTestSpace n n (fun a => 1 * polynomialWeightExponent ℓ a))
          (W K n 1 ℓ)
          (PhaseSobolevSpace (derivativeOrders n n) (ContinuousWeight.bracketRpow (Vel 3) ∘
            (fun a => 1 * polynomialWeightExponent ℓ a))),
        P.T = T ∧ P.incWH = PhaseDissipationSpace.toEnergy ∧ P.gardingConst = 1 / 60 ∧
        (∀ t u v, P.gardingForm t u v = L₁ u (P.incVW v) - Γ (f t) u (P.incVW v)) ∧
        ∃ u : Lp (W K n 1 ℓ) 2 P.μ,
          P.IsWeakSolution u₀ (fun t => -L₂ (f t)) u ∧
          (∀ᵐ t ∂P.μ, ‖(u t).toEnergy‖ ^ 2 ≤ P.energyBound u₀ (fun t => -L₂ (f t))) ∧
          (1 / 60 : ℝ) * (∫ t in Ioo 0 P.T, ‖u t‖ ^ 2) ≤
            P.energyBound u₀ (fun t => -L₂ (f t)) := by
  obtain ⟨C₁, hC₁, L₁, hL₁, hL₁core⟩ :=
    hK.exists_particleEnergyForm hsoft zero_le_one hℓ
  obtain ⟨_, _, L₂, _, hL₂core⟩ :=
    hK.exists_mixedEnergyForm hsoft zero_le_one hℓ
  obtain ⟨C₂, hC₂, Γ, hΓ, hΓcore⟩ :=
    hK.exists_weightedEnergyCollisionForm hsoft hn zero_le_one hℓ
  let c : ℝ := 1 / 60
  have hc : 0 < c := by norm_num [c]
  refine ⟨c / (C₂ + 1), by positivity, L₁, L₂, Γ, ?_, ?_, ?_, ?_⟩
  · simpa only [one_mul] using hL₁core
  · simpa only [one_mul] using hL₂core
  · simpa only [one_mul] using hΓcore
  intro T hT f hf hfsmall u₀
  let p (a : PhaseMultiIndex 3 3) := 1 * polynomialWeightExponent ℓ a
  have hp : Antitone p := by simpa only [p, one_mul] using antitone_polynomialWeightExponent ℓ
  have htr : IsTransportWeight p := by simpa only [p, one_mul] using isTransportWeight_polynomial ℓ
  have hs a i : p a ≤ p (a + Pi.single (Sum.inr i) 1) + 1 := by
    simpa only [p, one_mul] using polynomialWeightExponent_add_velocity ℓ a i
  have hd (u : W K n 1 ℓ) : 3 * c * D u ^ 2 - C₁ * ‖u.toEnergy‖ ^ 2 ≤ L₁ u u := by
    rw [show 3 * c = 1 / 20 by norm_num [c]]
    exact hL₁ u
  obtain ⟨P, hPT, hPWH, _, hcP, _, _, _, hPF⟩ :=
    exists_frozenEvolutionData hK hsoft hp htr hs hC₁ hC₂ hc L₁ Γ hd hΓ hT hf hfsmall
  have hF : MemLp (fun t => -L₂ (f t)) 2 P.μ := by
    change MemLp (fun t => -L₂ (f t)) 2 (volume.restrict (Ioo 0 P.T))
    rw [hPT]
    exact (L₂.comp_memLp' hf).neg
  obtain ⟨u, hu, he, hd⟩ := P.exists_weak_solution u₀ hF
  refine ⟨P, hPT, hPWH, hcP, hPF, u, hu, ?_, ?_⟩
  · simpa only [hPWH] using he
  · simpa only [hcP, c] using hd

/-- Theorem 5.2 (p. 987) in energy form, for `N ≥ 6` and `ℓ ≥ N`: there are continuous forms `L₁`,
`L₂` and `Γ` on the weighted graph, agreeing on the smooth core with the differentiated weighted
collision pairings, and `T, δ, r > 0` such that every `u₀ ∈ H^N_ℓ` with `‖u₀‖ ≤ δ` has a solution of
the nonlinear weak equation with source `Γ(u, u) − L₂ u` and time-energy size at most `r`, that is
`u ∈ L^∞([0, T]; H^N_ℓ) ∩ L²([0, T]; B^N_ℓ)`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedNonlinearEnergySolution
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {n : ℕ} {ℓ : ℝ}
    (hn : 6 ≤ n) (hℓ : (n : ℝ) ≤ ℓ) :
    let p (a : PhaseMultiIndex 3 3) := 1 * polynomialWeightExponent ℓ a
    let H := PhaseSobolevSpace (derivativeOrders n n) (ContinuousWeight.bracketRpow (Vel 3) ∘ p)
    ∃ L₁ L₂ : W K n 1 ℓ →L[ℝ] W K n 1 ℓ →L[ℝ] ℝ,
      ∃ Γ : W K n 1 ℓ →L[ℝ] W K n 1 ℓ →L[ℝ] W K n 1 ℓ →L[ℝ] ℝ,
      (∀ f h : S, L₁ (hK.smoothGraphLinear n 1 ℓ f) (hK.smoothGraphLinear n 1 ℓ h) =
        ∑ a : Ix (derivativeOrders n n), FixedCollisionInput.first.energyComponentCore hK a.val
          (polynomialWeightExponent ℓ a.val) f h) ∧
      (∀ f h : S, L₂ (hK.smoothGraphLinear n 1 ℓ f) (hK.smoothGraphLinear n 1 ℓ h) =
        ∑ a : Ix (derivativeOrders n n), FixedCollisionInput.second.energyComponentCore hK a.val
          (polynomialWeightExponent ℓ a.val) f h) ∧
      (∀ f g h : S, Γ (hK.smoothGraphLinear n 1 ℓ f) (hK.smoothGraphLinear n 1 ℓ g)
        (hK.smoothGraphLinear n 1 ℓ h) =
        ∑ a : Ix (derivativeOrders n n),
          (-1 : ℝ) ^ (∑ i, a.val i) * phaseBackgroundPairing K (maxwellianDerivative []) f g
            (smoothPhaseDerivatives (phaseBracketMul (2 * polynomialWeightExponent ℓ a.val)
              (smoothPhaseDerivatives h a.val)) a.val)) ∧
      ∃ T δ r R : ℝ, 0 < T ∧ 0 < δ ∧ 0 < r ∧ ∀ u₀ : H, ‖u₀‖ ≤ δ →
        ∃ P : LinearEvolutionData (RegularizedTestSpace n n p) (W K n 1 ℓ) H,
          (∃ ht : IsTransportWeight p, FrozenIterationData ht T (1 / 60) R L₁ Γ 0 P) ∧
          ∃ u : ℝ → W K n 1 ℓ, MemLp u 2 P.μ ∧
            MemLp (fun t => Γ (u t) (u t) - L₂ (u t)) 2 P.μ ∧
            P.IsWeakSolution u₀ (fun t => Γ (u t) (u t) - L₂ (u t)) u ∧
            phaseTimeEnergySize P.μ u ≤ ENNReal.ofReal r := by
  intro p H
  obtain ⟨C₁, hC₁, L₁, hL₁, hL₁core⟩ := hK.exists_particleEnergyForm hsoft zero_le_one hℓ
  obtain ⟨C₃, hC₃, L₂, hL₂, hL₂core⟩ := hK.exists_mixedEnergyForm hsoft zero_le_one hℓ
  obtain ⟨C₂, hC₂, Γ, hΓ, hΓcore⟩ := hK.exists_weightedEnergyCollisionForm hsoft hn zero_le_one hℓ
  refine ⟨L₁, L₂, Γ, ?_, ?_, ?_, ?_⟩
  · simpa only [one_mul] using hL₁core
  · simpa only [one_mul] using hL₂core
  · simpa only [one_mul] using hΓcore
  have hp : Antitone p := by simpa only [p, one_mul] using antitone_polynomialWeightExponent ℓ
  have ht : IsTransportWeight p := by simpa only [p, one_mul] using isTransportWeight_polynomial ℓ
  have hs a i : p a ≤ p (a + Pi.single (Sum.inr i) 1) + 1 := by
    simpa only [p, one_mul] using polynomialWeightExponent_add_velocity ℓ a i
  have hd (u : W K n 1 ℓ) : (3 : ℝ) * (1 / 60) * D u ^ 2 - C₁ * ‖u.toEnergy‖ ^ 2 ≤ L₁ u u := by
    simpa only [show (3 : ℝ) * (1 / 60) = 1 / 20 by norm_num] using hL₁ u
  obtain ⟨T, δ, r, R, hT, hδ, hr, hw⟩ :=
    exists_nonlinearEnergySolution hK hsoft (N := n) (M := n) hp ht hs hC₁ hC₂ hC₃
      (by norm_num : 0 < (1 / 60 : ℝ)) L₁ L₂ Γ hd hL₂ hΓ
  refine ⟨T, δ, r, R, hT, hδ, hr, fun u₀ hu₀ => ?_⟩
  obtain ⟨P, hP, u, hu⟩ := hw u₀ hu₀
  exact ⟨P, ⟨ht, hP⟩, u, hu⟩

end KineticTheory.Boltzmann
