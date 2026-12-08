import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Balance.ModifiedEnergyControl
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.WeightedContinuation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.EvolutionSegments

/-! # The same uniform restart for the modified weighted space

This file proves the continuation step of Theorem 1.5. A local solution of Remark 5.3 is restarted
from a sublevel set of a weighted energy `E` that is equivalent to `‖·‖²_{H̃^N_ℓ}`. In the paper
this is the combination `C₁ E_N + C₂ [g₂]²_N` before Proposition 6.7 (p. 1006). The restart time is
uniform on the sublevel set, and `E` stays below its initial value on the segment.

## Main result

* `IsPowerLawNonCutoff.exists_modifiedRestart`: collision forms, frozen iteration data, a restart
  time `T`, a level `e` and an energy `E` with `m ‖v‖² ≤ E v ≤ M ‖v‖²`, such that every datum with
  `E u₀ ≤ e` starts an `EvolutionSegment` up to some time in `(T/2, T)`.

The energy control comes from `ModifiedEnergyControl.lean`; the trace identification for the restart
comes from `WeightedContinuation.lean`.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "Ix" => PhaseDerivativeIndex
local notation "X" => smoothCollisionCore
local notation "pw" => modifiedWeightExponent
local notation "W" => fun K n s γ ℓ => MixedDerivativeGraph K n |2 * s + γ| ℓ
local notation "H" => fun n s γ ℓ => PhaseSobolevSpace (derivativeOrders n n)
  (ContinuousWeight.bracketRpow (Vel 3) ∘ pw s γ ℓ)
local notation "Data" => fun K n s γ ℓ => LinearEvolutionData (RegularizedTestSpace n n (pw s γ ℓ))
  (W K n s γ ℓ) (H n s γ ℓ)

/-- A sublevel set of the combined weighted energy admits a uniform positive restart time, with the
weight and derivative count of Theorem 1.5. The energy `E` is comparable to `‖·‖²_{H̃^N_ℓ}` and
plays the role of the functional `ℰ_{N,ℓ}` of Proposition 6.7 (p. 1006). Each segment ends at a time
in `(T/2, T)` and keeps `E` below its initial value. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_modifiedRestart
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {n : ℕ} (hn : 4 ≤ n) {ℓ : ℝ} (hℓ : (n : ℝ) ≤ ℓ) :
    ∃ L₁ L₂ : W K n s γ ℓ →L[ℝ] W K n s γ ℓ →L[ℝ] ℝ,
      ∃ Γ : W K n s γ ℓ →L[ℝ] W K n s γ ℓ →L[ℝ] W K n s γ ℓ →L[ℝ] ℝ,
      (∀ f h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
        L₁ (L f) (L h) = ∑ a : Ix (derivativeOrders n n),
          FixedCollisionInput.first.energyComponentCore hK a.val (pw s γ ℓ a.val) f h) ∧
      (∀ f h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
        L₂ (L f) (L h) = ∑ a : Ix (derivativeOrders n n),
          FixedCollisionInput.second.energyComponentCore hK a.val (pw s γ ℓ a.val) f h) ∧
      (∀ f g h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
        Γ (L f) (L g) (L h) = ∑ a : Ix (derivativeOrders n n), (-1 : ℝ) ^ (∑ i, a.val i) *
          phaseBackgroundPairing K (maxwellianDerivative []) f g
            (smoothPhaseDerivatives (phaseBracketMul (2 * pw s γ ℓ a.val)
              (smoothPhaseDerivatives h a.val)) a.val)) ∧
      ∃ T R e m M : ℝ, 0 < T ∧ 0 < e ∧ 0 < m ∧ 0 < M ∧ ∃ P : Data K n s γ ℓ,
        FrozenIterationData (isTransportWeight_modified s γ ℓ) T (1 / 60) R L₁ Γ 0 P ∧
        ∃ E : H n s γ ℓ → ℝ, (∀ v, m * ‖v‖ ^ 2 ≤ E v ∧ E v ≤ M * ‖v‖ ^ 2) ∧
        ∀ u₀ : H n s γ ℓ, E u₀ ≤ e → ∃ t ∈ Ioo (T / 2) T, ∃ u₁ u,
          let f (v : W K n s γ ℓ) := Γ v v - L₂ v
          EvolutionSegment PhaseDissipationSpace.toEnergy P.gelfand.j
            (P.autonomousDeriv f) f E 0 t u₀ u₁ u := by
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by
    linarith [(le_max_right (-3 : ℝ) (-3 / 2 - 2 * s)).trans_lt hγ]
  obtain ⟨cap, m, M, hcap, hm, hM, E, hComp, hE⟩ :=
    hK.exists_integrated_modifiedEnergy hsoft hγ hn hℓ
  obtain ⟨L₁, L₂, Γ, h₁, h₂, hΓ, T, δ, r, R, hT, hδ, hr, hrcap, hLocal⟩ :=
    hK.exists_modifiedNonlinearEnergySolution_below hsoft hβ hn hℓ hcap
  obtain ⟨P, hP, _, _, _, _, _⟩ := hLocal 0 (by simpa only [norm_zero] using hδ.le)
  refine ⟨L₁, L₂, Γ, h₁, h₂, hΓ, T, R, m * δ ^ 2, m, M, hT, by positivity,
    hm, hM, P, hP, E, hComp, fun v hv => ?_⟩
  have hSq : ‖v‖ ^ 2 ≤ δ ^ 2 := le_of_mul_le_mul_left ((hComp v).1.trans hv) hm
  have hv₁ : ‖v‖ ≤ δ := (sq_le_sq₀ (norm_nonneg _) hδ.le).mp hSq
  obtain ⟨Q, hQ, u, hu, hF, hSol, hSize⟩ := hLocal v hv₁
  have hSmall : ∀ᵐ t ∂Q.μ, ‖(u t).toEnergy‖ ≤ cap := by
    filter_upwards [((phaseTimeEnergySize_eq_le _ _ _).mp hSize).1] with t ht
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hr.le] at ht
    exact ht.trans hrcap
  have hΓ' (f g h : X) :
      let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
      Γ (L f) (L g) (L h) = phaseBackgroundPairing K (maxwellianDerivative []) f g
        (phaseEnergyTestAdjointCore (derivativeOrders n n) (pw s γ ℓ) h) := by
    exact (hΓ f g h).trans ((hK.physicalPhaseCollision_phaseEnergyTestAdjointCore
      (derivativeOrders n n) (pw s γ ℓ) f g h).symm.trans
        (hK.physicalPhaseCollision_eq_core f g _))
  have hMono := hE Q hT L₁ L₂ Γ hQ h₁ h₂ hΓ' hu hF hSol hSmall
  let f (v : W K n s γ ℓ) := Γ v v - L₂ v
  have hTrace := modifiedNonlinearSolution_trace P Q L₁ L₂ Γ hP hQ hu hF hSol
  obtain ⟨t, ht, hSegment⟩ := exists_evolutionSegment_of_local
    (A := PhaseDissipationSpace.toEnergy) (j := P.gelfand.j)
    (r := P.autonomousDeriv f) (f := f) hT (hQ.measure_eq ▸ hu) (hQ.measure_eq ▸ hF) hTrace hMono
  exact ⟨t, ht, (u t).toEnergy, u, hSegment⟩

end KineticTheory.Boltzmann.AMUXY.JFA
