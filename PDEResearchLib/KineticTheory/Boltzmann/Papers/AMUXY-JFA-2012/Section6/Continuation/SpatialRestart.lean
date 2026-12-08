import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.FrozenTrace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.EvolutionSegments
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Bounds.ModifiedEnergy

/-!
# A uniform restart time for the small spatial energy ball

This file combines the local existence of Theorem 5.5 with the global energy estimate of Proposition
6.5. There is a modified energy `ℰ`, equivalent to the squared norm (`‖v‖²/2 ≤ ℰ(v) ≤ 3‖v‖²/2`) and
nonincreasing along solutions in a small ball (Proposition 6.5: `d/dt ℰ_N + D_N ≤ C E_N^{1/2} D_N`),
and a common lifespan `T` such that every initial state with `ℰ(u₀) ≤ ε²/2` has a local solution on
`(0, t)` for some `t ∈ (T/2, T)` that stays in the same ball. This is the hypothesis of the
continuation argument.

## Main results

* `spatialNonlinearSolution_trace`: local solutions satisfy the reference trace equation.
* `IsPowerLawNonCutoff.exists_spatialRestart`: the uniform restart statement.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "X" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex
local notation "V" => fun N => RegularizedTestSpace N 0 (fun _ => 0)
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "Data" => fun K N => LinearEvolutionData (V N) (W K N) (H N)

/-- A local solution in the small ball has the same autonomous trace
derivative as the reference record of the frozen solver. -/
theorem spatialNonlinearSolution_trace {K : CollisionKernel 3} {N : ℕ}
    (P Q : Data K N) {T c R : ℝ}
    (L₁ L₂ : W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (Γ : W K N →L[ℝ] W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (hP : FrozenIterationData isTransportWeight_spatial T c R L₁ Γ 0 P)
    (hQ : FrozenIterationData isTransportWeight_spatial T c R L₁ Γ 0 Q)
    {v : H N} {u : ℝ → W K N} (hu : MemLp u 2 Q.μ)
    (hF : MemLp (fun t => Γ (u t) (u t) - L₂ (u t)) 2 Q.μ)
    (hSol : Q.IsWeakSolution v (fun t => Γ (u t) (u t) - L₂ (u t)) u) :
    let f (u : W K N) := Γ u u - L₂ u
    IsTracePrimitive 0 T (P.gelfand.j v) (P.gelfand.j ∘ PhaseDissipationSpace.toEnergy ∘ u)
      (P.autonomousDeriv f ∘ u) := by
  intro f
  obtain ⟨hj, hr⟩ := hQ.trace_eq (fun _ _ _ => le_rfl) hP (f ∘ u) u
  rw [← P.weakSolutionDeriv_eq_autonomousDeriv hP.autonomousForm, ← hj, ← hr, ← hQ.time_eq,
    ← hQ.inc_eq]
  exact ⟨Q.integrable_weakSolutionDeriv hF hu, Q.ae_eq_weakSolutionTrace_primitive hF hu hSol⟩

/-- The small-data local spatial solver admits a common lifespan and a
restart in the same modified energy ball. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_spatialRestart
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) :
    ∃ L₁ L₂ : W K N →L[ℝ] W K N →L[ℝ] ℝ,
      ∃ Γ : W K N →L[ℝ] W K N →L[ℝ] W K N →L[ℝ] ℝ,
      (∀ f h : X,
        let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
        L₁ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.first.pairing K [] []
          (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val)) ∧
      (∀ f h : X,
        let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
        L₂ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.second.pairing K
          [] []
          (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val)) ∧
      (∀ f g h : X,
        let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
        Γ (L f) (L g) (L h) = ∑ a : Ix (derivativeOrders N 0), spatialEnergyCoreTerm hK a f g h) ∧
      ∃ T R ε : ℝ, 0 < T ∧ 0 < ε ∧ ∃ P : Data K N,
        FrozenIterationData isTransportWeight_spatial T (1 / 60) R L₁ Γ 0 P ∧
        ∃ E : H N → ℝ, (∀ v, ‖v‖ ^ 2 / 2 ≤ E v ∧ E v ≤ 3 * ‖v‖ ^ 2 / 2) ∧
        ∀ u₀ : H N, E u₀ ≤ ε ^ 2 / 2 → ∃ t ∈ Ioo (T / 2) T, ∃ u₁ u,
          let f (v : W K N) := Γ v v - L₂ v
          EvolutionSegment PhaseDissipationSpace.toEnergy P.gelfand.j
            (P.autonomousDeriv f) f E 0 t u₀ u₁ u := by
  obtain ⟨C₁, hC₁, L₁, hL₁, h₁⟩ := hK.exists_spatialParticleEnergyForm hsoft N
  obtain ⟨C₃, hC₃, L₂, hL₂, h₂⟩ := hK.exists_spatialMixedEnergyForm hsoft N
  obtain ⟨C₂, hC₂, Γ, hBound, hΓ⟩ := hK.exists_spatialEnergyCollisionForm hsoft hγ hN
  obtain ⟨δ, θ, r, c, _, _, hr, hc, hCompare, hEnergy⟩ :=
    hK.exists_integrated_spatialModifiedEnergy hsoft hγ hN L₁ L₂ Γ h₁ h₂ hΓ hC₂ hBound
  have hPart (u : W K N) : 3 * (1 / 60 : ℝ) * phaseCollisionNorm u ^ 2 -
      C₁ * ‖u.toEnergy‖ ^ 2 ≤ L₁ u u := by
    simpa only [show (3 : ℝ) * (1 / 60) = 1 / 20 by norm_num] using hL₁ u
  obtain ⟨T, ε, ρ, R, hT, hε, hρ, hρr, hLocal⟩ :=
    exists_nonlinearEnergySolution_below hK hsoft (fun _ _ _ => le_rfl) isTransportWeight_spatial
      (fun _ _ => by norm_num) hC₁ hC₂ hC₃ (by norm_num) L₁ L₂ Γ hPart hL₂ hBound hr
  obtain ⟨P, hP, _, _, _, _, _⟩ := hLocal 0 (by simpa only [norm_zero] using hε.le)
  refine ⟨L₁, L₂, Γ, h₁, h₂, hΓ, T, R, ε, hT, hε, P, hP,
    spatialModifiedEnergy (by omega) δ θ, hCompare, fun v hv => ?_⟩
  have hv' : ‖v‖ ≤ ε := by nlinarith only [(hCompare v).1, hv, norm_nonneg v, hε.le]
  obtain ⟨Q, hQ, u, hu, hF, he, hBall⟩ := hLocal v hv'
  have hSmall : ∀ᵐ t ∂Q.μ, ‖(u t).toEnergy‖ ≤ r := by
    filter_upwards [((phaseTimeEnergySize_eq_le _ _ _).mp hBall).1] with t ht
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hρ.le] at ht
    exact ht.trans hρr
  have hPrim := spatialNonlinearWeakSolution_momentPrimitives hK hsoft hγ hN
    Q L₁ L₂ Γ hQ h₁ h₂ hΓ hu hSmall hF he
  have hForward := spatialNonlinearSolution_forwardEnergy hK hsoft hγ (by omega)
    Q L₁ L₂ Γ hQ hC₃ hL₂ h₁ h₂ hu hF he
  have hE := hEnergy (hQ.measure_eq ▸ hu) (hQ.measure_eq ▸ hSmall)
    (hQ.time_eq ▸ hPrim) (hQ.measure_eq ▸ hForward)
  have hMono : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      spatialModifiedEnergy (by omega : 0 < N) δ θ (u t).toEnergy ≤
        spatialModifiedEnergy (by omega : 0 < N) δ θ v := by
    filter_upwards [hE, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht ht'
    have hNonneg : 0 ≤ c * (∫ τ in 0..t, spatialMacroMicroDissipation (u τ)) :=
      mul_nonneg hc.le (intervalIntegral.integral_nonneg ht'.1.le fun _ _ => by
        unfold spatialMacroMicroDissipation spatialMicroscopicDissipation
        positivity)
    linarith only [ht, hNonneg]
  let f (u : W K N) := Γ u u - L₂ u
  have hTrace := spatialNonlinearSolution_trace P Q L₁ L₂ Γ hP hQ hu hF he
  obtain ⟨t, ht, hSegment⟩ := exists_evolutionSegment_of_local
    (A := PhaseDissipationSpace.toEnergy) (j := P.gelfand.j)
    (r := P.autonomousDeriv f) (f := f) hT (hQ.measure_eq ▸ hu) (hQ.measure_eq ▸ hF) hTrace hMono
  exact ⟨t, ht, (u t).toEnergy, u, hSegment⟩

end KineticTheory.Boltzmann.AMUXY.JFA
