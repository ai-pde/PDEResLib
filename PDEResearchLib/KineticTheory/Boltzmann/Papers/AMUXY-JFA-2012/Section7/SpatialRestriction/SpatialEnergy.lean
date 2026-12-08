import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.SpatialRestriction.WeakEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.SpatialRestart

/-! # The spatial energy of the modified weighted solution

The weighted energy of §6.2 adds the microscopic functional `[g₂]²_N` to the unweighted energy `ℰ_N`
of Section 6.1 (p. 1006, before Proposition 6.7). This file supplies the `ℰ_N` part for a modified
weighted solution. Its restriction to the unweighted spatial components satisfies the moment
equations (6.3) and the forward energy inequality of Proposition 6.5 (p. 1000).

## Main result

* `IsPowerLawNonCutoff.exists_spatialEnergyControl_of_modified`: there are a cap, a constant `c > 0`
  and an energy `E` on `H^N_x L²_v` with `‖v‖²/2 ≤ E v ≤ 3‖v‖²/2` such that every modified weighted
  solution of size at most the cap satisfies `E(R₀ u(t)) + c ∫₀ᵗ D_N ≤ E(R₀ u₀)`. Here `R₀`
  restricts to the spatial components and `D_N` is the macro–micro dissipation of Section 6.1. The
  moment primitives `SpatialMomentPrimitives` hold for the restriction.

The proof combines `IsPowerLawNonCutoff.modifiedSolution_spatialWeakSolution` with the integrated
spatial energy estimate of Section 6.

## Proof outline

The spatial forms `L₁`, `L₂`, `G` of Section 6.1 and the integrated estimate
`exists_integrated_spatialModifiedEnergy` provide the energy `E`, the constant `c` and a radius `r`.
The cap is `r / (1 + ‖R₀‖)`, so the restricted solution stays in the ball of radius `r`. A frozen
iteration record `P` for the spatial space is constructed (`exists_frozenIterationData`).
`IsPowerLawNonCutoff.modifiedSolution_spatialWeakSolution` shows that the restriction solves the
spatial equation of `P`. The moment primitives and the forward energy inequality of Section 6 then
apply.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "X" => smoothCollisionCore
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun n m p => PhaseSobolevSpace (derivativeOrders n m) (w ∘ p)
local notation "W" => fun K n m p => PhaseDissipationSpace K (derivativeOrders n m) (w ∘ p)
local notation "V" => RegularizedTestSpace
local notation "pw" => modifiedWeightExponent
local notation "J" => PhaseDerivativeIndex

/-- Section 6.1's energy and moment primitives hold for the spatial restriction of every
sufficiently small modified weighted solution. The energy `E` is comparable to `‖·‖²_{H^N_x L²_v}`,
and `E(R₀ u(t)) + c ∫₀ᵗ D_N ≤ E(R₀ u₀)` is the integrated form of Proposition 6.5 (p. 1000) for the
restricted solution. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_spatialEnergyControl_of_modified
    {K : CollisionKernel 3} {s γ ℓ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {n : ℕ} (hn : 3 ≤ n) (hℓ : (n : ℝ) ≤ ℓ) :
    let hp := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
    let R := spatialDissipationRestriction hK (M := n) hp
    let R₀ := spatialEnergyRestriction hp (M := n)
    ∃ cap c : ℝ, 0 < cap ∧ 0 < c ∧ ∃ E : H n 0 (fun _ => 0) → ℝ,
      (∀ v, ‖v‖ ^ 2 / 2 ≤ E v ∧ E v ≤ 3 * ‖v‖ ^ 2 / 2) ∧
      ∀ (Q : LinearEvolutionData (V n n (pw s γ ℓ)) (W K n n (pw s γ ℓ)) (H n n (pw s γ ℓ)))
        {T a b : ℝ}, 0 < T →
        ∀ (A B : W K n n (pw s γ ℓ) →L[ℝ] W K n n (pw s γ ℓ) →L[ℝ] ℝ)
          (Γ : W K n n (pw s γ ℓ) →L[ℝ] W K n n (pw s γ ℓ) →L[ℝ] W K n n (pw s γ ℓ) →L[ℝ] ℝ),
        FrozenIterationData (isTransportWeight_modified s γ ℓ) T a b A Γ 0 Q →
        (∀ f h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
          A (L f) (L h) = ∑ j : J (derivativeOrders n n),
            FixedCollisionInput.first.energyComponentCore hK j.val (pw s γ ℓ j.val) f h) →
        (∀ f h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
          B (L f) (L h) = ∑ j : J (derivativeOrders n n),
            FixedCollisionInput.second.energyComponentCore hK j.val (pw s γ ℓ j.val) f h) →
        (∀ f g h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
          Γ (L f) (L g) (L h) = phaseBackgroundPairing K (maxwellianDerivative []) f g
            (phaseEnergyTestAdjointCore (derivativeOrders n n) (pw s γ ℓ) h)) →
        ∀ {u₀ : H n n (pw s γ ℓ)} {u : ℝ → W K n n (pw s γ ℓ)},
          MemLp u 2 Q.μ → MemLp (fun t => Γ (u t) (u t) - B (u t)) 2 Q.μ →
          Q.IsWeakSolution u₀ (fun t => Γ (u t) (u t) - B (u t)) u →
          (∀ᵐ t ∂Q.μ, ‖(u t).toEnergy‖ ≤ cap) →
          SpatialMomentPrimitives hK hsoft hγ hn T (R₀ u₀) (R ∘ u) ∧
          ∀ᵐ t ∂Q.μ, E (R₀ (u t).toEnergy) +
            c * (∫ τ in 0..t, spatialMacroMicroDissipation (R (u τ))) ≤ E (R₀ u₀) := by
  intro hp R R₀
  obtain ⟨C₁, hC₁, L₁, hL₁, h₁⟩ := hK.exists_spatialParticleEnergyForm hsoft n
  obtain ⟨C₃, hC₃, L₂, hL₂, h₂⟩ := hK.exists_spatialMixedEnergyForm hsoft n
  obtain ⟨C₂, hC₂, G, hG, hΓ⟩ := hK.exists_spatialEnergyCollisionForm hsoft hγ hn
  obtain ⟨δ, θ, r, c, _, _, hr, hc, hCompare, hEnergy⟩ :=
    hK.exists_integrated_spatialModifiedEnergy hsoft hγ hn L₁ L₂ G h₁ h₂ hΓ hC₂ hG
  let cap := r / (1 + ‖R₀‖)
  refine ⟨cap, c, by dsimp only [cap]; positivity, hc,
    spatialModifiedEnergy (by omega) δ θ, hCompare, ?_⟩
  intro Q T a b hT A B Γ hQ hA hB hΓ' u₀ u hu hF hSol hSmall
  let r₀ := (C₁ + 1 / 60 + frozenTransportBound n 0) * T
  have hPart (v : W K n 0 (fun _ => 0)) : 3 * (1 / 60 : ℝ) * phaseCollisionNorm v ^ 2 -
      C₁ * ‖v.toEnergy‖ ^ 2 ≤ L₁ v v := by
    simpa only [show (3 : ℝ) * (1 / 60) = 1 / 20 by norm_num] using hL₁ v
  have hZero : phaseTimeEnergySize (volume.restrict (Ioo 0 T))
      (0 : ℝ → W K n 0 (fun _ => 0)) ≤ ENNReal.ofReal 0 := by
    apply (phaseTimeEnergySize_eq_le _ _ _).2
    exact ⟨ae_of_all _ fun _ => by
      change ‖(0 : W K n 0 (fun _ => 0)).toEnergy‖ₑ ≤ _
      simp only [map_zero, enorm_zero, zero_le], by simp⟩
  obtain ⟨P, hP⟩ := exists_frozenIterationData hK hsoft (fun _ _ _ => le_rfl)
    isTransportWeight_spatial (fun _ _ => by norm_num) hC₁ hC₂ (by norm_num : 0 < (1 / 60 : ℝ))
    (r := 0) (R := r₀) le_rfl (by positivity) hT
    (by simp [r₀]) L₁ G hPart hG
    (MemLp.zero : MemLp (0 : ℝ → W K n 0 (fun _ => 0)) 2 (volume.restrict (Ioo 0 T))) hZero
  let y := R ∘ u
  have hμ : Q.μ = P.μ := hQ.measure_eq.trans hP.measure_eq.symm
  have hy : MemLp y 2 P.μ := hμ ▸ R.comp_memLp' hu
  have hR (t : ℝ) : (y t).toEnergy = R₀ (u t).toEnergy :=
    spatialDissipationRestriction_toEnergy hK hp (u t)
  have hySmall : ∀ᵐ t ∂P.μ, ‖(y t).toEnergy‖ ≤ r := by
    rw [← hμ]
    filter_upwards [hSmall] with t ht
    rw [hR t]
    refine ((R₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))).trans ?_
    dsimp only [cap]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [hr.le]
  have hf₂ : MemLp (fun t => G (y t) (y t) - L₂ (y t)) 2 P.μ :=
    (memLp_collisionSource_and_eLpNorm_le hy hy hr.le hr.le hC₂ hySmall hySmall G hG).1.sub
      (L₂.comp_memLp' hy)
  have hySol := hK.modifiedSolution_spatialWeakSolution hsoft hγ hn hℓ P Q L₁ L₂ G A B Γ hP hQ
    h₁ h₂ hΓ hA hB hΓ' hu hF hSol hf₂
  have hPrim := spatialNonlinearWeakSolution_momentPrimitives hK hsoft hγ hn P L₁ L₂ G hP
    h₁ h₂ hΓ hy hySmall hf₂ hySol
  have hForward := spatialNonlinearSolution_forwardEnergy hK hsoft hγ (by omega)
    P L₁ L₂ G hP hC₃ hL₂ h₁ h₂ hy hf₂ hySol
  refine ⟨hP.time_eq ▸ hPrim, ?_⟩
  have hE := hEnergy (hP.measure_eq ▸ hy) (hP.measure_eq ▸ hySmall)
    (hP.time_eq ▸ hPrim) (hP.measure_eq ▸ hForward)
  rw [hQ.measure_eq]
  simp_rw [hR] at hE
  exact hE

end KineticTheory.Boltzmann
