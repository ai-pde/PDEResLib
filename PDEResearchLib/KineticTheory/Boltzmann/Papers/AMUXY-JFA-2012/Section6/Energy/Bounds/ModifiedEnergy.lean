import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Interaction.MacroscopicEstimate
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Bounds.Combination

/-!
# The nonincreasing spatial energy and the integrated dissipation

Proposition 6.5 (p. 1000): for `N ≥ 4`, if `E_N ≤ 1` then `d/dt ℰ_N + D_N ≤ C E_N^{1/2} D_N` as long
as the solution exists. Here `ℰ_N` is the squared spatial Sobolev norm plus a small multiple `θ` of
the macroscopic interaction functional of Lemma 6.3. This file proves the integrated form for local
solutions in a small energy ball: `ℰ(u(t)) + c ∫₀ᵗ D(u) ≤ ℰ(u₀)`, together with the comparison
`‖v‖²/2 ≤ ℰ(v) ≤ 3‖v‖²/2`.

## Main results

* `spatialModifiedEnergy`: the modified energy `‖u‖² + θ I_δ(u)`.
* `IsPowerLawNonCutoff.exists_integrated_spatialModifiedEnergy`: the combined inequality.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "X" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))

/-- The spatial Sobolev energy plus a small macroscopic interaction. -/
def AMUXY.JFA.spatialModifiedEnergy {N : ℕ} (hN : 0 < N) (δ θ : ℝ) (u : H N) : ℝ :=
  ‖u‖ ^ 2 + θ * spatialMacroInteraction hN δ u

/-- Proposition 6.5 (p. 1000) in integrated form, from (6.8) and (6.9): there are `δ, θ, r, c > 0`
such that the modified energy `ℰ = ‖·‖² + θ I_δ` satisfies `‖v‖²/2 ≤ ℰ(v) ≤ 3‖v‖²/2`, and every
local solution with moment primitives, the forward energy inequality and `‖u(t)‖ ≤ r` satisfies
`ℰ(u(t)) + c ∫₀ᵗ D_N(u) ≤ ℰ(u₀)` for almost every `t`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_integrated_spatialModifiedEnergy
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (L₁ L₂ : W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (Γ : W K N →L[ℝ] W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (h₁ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₁ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.first.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (h₂ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₂ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.second.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (hΓ : ∀ f g h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      Γ (L f) (L g) (L h) = ∑ a : Ix (derivativeOrders N 0), spatialEnergyCoreTerm hK a f g h)
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ u v z, ‖Γ u v z‖ ≤
      C * (‖u.toEnergy‖ * phaseCollisionNorm v + phaseCollisionNorm u * ‖v.toEnergy‖) *
        phaseCollisionNorm z) :
    let hN' : 0 < N := by omega
    ∃ δ θ r c : ℝ, 0 < δ ∧ 0 < θ ∧ 0 < r ∧ 0 < c ∧
      (∀ v : H N, ‖v‖ ^ 2 / 2 ≤ spatialModifiedEnergy hN' δ θ v ∧
        spatialModifiedEnergy hN' δ θ v ≤ 3 * ‖v‖ ^ 2 / 2) ∧
      ∀ {T : ℝ} {u₀ : H N} {u : ℝ → W K N}, MemLp u 2 (volume.restrict (Ioo 0 T)) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(u t).toEnergy‖ ≤ r) →
      SpatialMomentPrimitives hK hsoft hγ hN T u₀ u →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ‖(u t).toEnergy‖ ^ 2 + 2 * (∫ τ in 0..t, ‖spatialLinearizedEnergyMap hK N (u τ)‖ ^ 2) ≤
          ‖u₀‖ ^ 2 + 2 * (∫ τ in 0..t, Γ (u τ) (u τ) (u τ))) →
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), spatialModifiedEnergy hN' δ θ (u t).toEnergy +
        c * (∫ τ in 0..t, spatialMacroMicroDissipation (u τ)) ≤ spatialModifiedEnergy hN' δ θ u₀
          := by
  intro hN'
  obtain ⟨κ, A, hκ, hA, hMicro⟩ :=
    exists_integrated_spatialMicroscopicEstimate hK hsoft hγ hN L₁ L₂ Γ h₁ h₂ hΓ hC hBound
  obtain ⟨δ, η, B, hδ, hη, hB, hMacro⟩ := hK.exists_integrated_spatialMacroscopicEstimate hsoft
    hγ hN
  let bil := spatialMacroInteractionBilin hN' δ
  obtain ⟨θ, r, c, hθ, hr, hc, hCompare, hCombine⟩ :=
    exists_macroMicro_energy_combination hκ hη hA hB (norm_nonneg bil)
  refine ⟨δ, θ, r, c, hδ, hθ, hr, hc, fun v =>
    hCompare _ _ (sq_nonneg _) (abs_spatialMacroInteraction_le hN' δ v),
    fun {T u₀ u} hu hSmall hPrim hForward => ?_⟩
  filter_upwards [hMicro hu hForward hSmall, hMacro u₀ u hu hSmall hPrim,
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t hMic hMac ht
  let D := ∫ τ in 0..t, spatialMicroscopicDissipation (u τ)
  let G := ∫ τ in 0..t, (spatialMacroCoefficientGradient (u τ)).toReal ^ 2
  have hD : 0 ≤ D := intervalIntegral.integral_nonneg ht.1.le fun _ _ => by
    unfold spatialMicroscopicDissipation
    positivity
  have hG : 0 ≤ G := intervalIntegral.integral_nonneg ht.1.le fun _ _ => sq_nonneg _
  have hI : (∫ τ in 0..t, spatialMacroMicroDissipation (u τ)) = D + G := by
    unfold spatialMacroMicroDissipation
    rw [intervalIntegral.integral_add
      (intervalIntegrable_of_integrableOn_prefix ht (memLp_spatialMacroCoefficientGradient_toReal
        hu).integrable_sq)
      (intervalIntegrable_of_integrableOn_prefix ht (integrable_spatialMicroscopicDissipation hK
        hu))]
    exact add_comm _ _
  rw [hI] at hMic hMac ⊢
  have hs : Real.sqrt (r ^ 2) = r := Real.sqrt_sq hr.le
  have h := hCombine (r ^ 2) (‖(u t).toEnergy‖ ^ 2 - ‖u₀‖ ^ 2)
    (spatialMacroInteraction hN' δ (u t).toEnergy - spatialMacroInteraction hN' δ u₀)
    D G (sq_nonneg _) hs.le hD hG (by rw [hs]; linarith only [hMic])
    (by linarith only [hMac])
  unfold spatialModifiedEnergy
  linarith only [h]

end KineticTheory.Boltzmann
