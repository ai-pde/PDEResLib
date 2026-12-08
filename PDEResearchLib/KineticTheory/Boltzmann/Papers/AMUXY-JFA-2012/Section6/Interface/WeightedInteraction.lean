import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Interface.WeightedMacroMicro
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Interaction.MacroscopicEstimate

/-!
# The spatial moment and interaction estimates on weighted energy spaces

The macroscopic estimate (6.8) depends only on spatial derivatives, and is reused in Section 6.2 for
the weighted energy `E_{N,ℓ}`. This file restates it on the weighted mixed-derivative graphs by
restricting to the spatial graph.

## Main results

* `WeightedMomentPrimitives`: the moment primitive equations on the weighted graph.
* `exists_integrated_weightedMacroscopicEstimate`: (6.8) on the weighted graph.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N M p => PhaseSobolevSpace (derivativeOrders N M) (w ∘ p)
local notation "W" => fun K N M p => PhaseDissipationSpace K (derivativeOrders N M) (w ∘ p)

/-- The primitive equations of the weighted moments use the same spatial
collision and flux sources after restriction to unweighted derivatives. -/
abbrev WeightedMomentPrimitives {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hsoft : SoftPotential s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {N M : ℕ} (hN : 3 ≤ N) {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a)
    (T : ℝ) (u₀ : H N M p) (u : ℝ → W K N M p) : Prop :=
  SpatialMomentPrimitives hK hsoft hγ hN T (spatialEnergyRestriction hp u₀)
    (spatialDissipationRestriction hK hp ∘ u)

/-- The integrated macroscopic estimate (6.8) for weighted mixed-derivative solutions, obtained from
the spatial version through `spatialDissipationRestriction`. -/
theorem exists_integrated_weightedMacroscopicEstimate
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hsoft : SoftPotential s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {N M : ℕ} (hN : 3 ≤ N) {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a) :
    let hN' : 0 < N := by omega
    let R := spatialDissipationRestriction hK hp (N := N) (M := M)
    ∃ δ η C : ℝ, 0 < δ ∧ 0 < η ∧ 0 ≤ C ∧
      ∀ {T B : ℝ} (u₀ : H N M p) (u : ℝ → W K N M p),
      MemLp u 2 (volume.restrict (Ioo 0 T)) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(u t).toEnergy‖ ≤ B) →
      WeightedMomentPrimitives hK hsoft hγ hN hp T u₀ u →
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        weightedMacroInteractionBilin hp hN' δ (u t).toEnergy (u t).toEnergy -
          weightedMacroInteractionBilin hp hN' δ u₀ u₀ +
          η * (∫ τ in 0..t, (spatialMacroCoefficientGradient (R (u τ))).toReal ^ 2) ≤
        C * ((∫ τ in 0..t, spatialMicroscopicDissipation (R (u τ))) +
          (‖spatialEnergyRestriction hp (M := M)‖ * B) ^ 2 *
            (∫ τ in 0..t, spatialMacroMicroDissipation (R (u τ)))) := by
  intro hN' R
  obtain ⟨δ, η, C, hδ, hη, hC, h⟩ := hK.exists_integrated_spatialMacroscopicEstimate hsoft hγ hN
  refine ⟨δ, η, C, hδ, hη, hC, fun {T B} u₀ u hu hB hPrim => ?_⟩
  have hB' : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ‖(R (u t)).toEnergy‖ ≤ ‖spatialEnergyRestriction hp (M := M)‖ * B := by
    filter_upwards [hB] with t ht
    change ‖(spatialDissipationRestriction hK hp (u t)).toEnergy‖ ≤ _
    rw [spatialDissipationRestriction_toEnergy]
    exact ((spatialEnergyRestriction hp).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  simpa only [Function.comp_apply, R, spatialDissipationRestriction_toEnergy,
    spatialMacroInteraction, weightedMacroInteractionBilin, momentInteractionPullback_apply] using
    h (spatialEnergyRestriction hp u₀) (R ∘ u) (R.comp_memLp' hu) hB' hPrim

end KineticTheory.Boltzmann.AMUXY.JFA
