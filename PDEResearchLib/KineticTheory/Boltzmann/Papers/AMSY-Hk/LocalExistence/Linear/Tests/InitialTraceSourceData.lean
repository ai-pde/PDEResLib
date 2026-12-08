import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.SeparatedTestSpace
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.MaxwellianSourceModes
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkp
import Mathlib.MeasureTheory.Function.Holder

/-! # The initial trace and the Maxwellian source in the data functional -/

open MeasureTheory Set PDEResLib
open scoped NNReal ENNReal SchwartzMap InnerProductSpace Interval PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

local notation "V" => Vel 3
local notation "Λ" => (Fin 3 → ℤ)
local notation "S" => 𝓢(V, ℂ)
local notation "Second" => Subtype (fun ij : Fin 3 × Fin 3 => Prod.fst ij ≤ Prod.snd ij)

/-- Sum linear velocity tests after grouping the adjoint tests by their spatial mode. -/
theorem sum_weightedAdjointMode_linear {ι : Type*} {m₀ : ℝ≥0} {k t : ℝ}
    (L : Λ → S →ₗ[ℝ] ℂ) (D : Finset ι) (n : ι → Λ) (η : ι → ℝ → ℝ) (φ : ι → S) :
    (∑ j ∈ D.image n, L j (weightedAdjointModeTest m₀ k j (adjointTimeCoeffs D n η φ t j))) =
      ∑ i ∈ D, (η i t : ℂ) * L (n i) (weightedAdjointModeTest m₀ k (n i) (φ i)) := by
  calc
    _ = ∑ j ∈ D.image n, ∑ i ∈ D with n i = j,
        (η i t : ℂ) * L j (weightedAdjointModeTest m₀ k j (φ i)) := by
      apply Finset.sum_congr rfl
      intro j _
      change L j (weightedAdjointModeTestₗ m₀ k j (∑ i ∈ D with n i = j, η i t • φ i)) = _
      simp only [map_sum, map_smul, weightedAdjointModeTestₗ_apply, Complex.real_smul]
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem n hi)]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]




end KineticTheory.Boltzmann.AMSY
