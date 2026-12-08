import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Spaces.FixedSpaces
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Interface.WeightedMacroMicro
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.GlobalRepresentative
/-! # Common physical representatives of the fixed-weight graph curves -/
open Filter MeasureTheory PDEResLib Set
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
/-- Restrict a fixed-weight graph curve to the spatial graph to obtain a
joint representative on one time interval. -/
theorem exists_fixedJointRepresentative {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {μ : Measure ℝ} {u : ℝ → FixedDissipation K n ℓ} (hu : MemLp u 2 μ) :
    ∃ g : ℝ × Phase → ℝ, Measurable g ∧ ∀ᵐ t ∂μ,
      (u t).toEnergy.representative =ᵐ[volume] fun z => g (t, z) := by
  let R := spatialDissipationRestriction hK (p := fun _ => ℓ) (N := n) (M := n) (fun _ _ => hℓ)
  obtain ⟨g, hg, hRep⟩ := exists_spatialJointRepresentative (R.comp_memLp' hu)
  refine ⟨g, hg, hRep.mono fun t ht => ?_⟩
  exact (dissipationRestriction_representative hK _ (fun _ _ => hℓ) (u t)).symm.trans ht
/-- A single joint representative works on all finite horizons. -/
theorem exists_globalFixedJointRepresentative {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {u : ℝ → FixedDissipation K n ℓ}
    (hu : ∀ T > 0, MemLp u 2 (volume.restrict (Ioo 0 T))) :
    ∃ g : ℝ × Phase → ℝ, Measurable g ∧ ∀ T > 0, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (u t).toEnergy.representative =ᵐ[volume] fun z => g (t, z) := by
  let R := spatialDissipationRestriction hK (p := fun _ => ℓ) (N := n) (M := n) (fun _ _ => hℓ)
  obtain ⟨g, hg, hRep⟩ := exists_globalSpatialJointRepresentative
    (fun T hT => R.comp_memLp' (hu T hT))
  refine ⟨g, hg, fun T hT => (hRep T hT).mono fun t ht => ?_⟩
  exact (dissipationRestriction_representative hK _ (fun _ _ => hℓ) (u t)).symm.trans ht
end KineticTheory.Boltzmann.AMUXY.AA
