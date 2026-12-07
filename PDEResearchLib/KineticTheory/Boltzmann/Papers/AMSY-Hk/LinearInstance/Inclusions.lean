import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedEnergySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.EnergyPivot
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.Spaces
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.RealPhaseCore

/-! # The inclusions of the forward real evolution problem -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal SchwartzMap Topology PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open scoped PhaseReal

/-- The real weighted jet space `WeightedJet.realSubmodule s m k`. -/
local notation "H[" s "," m "," k "]" => WeightedJet.realSubmodule s m k
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Lower velocity order and weight while keeping the underlying phase distribution. -/
def forwardRealInclusion {s t k l : ℝ} {m₀ : ℝ≥0} (hst : s ≤ t) (hkl : k ≤ l) :
    H[t, m₀, l] →L[ℝ] H[s, m₀, k] := by
  let A := WeightedJet.inclusion (m₀ := m₀) hst hkl
  let L : H[t, m₀, l] →L[ℝ] WeightedJet s m₀ k :=
    { toFun := fun f => A f.val
      map_add' := fun f g => A.map_add f.val g.val
      map_smul' := fun r f => A.map_smul (r : ℂ) f.val
      cont := A.continuous.comp continuous_subtype_val }
  refine L.codRestrict _ fun f a => ?_
  have hf : f.val.IsReal := f.property
  filter_upwards [f.val.toDistribution_component_inclusion hst hkl a, hf a] with x hx hx'
  exact hx.symm ▸ hx'

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `s ≤ t` and `k ≤ l`, then `forwardRealInclusion (m₀ := m₀) hst hkl` is injective. -/
theorem forwardRealInclusion_injective {s t k l : ℝ} {m₀ : ℝ≥0} (hst : s ≤ t) (hkl : k ≤ l) :
    Function.Injective (forwardRealInclusion (m₀ := m₀) hst hkl) := by
  intro u v huv
  apply Subtype.ext
  exact WeightedJet.inclusion_injective hst hkl (congrArg Subtype.val huv)

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 650000 in
/-- If `s ≤ t` and `k ≤ l`, then `WeightedJet.inclusion hst hkl (realPhasePart f)` equals
`realPhasePart (WeightedJet.inclusion hst hkl f)`. -/
private theorem inclusion_realPhasePart {s t k l : ℝ} {m₀ : ℝ≥0} (hst : s ≤ t) (hkl : k ≤ l)
    (f : WeightedJet t m₀ l) :
    WeightedJet.inclusion hst hkl (realPhasePart f) =
      realPhasePart (WeightedJet.inclusion hst hkl f) := by
  let A := WeightedJet.inclusion (m₀ := m₀) hst hkl
  have hconj : A (WeightedJet.conjugation t m₀ l f) =
      WeightedJet.conjugation s m₀ k (A f) := by
    apply WeightedJet.component_none_injective s m₀ k
    apply phaseFourierCoeff_injective s (derivativeWeight m₀ k none)
    funext n
    apply WeightedBesselPotentialSpace.toDistribution_injective
    change (phaseFourierCoeff s _ n
      ((A (WeightedJet.conjugation t m₀ l f)).component none)).toDistribution =
      (phaseFourierCoeff s _ n
        ((WeightedJet.conjugation s m₀ k (A f)).component none)).toDistribution
    rw [WeightedJet.toDistribution_coeff_inclusion, WeightedJet.component_conjugation,
      WeightedJet.component_conjugation, phaseFourierCoeff_phaseConjugation,
      phaseFourierCoeff_phaseConjugation, toDistribution_weightedConjugation,
      toDistribution_weightedConjugation, WeightedJet.toDistribution_coeff_inclusion]
  change A (realPhasePart f) = realPhasePart (A f)
  rw [realPhasePart, map_smul, map_add, hconj, realPhasePart]

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `s ≤ t` and `k ≤ l`, then `forwardRealInclusion (m₀ := m₀) hst hkl` has dense range. -/
theorem denseRange_forwardRealInclusion {s t k l : ℝ} {m₀ : ℝ≥0} (hst : s ≤ t) (hkl : k ≤ l) :
    DenseRange (forwardRealInclusion (m₀ := m₀) hst hkl) := by
  let A := WeightedJet.inclusion (m₀ := m₀) hst hkl
  let I := forwardRealInclusion (m₀ := m₀) hst hkl
  let R (y : WeightedJet s m₀ k) : H[s, m₀, k] := ⟨realPhasePart y, realPhasePart_isReal y⟩
  have hR : Continuous R := (continuous_realPhasePart s m₀ k).subtype_mk _
  intro y
  have hy : y.val ∈ closure (Set.range A) := WeightedJet.inclusion_denseRange hst hkl y.val
  have hr : R y.val ∈ closure (R '' Set.range A) := image_closure_subset_closure_image hR
    ⟨y.val, hy, rfl⟩
  have he : R y.val = y := Subtype.ext (realPhasePart_eq_self y.property)
  have hrange : R '' Set.range A ⊆ Set.range I := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨⟨realPhasePart x, realPhasePart_isReal x⟩, Subtype.ext ?_⟩
    exact inclusion_realPhasePart hst hkl x
  exact he ▸ closure_mono hrange hr

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- `forwardTrialToViscous m₀ k` has dense range. -/
theorem denseRange_forwardTrialToViscous (m₀ : ℝ≥0) (k : ℝ) :
    DenseRange (forwardTrialToViscous m₀ k) := by
  apply (dense_realPhaseSchwartzCore 1 m₀ (k + 3 * m₀)).mono
  rintro v ⟨A, ψ, hψ, hA⟩
  apply exists_forwardTrial_of_finite_support v A
  intro n hn
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [hψ n, hA n hn, map_zero, WeightedBesselPotentialSpace.toDistribution_zero]

set_option synthInstance.maxHeartbeats 150000 in
/-- Trial inclusion into the velocity dissipation space of (1.9). -/
def forwardTrialToDissipation {s γ : ℝ} (m₀ : ℝ≥0) (k : ℝ)
    (hs : s ≤ 1) (hγ : γ / 2 ≤ 3 * (m₀ : ℝ)) :
    ForwardTrialSpace m₀ k →L[ℝ] H[s, m₀, k + γ / 2] :=
  (forwardRealInclusion hs (add_le_add (le_refl k) hγ)).comp (forwardTrialToViscous m₀ k)

end KineticTheory.Boltzmann.AMSY
