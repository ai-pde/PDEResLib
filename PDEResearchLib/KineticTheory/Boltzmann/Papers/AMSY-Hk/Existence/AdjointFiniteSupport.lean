import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.RealStructure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.RealAdjointModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointRiesz

/-! # Real finite Fourier ranges for the spatially projected equation -/

open MeasureTheory PDEResLib Filter
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace (Vel 3) ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace (Vel 3) ℂ

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1700000 in
/-- Top Fourier coefficient on the real phase space. -/
def realPhaseFourierCoeff (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) (n : Λ) :
    WeightedJet.realSubmodule s m₀ k →L[ℝ] H s (derivativeWeight m₀ k none) 2 :=
  let J := (phaseFourierCoeff s (derivativeWeight m₀ k none) n).comp
    (WeightedJet.component none)
  { toFun := fun u => J u.val
    map_add' := fun u v => J.map_add u.val v.val
    map_smul' := fun r u => by
      change J ((r : ℂ) • u.val) = r • J u.val
      rw [J.map_smul]
      rfl
    cont := J.continuous.comp continuous_subtype_val }

set_option synthInstance.maxHeartbeats 150000 in
/-- Closed real subspace where Fourier coefficients outside the
prescribed spatial frequencies vanish. -/
def realFiniteFourierSpace (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) (A : Finset Λ) :
    Submodule ℝ (WeightedJet.realSubmodule s m₀ k) :=
  ⨅ (n : Λ) (_ : n ∉ A), (realPhaseFourierCoeff s m₀ k n).ker

set_option synthInstance.maxHeartbeats 150000 in
/-- `u` belongs to `realFiniteFourierSpace s m₀ k A` if and only if for every `n ∉ A`,
`phaseFourierCoeff s (derivativeWeight m₀ k none) n (u.val.component none)` vanishes. -/
theorem mem_realFiniteFourierSpace_iff {s k : ℝ} {m₀ : ℝ≥0}
    {A : Finset Λ} (u : WeightedJet.realSubmodule s m₀ k) :
    u ∈ realFiniteFourierSpace s m₀ k A ↔
      ∀ n ∉ A, phaseFourierCoeff s (derivativeWeight m₀ k none) n (u.val.component none) = 0 := by
  unfold realFiniteFourierSpace
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  rfl

set_option synthInstance.maxHeartbeats 150000 in
/-- `(realFiniteFourierSpace s m₀ k A : Set (WeightedJet.realSubmodule s m₀ k))` is closed. -/
theorem isClosed_realFiniteFourierSpace (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) (A : Finset Λ) :
    IsClosed (realFiniteFourierSpace s m₀ k A : Set (WeightedJet.realSubmodule s m₀ k)) := by
  unfold realFiniteFourierSpace
  simp only [Submodule.coe_iInf]
  exact isClosed_iInter fun n => isClosed_iInter fun _ =>
    (realPhaseFourierCoeff s m₀ k n).isClosed_ker

set_option synthInstance.maxHeartbeats 150000 in
/-- `realFiniteFourierSpace s m₀ k A` is complete. -/
instance realFiniteFourierSpace_complete (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) (A : Finset Λ) :
    CompleteSpace (realFiniteFourierSpace s m₀ k A) :=
  (isClosed_realFiniteFourierSpace s m₀ k A).isComplete.completeSpace_coe

set_option synthInstance.maxHeartbeats 150000 in
/-- The spatial Fourier projection is the identity on its prescribed finite range. -/
theorem sum_spatialMode_of_mem_realFiniteFourierSpace {s k : ℝ} {m₀ : ℝ≥0}
    {A : Finset Λ} (u : WeightedJet.realSubmodule s m₀ k)
    (hu : u ∈ realFiniteFourierSpace s m₀ k A) :
    (∑ n ∈ A, u.val.spatialMode n) = u.val := by
  apply WeightedJet.component_none_injective s m₀ k
  apply phaseFourierCoeff_injective s (derivativeWeight m₀ k none)
  funext j
  change phaseFourierCoeff s (derivativeWeight m₀ k none) j
    ((∑ n ∈ A, u.val.spatialMode n).component none) =
      phaseFourierCoeff s (derivativeWeight m₀ k none) j (u.val.component none)
  rw [WeightedJet.phaseFourierCoeff_sum_spatialMode]
  by_cases hj : j ∈ A
  · rw [if_pos hj]
  · rw [if_neg hj, (mem_realFiniteFourierSpace_iff u).1 hu j hj]

set_option synthInstance.maxHeartbeats 150000 in
/-- Project a real field onto a finite symmetric set of frequencies. -/
def realSpatialProjection {s k : ℝ} {m₀ : ℝ≥0} (A : Finset Λ)
    (hA : ∀ n ∈ A, -n ∈ A) (u : WeightedJet.realSubmodule s m₀ k) :
    realFiniteFourierSpace s m₀ k A := by
  let v : WeightedJet.realSubmodule s m₀ k :=
    ⟨∑ n ∈ A, u.val.spatialMode n, WeightedJet.IsReal.sum_spatialMode hA u.property⟩
  refine ⟨v, (mem_realFiniteFourierSpace_iff v).2 fun n hn => ?_⟩
  change phaseFourierCoeff s (derivativeWeight m₀ k none) n
    ((∑ j ∈ A, u.val.spatialMode j).component none) = 0
  rw [WeightedJet.phaseFourierCoeff_sum_spatialMode, if_neg hn]

set_option synthInstance.maxHeartbeats 150000 in
/-- If `∀ n ∈ A, -n ∈ A`, then the norm of `realSpatialProjection A hA u` is bounded above by the
norm of `u`. -/
theorem realSpatialProjection_norm_le {s k : ℝ} {m₀ : ℝ≥0} (A : Finset Λ)
    (hA : ∀ n ∈ A, -n ∈ A) (u : WeightedJet.realSubmodule s m₀ k) :
    ‖realSpatialProjection A hA u‖ ≤ ‖u‖ :=
  u.val.norm_sum_spatialMode_le A

set_option synthInstance.maxHeartbeats 150000 in
/-- Initial moments in the retained modes agree with the original datum. -/
theorem realSpatialProjection_moment {k : ℝ} {m₀ : ℝ≥0} (A : Finset Λ)
    (hA : ∀ n ∈ A, -n ∈ A) (u : WeightedJet.realSubmodule 0 m₀ k)
    {n : Λ} (hn : n ∈ A) (φ : 𝓢(Vel 3, ℂ)) :
    (realSpatialProjection A hA u).val.val.moment n φ = u.val.moment n φ := by
  unfold WeightedJet.moment
  change (phaseFourierCoeff 0 (derivativeWeight m₀ k none) n
    ((∑ j ∈ A, u.val.spatialMode j).component none)).toDistribution φ = _
  rw [WeightedJet.phaseFourierCoeff_sum_spatialMode, if_pos hn]

end KineticTheory.Boltzmann.AMSY
