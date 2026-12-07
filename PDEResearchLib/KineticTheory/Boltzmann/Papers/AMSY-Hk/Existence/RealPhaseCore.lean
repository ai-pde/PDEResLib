import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedDensity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GalerkinModes

/-! # A finite Fourier–Schwartz core for the real solution fields -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal SchwartzMap Topology PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The real solution fields with finite spatial Fourier support and
Schwartz velocity coefficients are dense in the solution norm. -/
theorem dense_realPhaseSchwartzCore (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    Dense {f : WeightedJet.realSubmodule s m₀ k | ∃ (A : Finset Λ) (φ : Λ → S),
      HasSchwartzTopCoeffs f.val φ ∧ ∀ n ∉ A, φ n = 0} := by
  let R := WeightedJet.realSubmodule s m₀ k
  let C : Set R := {f | ∃ (A : Finset Λ) (φ : Λ → S),
    HasSchwartzTopCoeffs f.val φ ∧ ∀ n ∉ A, φ n = 0}
  let S₀ : Set (WeightedJet s m₀ k) := {f | f.IsReal ∧ ∃ (A : Finset Λ) (φ : Λ → S),
    HasSchwartzTopCoeffs f φ ∧ ∀ n ∉ A, φ n = 0}
  have him : Subtype.val '' C = S₀ := by
    ext f
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f.property, hf⟩
    · rintro ⟨hf, hc⟩
      exact ⟨⟨f, hf⟩, hc, rfl⟩
  intro f
  change f ∈ closure C
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, him]
  let u (j : ℕ) := ∑ n ∈ galerkinModes j, f.val.spatialMode n
  have hu (j : ℕ) : (u j).IsReal :=
    WeightedJet.IsReal.sum_spatialMode (fun _ hn => neg_mem_galerkinModes hn) f.property
  have hmem (j : ℕ) : (⟨u j, hu j⟩ : R) ∈ realFiniteFourierSpace s m₀ k (galerkinModes j) := by
    apply (mem_realFiniteFourierSpace_iff _).mpr
    intro n hn
    rw [show (⟨u j, hu j⟩ : R).val = _ from rfl]
    unfold u
    rw [WeightedJet.phaseFourierCoeff_sum_spatialMode, if_neg hn]
  have hC (j : ℕ) : u j ∈ closure S₀ := by
    refine closure_mono ?_ (mem_closure_real_finiteSchwartz_fields (galerkinModes j)
      (fun _ hn => neg_mem_galerkinModes hn) ⟨u j, hu j⟩ (hmem j))
    rintro F ⟨hF, φ, hφ, hz⟩
    exact ⟨hF, galerkinModes j, φ, hφ, hz⟩
  have hcofinal : Tendsto galerkinModes atTop atTop := by
    refine tendsto_atTop.2 fun A => ?_
    exact (eventually_all_finset A).2 fun n _ => eventually_mem_galerkinModes n
  have ht : Tendsto u atTop (𝓝 f.val) := f.val.hasSum_spatialMode.comp hcofinal
  exact isClosed_closure.mem_of_tendsto ht (Eventually.of_forall hC)

end KineticTheory.Boltzmann.AMSY
