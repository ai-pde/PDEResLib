import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.RealStructure
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.RealAdjointModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.RealPhaseSobolev
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.SeparatedTestResiduals

/-! # Real finite Fourier ranges for the spatially projected equation -/

open MeasureTheory PDEResLib Filter
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

local notation "Λ" => (Fin 3 → ℤ)
local notation "H" => WeightedBesselPotentialSpace (Vel 3) ℂ

/-- Top Fourier coefficient on the real phase space. -/
def realPhaseFourierCoeff (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) (n : Λ) :
    PhaseSobolev.realSubmodule s m₀ k →L[ℝ] H s (derivativeWeight m₀ k none) 2 :=
  let J := (phaseFourierCoeff s (derivativeWeight m₀ k none) n).comp
    (PhaseSobolev.derivative none)
  { toFun := fun u => J u.val
    map_add' := fun u v => J.map_add u.val v.val
    map_smul' := fun r u => by
      change J ((r : ℂ) • u.val) = r • J u.val
      rw [J.map_smul]
      rfl
    cont := J.continuous.comp continuous_subtype_val }

/-- Closed real subspace where Fourier coefficients outside the
prescribed spatial frequencies vanish. -/
def realFiniteFourierSpace (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) (A : Finset Λ) :
    Submodule ℝ (PhaseSobolev.realSubmodule s m₀ k) :=
  ⨅ (n : Λ) (_ : n ∉ A), (realPhaseFourierCoeff s m₀ k n).ker

theorem mem_realFiniteFourierSpace_iff {s k : ℝ} {m₀ : ℝ≥0}
    {A : Finset Λ} (u : PhaseSobolev.realSubmodule s m₀ k) :
    u ∈ realFiniteFourierSpace s m₀ k A ↔
      ∀ n ∉ A, phaseFourierCoeff s (derivativeWeight m₀ k none) n (u.val.derivative none) = 0 := by
  unfold realFiniteFourierSpace
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  rfl

theorem isClosed_realFiniteFourierSpace (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) (A : Finset Λ) :
    IsClosed (realFiniteFourierSpace s m₀ k A : Set (PhaseSobolev.realSubmodule s m₀ k)) := by
  unfold realFiniteFourierSpace
  simp only [Submodule.coe_iInf]
  exact isClosed_iInter fun n => isClosed_iInter fun _ =>
    (realPhaseFourierCoeff s m₀ k n).isClosed_ker

instance realFiniteFourierSpace_complete (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) (A : Finset Λ) :
    CompleteSpace (realFiniteFourierSpace s m₀ k A) :=
  (isClosed_realFiniteFourierSpace s m₀ k A).isComplete.completeSpace_coe

/-- The spatial Fourier projection is the identity on its prescribed finite range. -/
theorem sum_spatialMode_of_mem_realFiniteFourierSpace {s k : ℝ} {m₀ : ℝ≥0}
    {A : Finset Λ} (u : PhaseSobolev.realSubmodule s m₀ k)
    (hu : u ∈ realFiniteFourierSpace s m₀ k A) :
    (∑ n ∈ A, u.val.spatialMode n) = u.val := by
  apply PhaseSobolev.derivative_none_injective s m₀ k
  apply phaseFourierCoeff_injective s (derivativeWeight m₀ k none)
  funext j
  change phaseFourierCoeff s (derivativeWeight m₀ k none) j
    ((∑ n ∈ A, u.val.spatialMode n).derivative none) =
      phaseFourierCoeff s (derivativeWeight m₀ k none) j (u.val.derivative none)
  rw [PhaseSobolev.phaseFourierCoeff_sum_spatialMode]
  by_cases hj : j ∈ A
  · rw [if_pos hj]
  · rw [if_neg hj, (mem_realFiniteFourierSpace_iff u).1 hu j hj]

end KineticTheory.Boltzmann.AMSY
