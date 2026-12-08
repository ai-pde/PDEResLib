import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.CollisionEnergyLowerBound
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.CollisionEnergyBound
import PDEResearchLib.Toolkit.ODE.AbsolutelyContinuous
import PDEResearchLib.Toolkit.FunctionalAnalysis.Duality.DualityExistence
import PDEResearchLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence

/-! # The differential energy bound on the smooth time test space -/

section

/-! ## Finite separated smooth tests for the time-dependent adjoint -/

open MeasureTheory PDEResLib
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

local notation "Λ" => (Fin 3 → ℤ)
local notation "S" => 𝓢(Vel 3, ℂ)
local notation "H" => WeightedBesselPotentialSpace (Vel 3) ℂ

/-- A finite sum of separated time tests and Schwartz velocity modes,
realized in the phase Sobolev field at the requested velocity order. -/
def adjointTimeTest {ι : Type*} (s : ℝ) (m₀ : ℝ≥0) (k : ℝ)
    (A : Finset ι) (n : ι → Λ) (η : ι → ℝ → ℝ) (φ : ι → S) (t : ℝ) :
    PhaseSobolev s m₀ k :=
  ∑ i ∈ A, (η i t : ℂ) • PhaseSobolev.singleSpatialMode (s := s) (m₀ := m₀) (k := k) (n i)
    (WeightedBesselPotentialSpace.ofSchwartz (φ i))

private theorem ofSchwartz_sum_smul {s w : ℝ} {ι : Type*} (A : Finset ι)
    (c : ι → ℂ) (φ : ι → S) :
    (WeightedBesselPotentialSpace.ofSchwartz (∑ i ∈ A, c i • φ i) : H s w 2) =
      ∑ i ∈ A, c i • WeightedBesselPotentialSpace.ofSchwartz (φ i) := by
  apply WeightedBesselPotentialSpace.toDistribution_injective
  let L := SchwartzMap.toTemperedDistributionCLM (Vel 3) ℂ volume
  let G : H s w 2 →ₗ[ℂ] 𝓢'(Vel 3, ℂ) :=
    { toFun := WeightedBesselPotentialSpace.toDistribution
      map_add' := WeightedBesselPotentialSpace.toDistribution_add
      map_smul' := WeightedBesselPotentialSpace.toDistribution_smul }
  change L _ = G _
  simp only [map_sum, map_smul]
  rfl

/-- The finite separated test has the same Schwartz velocity coefficients
in every weighted realization. -/
theorem phaseFourierCoeff_adjointTimeTest {ι : Type*} (s : ℝ) (m₀ : ℝ≥0) (k : ℝ)
    (A : Finset ι) (n : ι → Λ) (η : ι → ℝ → ℝ) (φ : ι → S) (t : ℝ) (j : Λ) :
    phaseFourierCoeff s (derivativeWeight m₀ k none) j
      ((adjointTimeTest s m₀ k A n η φ t).derivative none) =
      WeightedBesselPotentialSpace.ofSchwartz (∑ i ∈ A with n i = j, (η i t : ℂ) • φ i) := by
  rw [ofSchwartz_sum_smul, Finset.sum_filter]
  simp only [adjointTimeTest, map_sum, map_smul, PhaseSobolev.phaseFourierCoeff_singleSpatialMode]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

end KineticTheory.Boltzmann.AMSY
end

end

open MeasureTheory Set PDEResLib
open scoped NNReal ENNReal Interval SchwartzMap InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

local notation "Λ" => (Fin 3 → ℤ)
local notation "S" => 𝓢(Vel 3, ℂ)

/-- The velocity coefficient at mode `j` of a finite sum of separated tests, at time `t`. -/
def adjointTimeCoeffs {ι : Type*} (A : Finset ι) (n : ι → Λ)
    (η : ι → ℝ → ℝ) (φ : ι → S) (t : ℝ) (j : Λ) : S :=
  ∑ i ∈ A with n i = j, (η i t : ℂ) • φ i

theorem adjointTimeCoeffs_eq_zero {ι : Type*} (A : Finset ι) (n : ι → Λ)
    (η : ι → ℝ → ℝ) (φ : ι → S) (t : ℝ) (j : Λ) (hj : j ∉ A.image n) :
    adjointTimeCoeffs A n η φ t j = 0 := by
  have hfilter : A.filter (fun i => n i = j) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hj (Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩)
  rw [adjointTimeCoeffs, hfilter, Finset.sum_empty]

theorem hasSchwartzTopCoeffs_adjointTimeTest {ι : Type*}
    (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) (A : Finset ι) (n : ι → Λ)
    (η : ι → ℝ → ℝ) (φ : ι → S) (t : ℝ) :
    HasSchwartzTopCoeffs (adjointTimeTest s m₀ k A n η φ t) (adjointTimeCoeffs A n η φ t) := by
  intro j
  rw [phaseFourierCoeff_adjointTimeTest, WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
  rfl

theorem adjoint_energy_nonneg {s k : ℝ} {m₀ : ℝ≥0} (u : PhaseSobolev s m₀ k) :
    0 ≤ u.energy :=
  add_nonneg (sq_nonneg ‖u.derivative none‖)
    (Finset.sum_nonneg fun ij _ => sq_nonneg ‖u.derivative (some (.inr ij))‖)

end KineticTheory.Boltzmann.AMSY
