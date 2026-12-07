import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointLowerBound

/-! # Finite separated smooth tests for the time-dependent adjoint -/

open MeasureTheory PDEResLib
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace (Vel 3) ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace (Vel 3) ℂ

set_option synthInstance.maxHeartbeats 150000 in
/-- A finite sum of separated time tests and Schwartz velocity modes,
realized in the weighted jet at the requested velocity order. -/
def adjointTimeTestJet {ι : Type*} (s : ℝ) (m₀ : ℝ≥0) (k : ℝ)
    (A : Finset ι) (n : ι → Λ) (η : ι → ℝ → ℝ) (φ : ι → S) (t : ℝ) :
    WeightedJet s m₀ k :=
  ∑ i ∈ A, (η i t : ℂ) • WeightedJet.singleSpatialMode (s := s) (m₀ := m₀) (k := k) (n i)
    (WeightedBesselPotentialSpace.ofSchwartz (φ i))

/-- `(WeightedBesselPotentialSpace.ofSchwartz (∑ i ∈ A, c i • φ i) : H s w 2)` expands as the sum
`∑ i ∈ A, c i • WeightedBesselPotentialSpace.ofSchwartz (φ i)`. -/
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

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1100000 in
/-- The finite separated test has the same Schwartz velocity coefficients
in every weighted realization. -/
theorem phaseFourierCoeff_adjointTimeTestJet {ι : Type*} (s : ℝ) (m₀ : ℝ≥0) (k : ℝ)
    (A : Finset ι) (n : ι → Λ) (η : ι → ℝ → ℝ) (φ : ι → S) (t : ℝ) (j : Λ) :
    phaseFourierCoeff s (derivativeWeight m₀ k none) j
      ((adjointTimeTestJet s m₀ k A n η φ t).component none) =
      WeightedBesselPotentialSpace.ofSchwartz (∑ i ∈ A with n i = j, (η i t : ℂ) • φ i) := by
  rw [ofSchwartz_sum_smul, Finset.sum_filter]
  set_option synthInstance.maxHeartbeats 650000 in
  simp only [adjointTimeTestJet, map_sum, map_smul, WeightedJet.phaseFourierCoeff_singleSpatialMode]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

/-- If `∀ i ∈ A, HasDerivAt (η i) (η' i) t`, then the derivative of `(fun τ => ∑ i ∈ A, η i τ • u
i)` at `t` is `(∑ i ∈ A, η' i • u i)`. -/
private theorem hasDerivAt_finset_real_smul {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t : ℝ} (A : Finset ι) (η : ι → ℝ → ℝ) (η' : ι → ℝ) (u : ι → E)
    (hη : ∀ i ∈ A, HasDerivAt (η i) (η' i) t) :
    HasDerivAt (fun τ => ∑ i ∈ A, η i τ • u i) (∑ i ∈ A, η' i • u i) t := by
  have h (i : ι) (hi : i ∈ A) : HasDerivAt (fun τ => η i τ • u i) (η' i • u i) t :=
    (hη i hi).smul_const _
  have ht := HasDerivAt.sum h
  have he : (∑ i ∈ A, fun τ => η i τ • u i) = fun τ => ∑ i ∈ A, η i τ • u i := by
    funext τ
    rw [Finset.sum_apply]
  rwa [he] at ht

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1100000 in
/-- Time differentiation of the smooth core acts on the scalar time
coefficients, including after extraction of a jet component. -/
theorem hasDerivAt_component_adjointTimeTestJet {ι : Type*} {s k t : ℝ} {m₀ : ℝ≥0}
    (A : Finset ι) (n : ι → Λ) (η : ι → ℝ → ℝ) (η' : ι → ℝ)
    (φ : ι → S) (hη : ∀ i ∈ A, HasDerivAt (η i) (η' i) t) (a : SpatialDerivative) :
    HasDerivAt (fun τ => (adjointTimeTestJet s m₀ k A n η φ τ).component a)
      ((adjointTimeTestJet s m₀ k A n (fun i _ => η' i) φ t).component a) t := by
  let u (i : ι) : WeightedJet s m₀ k :=
    WeightedJet.singleSpatialMode (n i) (WeightedBesselPotentialSpace.ofSchwartz (φ i))
  set_option synthInstance.maxHeartbeats 650000 in
  simp only [adjointTimeTestJet, map_sum, map_smul]
  change HasDerivAt (fun τ => ∑ i ∈ A, η i τ • (u i).component a)
    (∑ i ∈ A, η' i • (u i).component a) t
  exact hasDerivAt_finset_real_smul A η η' (fun i => (u i).component a) hη

end KineticTheory.Boltzmann.AMSY
