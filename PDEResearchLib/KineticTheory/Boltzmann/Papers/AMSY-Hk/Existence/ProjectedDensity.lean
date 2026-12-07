import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointFiniteSupport
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointTimeEnergy

/-! # Schwartz approximation in the finite spatial Galerkin range -/

open MeasureTheory Set PDEResLib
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
/-- The real part of a phase-space field, realized in the weighted space. -/
def realPhasePart {s k : ℝ} {m₀ : ℝ≥0} (u : WeightedJet s m₀ k) : WeightedJet s m₀ k :=
  (1 / 2 : ℂ) • (u + WeightedJet.conjugation s m₀ k u)

set_option synthInstance.maxHeartbeats 150000 in
/-- The real part of a phase jet is a real jet. -/
theorem realPhasePart_isReal {s k : ℝ} {m₀ : ℝ≥0} (u : WeightedJet s m₀ k) :
    (realPhasePart u).IsReal := by
  have h := (u.isReal_add_conjugation).real_smul (1 / 2)
  simpa only [realPhasePart, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using h

set_option synthInstance.maxHeartbeats 150000 in
/-- If `u.IsReal`, then `realPhasePart u` equals `u`. -/
theorem realPhasePart_eq_self {s k : ℝ} {m₀ : ℝ≥0} {u : WeightedJet s m₀ k} (hu : u.IsReal) :
    realPhasePart u = u := by
  unfold realPhasePart
  rw [WeightedJet.conjugation_eq_self_iff.2 hu, ← two_smul ℂ u, smul_smul]
  norm_num

/-- If `A` is continuous, then the map `fun u => (1 / 2 : ℂ) • (u + A u)` is continuous. -/
private theorem continuous_real_part_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E → E) (hA : Continuous A) :
    Continuous (fun u => (1 / 2 : ℂ) • (u + A u)) :=
  (continuous_id.add hA).const_smul (1 / 2 : ℂ)

set_option synthInstance.maxHeartbeats 150000 in
/-- `realPhasePart (s := s) (m₀ := m₀) (k := k)` is continuous. -/
theorem continuous_realPhasePart (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    Continuous (realPhasePart (s := s) (m₀ := m₀) (k := k)) := by
  exact continuous_real_part_map _ (WeightedJet.conjugation s m₀ k).continuous

set_option synthInstance.maxHeartbeats 150000 in
/-- Reconstruction of a weighted jet by summing finitely many single spatial modes. -/
private def reconstructFiniteField {s k : ℝ} {m₀ : ℝ≥0} (A : Finset Λ)
    (F : A → H s (derivativeWeight m₀ k none) 2) : WeightedJet s m₀ k :=
  ∑ n ∈ A.attach, WeightedJet.singleSpatialMode n.val (F n)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1700000 in
/-- `reconstructFiniteField (s := s) (m₀ := m₀) (k := k) A` is continuous. -/
private theorem continuous_reconstructFiniteField {s k : ℝ} {m₀ : ℝ≥0} (A : Finset Λ) :
    Continuous (reconstructFiniteField (s := s) (m₀ := m₀) (k := k) A) :=
  continuous_finsetSum _ fun n _ => (continuous_singleSpatialMode n.val).comp (continuous_apply n)

set_option synthInstance.maxHeartbeats 150000 in
/-- If `u ∈ realFiniteFourierSpace s m₀ k A`, then `reconstructFiniteField A (fun n =>
phaseFourierCoeff s (derivativeWeight m₀ k none) n.val (u.val.component none))` equals `u.val`. -/
private theorem reconstructFiniteField_coeff_of_supported {s k : ℝ} {m₀ : ℝ≥0}
    (A : Finset Λ) (u : WeightedJet.realSubmodule s m₀ k)
    (hu : u ∈ realFiniteFourierSpace s m₀ k A) :
    reconstructFiniteField A (fun n => phaseFourierCoeff s (derivativeWeight m₀ k none)
      n.val (u.val.component none)) = u.val := by
  unfold reconstructFiniteField
  simp_rw [← WeightedJet.spatialMode_eq_singleSpatialMode u.val]
  rw [Finset.sum_attach]
  exact sum_spatialMode_of_mem_realFiniteFourierSpace u hu

set_option synthInstance.maxHeartbeats 150000 in
/-- There exists `φ : Λ → S` such that `φ` represents the top spatial Fourier coefficients of
`reconstructFiniteField (s := s) (m₀ := m₀) (k := k) A (fun n =>
WeightedBesselPotentialSpace.ofSchwartz (F n))` by Schwartz functions and for every `n ∉ A`, `φ n`
vanishes. -/
private theorem reconstructFiniteField_schwartz_coeffs {s k : ℝ} {m₀ : ℝ≥0}
    (A : Finset Λ) (F : A → S) :
    ∃ φ : Λ → S, HasSchwartzTopCoeffs
      (reconstructFiniteField (s := s) (m₀ := m₀) (k := k) A
        (fun n => WeightedBesselPotentialSpace.ofSchwartz (F n))) φ ∧
      ∀ n ∉ A, φ n = 0 := by
  let n : A → Λ := Subtype.val
  let η : A → ℝ → ℝ := fun _ _ => 1
  let φ := adjointTimeCoeffs A.attach n η F 0
  have hmap : A.attach.image n = A := Finset.attach_image_val
  have he : reconstructFiniteField (s := s) (m₀ := m₀) (k := k) A
      (fun j => WeightedBesselPotentialSpace.ofSchwartz (F j)) =
      adjointTimeTestJet s m₀ k A.attach n η F 0 := by
    simp only [reconstructFiniteField, adjointTimeTestJet, η, n, Complex.ofReal_one, one_smul]
  refine ⟨φ, ?_, fun j hj => ?_⟩
  swap
  · exact adjointTimeCoeffs_eq_zero A.attach n η F 0 j (by simpa only [hmap] using hj)
  rw [he]
  exact hasSchwartzTopCoeffs_adjointTimeTest s m₀ k A.attach n η F 0

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1700000 in
/-- If `φ` represents the top spatial Fourier coefficients of `u` by Schwartz functions, then the
map `fun n => (1 / 2 : ℂ) • (φ n + SchwartzMap.conjCLM (φ (-n)))` represents the top spatial
Fourier coefficients of `realPhasePart u` by Schwartz functions. -/
private theorem realPhasePart_schwartz_coeffs {s k : ℝ} {m₀ : ℝ≥0}
    {u : WeightedJet s m₀ k} {φ : Λ → S} (hφ : HasSchwartzTopCoeffs u φ) :
    HasSchwartzTopCoeffs (realPhasePart u)
      (fun n => (1 / 2 : ℂ) • (φ n + SchwartzMap.conjCLM (φ (-n)))) := by
  intro n
  simp only [realPhasePart, map_add, map_smul, WeightedJet.component_conjugation,
    phaseFourierCoeff_phaseConjugation, WeightedBesselPotentialSpace.toDistribution_smul,
    WeightedBesselPotentialSpace.toDistribution_add]
  congr 1
  rw [hφ n]
  congr 1
  have he : phaseFourierCoeff s (derivativeWeight m₀ k none) (-n) (u.component none) =
      WeightedBesselPotentialSpace.ofSchwartz (φ (-n)) := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    rw [hφ (-n), WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
  rw [he, weightedConjugation_ofSchwartz, WeightedBesselPotentialSpace.toDistribution_ofSchwartz]

set_option synthInstance.maxHeartbeats 150000 in
/-- A real field in the Galerkin range is approximable by real fields with
Schwartz velocity coefficients in the same spatial modes. -/
theorem mem_closure_real_finiteSchwartz_fields {s k : ℝ} {m₀ : ℝ≥0}
    (A : Finset Λ) (hA : ∀ j ∈ A, -j ∈ A) (u : WeightedJet.realSubmodule s m₀ k)
    (hu : u ∈ realFiniteFourierSpace s m₀ k A) :
    u.val ∈ closure {f : WeightedJet s m₀ k | f.IsReal ∧
      ∃ φ : Λ → S, HasSchwartzTopCoeffs f φ ∧ ∀ j ∉ A, φ j = 0} := by
  let L (v : A → H s (derivativeWeight m₀ k none) 2) :=
    realPhasePart (reconstructFiniteField (s := s) (m₀ := m₀) (k := k) A v)
  let W (φ : A → S) (j : A) : H s (derivativeWeight m₀ k none) 2 :=
    WeightedBesselPotentialSpace.ofSchwartz (φ j)
  let v (j : A) := phaseFourierCoeff s (derivativeWeight m₀ k none) j.val (u.val.component none)
  have hL := (continuous_realPhasePart s m₀ k).comp (continuous_reconstructFiniteField A)
  have hD : DenseRange W := DenseRange.piMap fun _ =>
    WeightedBesselPotentialSpace.denseRange_ofSchwartz (by norm_num)
  have hM : L v ∈ closure (L '' Set.range W) :=
    image_closure_subset_closure_image hL ⟨v, hD v, rfl⟩
  have hV : L v = u.val :=
    (congrArg realPhasePart (reconstructFiniteField_coeff_of_supported A u hu)).trans
      (realPhasePart_eq_self u.property)
  rw [hV] at hM
  apply closure_mono _ hM
  rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
  obtain ⟨ψ, hψ, hψ₀⟩ := reconstructFiniteField_schwartz_coeffs
    (s := s) (m₀ := m₀) (k := k) A φ
  refine ⟨realPhasePart_isReal _, _, realPhasePart_schwartz_coeffs hψ, fun j hj => ?_⟩
  have hj' : -j ∉ A := fun hn => hj (neg_neg j ▸ hA (-j) hn)
  simp only [hψ₀ j hj, hψ₀ (-j) hj', map_zero, add_zero, smul_zero]

end KineticTheory.Boltzmann.AMSY
