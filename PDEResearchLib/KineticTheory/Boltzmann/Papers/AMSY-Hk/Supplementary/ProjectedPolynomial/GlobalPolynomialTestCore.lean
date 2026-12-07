import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedEnergySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedCutoffDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.CollisionProfiles
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointCollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointTestModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spaces.RealStructure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.FormOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.SpatialCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.SpatialCollisionJetExtension

/-! # A linear Schwartz core for the projected mixed force -/

open Filter MeasureTheory PDEResLib
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open scoped PhaseReal ProjectedSpace

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)
/-- The real trial space supported on the chosen finite Fourier set `realFiniteFourierSpace 1 m (k
+ 3 * m) A`. -/
local notation "Trial[" m "," k "," A "]" => realFiniteFourierSpace 1 m (k + 3 * m) A

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 650000 in
/-- Keep both the projected test and its Schwartz coefficients in the domain of
the physical mixed collision, before extending to the full trial space. -/
def projectedPolynomialTestCore (m₀ : ℝ≥0) (k : ℝ) (A : Finset Modes) :
    Submodule ℝ (Trial[m₀, k, A] × (Modes → S)) where
  carrier := {p | HasSchwartzTopCoeffs p.1.val.val p.2 ∧ ∀ n ∉ A, p.2 n = 0}
  zero_mem' := by
    constructor
    · intro n
      change (phaseFourierCoeff 1 _ n ((WeightedJet.component none) 0)).toDistribution = _
      simp [WeightedBesselPotentialSpace.toDistribution_zero]
    · intro n _
      rfl
  add_mem' := by
    rintro ⟨u, ψ⟩ ⟨v, φ⟩ ⟨hu, hu₀⟩ ⟨hv, hv₀⟩
    change HasSchwartzTopCoeffs u.val.val ψ at hu
    change HasSchwartzTopCoeffs v.val.val φ at hv
    change ∀ n ∉ A, ψ n = 0 at hu₀
    change ∀ n ∉ A, φ n = 0 at hv₀
    constructor
    · intro n
      change (phaseFourierCoeff 1 _ n ((WeightedJet.component none)
        (u.val.val + v.val.val))).toDistribution =
        SchwartzMap.toTemperedDistributionCLM (Vel 3) ℂ volume (ψ n + φ n)
      rw [map_add, map_add, WeightedBesselPotentialSpace.toDistribution_add, hu n, hv n, map_add]
    · intro n hn
      change ψ n + φ n = 0
      rw [hu₀ n hn, hv₀ n hn, add_zero]
  smul_mem' := by
    rintro r ⟨u, ψ⟩ ⟨hu, hu₀⟩
    change HasSchwartzTopCoeffs u.val.val ψ at hu
    change ∀ n ∉ A, ψ n = 0 at hu₀
    constructor
    · intro n
      change (phaseFourierCoeff 1 _ n ((WeightedJet.component none)
        ((r : ℂ) • u.val.val))).toDistribution =
        SchwartzMap.toTemperedDistributionCLM (Vel 3) ℂ volume ((r : ℂ) • ψ n)
      rw [map_smul, map_smul, WeightedBesselPotentialSpace.toDistribution_smul, hu n, map_smul]
    · intro n hn
      change (r : ℂ) • ψ n = 0
      rw [hu₀ n hn, smul_zero]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Forget the Schwartz coefficients when viewing a smooth test as a trial vector. -/
def projectedPolynomialTestToTrial (m₀ : ℝ≥0) (k : ℝ) (A : Finset Modes) :
    projectedPolynomialTestCore m₀ k A →ₗ[ℝ] Trial[m₀, k, A] :=
  (LinearMap.fst ℝ Trial[m₀, k, A] (Modes → S)).comp
    (projectedPolynomialTestCore m₀ k A).subtype

set_option maxHeartbeats 475000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A projected vector with explicit Schwartz coefficients belongs to the linear core. -/
def mkProjectedPolynomialTest (m₀ : ℝ≥0) (k : ℝ) (A : Finset Modes)
    (v : Trial[m₀, k, A]) (ψ : Modes → S)
    (hψ : HasSchwartzTopCoeffs v.val.val ψ) (hψ₀ : ∀ n ∉ A, ψ n = 0) :
    projectedPolynomialTestCore m₀ k A := by
  refine ⟨(v, ψ), ?_⟩
  change HasSchwartzTopCoeffs v.val.val ψ ∧ ∀ n ∉ A, ψ n = 0
  exact ⟨hψ, hψ₀⟩

set_option maxHeartbeats 475000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Assume `ψ` represents the top spatial Fourier coefficients of `v.val.val` by Schwartz
functions and `∀ n ∉ A, ψ n = 0`. Then `projectedPolynomialTestToTrial m₀ k A
(mkProjectedPolynomialTest m₀ k A v ψ hψ hψ₀)` equals `v`. -/
theorem projectedPolynomialTestToTrial_mk (m₀ : ℝ≥0) (k : ℝ) (A : Finset Modes)
    (v : Trial[m₀, k, A]) (ψ : Modes → S)
    (hψ : HasSchwartzTopCoeffs v.val.val ψ) (hψ₀ : ∀ n ∉ A, ψ n = 0) :
    projectedPolynomialTestToTrial m₀ k A (mkProjectedPolynomialTest m₀ k A v ψ hψ hψ₀) =
      v := rfl

set_option maxHeartbeats 525000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A lift of a projected Schwartz test and its coefficients to the polynomial test core. -/
private def projectedSchwartzTestCoreLift (m₀ : ℝ≥0) (k : ℝ) (A : Finset Modes)
    (x : ProjectedSchwartzTest m₀ k A) : projectedPolynomialTestCore m₀ k A := by
  let ψ := Classical.choose x.property
  have hx := Classical.choose_spec x.property
  exact mkProjectedPolynomialTest m₀ k A x.val ψ hx.1 hx.2

set_option maxHeartbeats 525000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- `projectedPolynomialTestToTrial m₀ k A (projectedSchwartzTestCoreLift m₀ k A x)` equals
`x.val`. -/
private theorem projectedPolynomialTestToTrial_lift (m₀ : ℝ≥0) (k : ℝ) (A : Finset Modes)
    (x : ProjectedSchwartzTest m₀ k A) :
    projectedPolynomialTestToTrial m₀ k A (projectedSchwartzTestCoreLift m₀ k A x) = x.val := rfl

/-- If `i` has dense range and `∀ x, j (f x) = i x`, then `j` has dense range. -/
private theorem denseRange_of_factor {X Y Z : Type*} [TopologicalSpace Z]
    {i : X → Z} (hi : DenseRange i) {j : Y → Z} (f : X → Y)
    (h : ∀ x, j (f x) = i x) : DenseRange j := by
  have hs : Set.range i ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, h x⟩
  exact fun z => closure_mono hs (hi z)

set_option maxHeartbeats 925000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Passing to the linear core preserves density in the projected viscous norm. -/
theorem denseRange_projectedPolynomialTestToTrial (m₀ : ℝ≥0) (k : ℝ) (A : Finset Modes)
    (hA : ∀ n ∈ A, -n ∈ A) : DenseRange (projectedPolynomialTestToTrial m₀ k A) := by
  let X := ProjectedSchwartzTest m₀ k A
  let Y := projectedPolynomialTestCore m₀ k A
  let Z := Trial[m₀, k, A]
  let i : X → Z := Subtype.val
  let j : Y → Z := fun y => projectedPolynomialTestToTrial m₀ k A y
  let f : X → Y := projectedSchwartzTestCoreLift m₀ k A
  have hi := denseRange_projectedSchwartzTest m₀ k A hA
  have he := projectedPolynomialTestToTrial_lift m₀ k A
  change DenseRange j
  refine @denseRange_of_factor X Y Z (ProjectedSpace.instProjectedFourierTopology 1 m₀ _ A)
    i ?_ j f ?_
  · exact hi
  · exact he

end KineticTheory.Boltzmann.AMSY
