import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.CutoffForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedEnergySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedCutoffDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.CollisionProfiles
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointCollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointTestModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.GlobalEnergyClosure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spaces.RealStructure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianDecay
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.FormOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.SourceRepresentation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedGap
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.PhaseMacroProjection
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedMacroProjection
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.SpatialCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.SpatialCollisionJetExtension

/-! # The polynomial damping term in the projected trial space -/

open MeasureTheory
open scoped NNReal SchwartzMap InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open scoped PhaseReal ProjectedSpace

/-- The real trial space supported on the chosen finite Fourier set `realFiniteFourierSpace 1 m (k
+ 3 * m) A`. -/
local notation "Trial[" m "," k "," A "]" => realFiniteFourierSpace 1 m (k + 3 * m) A

/-- `(⟪u, (weightedVelocityCutoff R w).compLpL 2 volume u⟫_ℂ).re` is nonnegative. -/
theorem inner_phaseVelocityCutoff_nonneg (R : ℕ) (w : ℝ) (u : PhaseL2 0 w) :
    0 ≤ (⟪u, (weightedVelocityCutoff R w).compLpL 2 volume u⟫_ℂ).re := by
  let W := weightedVelocityCutoff R w
  let z := W.compLpL 2 volume u
  rw [L2.inner_def]
  have hi : Integrable (fun x => ⟪u x, z x⟫_ℂ) volume := L2.integrable_inner u z
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi]
  apply integral_nonneg_of_ae
  filter_upwards [W.coeFn_compLpL u] with x hx
  change 0 ≤ (⟪u x, z x⟫_ℂ).re
  change z x = W (u x) at hx
  rw [hx]
  exact re_inner_weightedVelocityCutoff_nonneg R w (u x)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The real pivot form of the same velocity cutoff as in the Gaussian
source, restricted to the viscous trial space. -/
def projectedVelocityDamping {m₀ : ℝ≥0} {k : ℝ}
    (A : Finset (Fin 3 → ℤ)) (R : ℕ) (hk : 0 ≤ k - 2 * m₀) :
    Trial[m₀, k, A] →L[ℝ] StrongDual ℝ Trial[m₀, k, A] := by
  let P := projectedViscousVal m₀ k A
  let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
    (by norm_num) (le_add_of_nonneg_right (by positivity))
  let J : Trial[m₀, k, A] →L[ℝ] weightedEnergyRange 0 m₀ k :=
    ((weightedEnergyToRange 0 m₀ k).comp I).restrictScalars ℝ |>.comp P
  let C : Trial[m₀, k, A] →L[ℝ] weightedEnergyRange 0 m₀ k :=
    (((weightedEnergyToRange 0 m₀ k).comp (gaussianSpatialEmbedding m₀ k)).comp
      ((gaussianSpatialCutoff R hk).comp I)).restrictScalars ℝ |>.comp P
  exact ((ContinuousLinearMap.compL ℝ Trial[m₀, k, A]
    (weightedEnergyRange 0 m₀ k) ℝ).flip J).comp ((innerSL ℝ).comp C)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The trial-space velocity cutoff has nonnegative diagonal, so its
coefficient in equation (S1) contributes damping in the energy. -/
theorem projectedVelocityDamping_nonneg {m₀ : ℝ≥0} {k : ℝ}
    (A : Finset (Fin 3 → ℤ)) (R : ℕ) (hk : 0 ≤ k - 2 * m₀) (u : Trial[m₀, k, A]) :
    0 ≤ projectedVelocityDamping A R hk u u := by
  let P := projectedViscousVal m₀ k A
  let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
    (by norm_num) (le_add_of_nonneg_right (by positivity))
  let z := I (P u)
  let f := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk z)
  change 0 ≤ ⟪weightedEnergyToRange 0 m₀ k f, weightedEnergyToRange 0 m₀ k z⟫_ℝ
  rw [real_inner_comm, inner_weightedEnergyToRange]
  rw [Complex.add_re, Complex.re_sum]
  have h (a : SpatialDerivative) : 0 ≤ (⟪z.component a, f.component a⟫_ℂ).re := by
    rw [show f.component a =
      (weightedVelocityCutoff R (derivativeWeight m₀ k a)).compLpL 2 volume
        (z.component a) from gaussianSpatialEmbedding_cutoff_component R hk z a]
    exact inner_phaseVelocityCutoff_nonneg R _ _
  exact add_nonneg (h none) (Finset.sum_nonneg fun a _ => h (some (.inr a)))


set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The forward damping form agrees with the physical multiplier in each
smooth retained Fourier mode. -/
theorem projectedVelocityDamping_eq_moments {m₀ : ℝ≥0} {k : ℝ}
    (A : Finset (Fin 3 → ℤ)) (R : ℕ) (hk : 0 ≤ k - 2 * m₀)
    (u v : Trial[m₀, k, A]) (ψ : (Fin 3 → ℤ) → 𝓢(Vel 3, ℂ))
    (hψ : HasSchwartzTopCoeffs v.val.val ψ) (hψ₀ : ∀ n ∉ A, ψ n = 0) :
    let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
      (by norm_num) (le_add_of_nonneg_right (by positivity))
    let w := derivativeWeight m₀ k none
    projectedVelocityDamping A R hk u v =
      ∑ n ∈ A, (phaseMomentCLM w n (weightedAdjointModeTest m₀ k n (ψ n))
        ((weightedVelocityCutoff R w).compLpL 2 volume ((I u.val.val).component none))).re := by
  intro I w
  let z := I v.val.val
  let f := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk (I u.val.val))
  have hφ : HasSchwartzTopCoeffs z ψ :=
    hasSchwartzTopCoeffs_inclusion (by norm_num) (le_add_of_nonneg_right (by positivity)) hψ
  change ⟪weightedEnergyToRange 0 m₀ k f, weightedEnergyToRange 0 m₀ k z⟫_ℝ = _
  rw [real_inner_comm, weightedEnergyToRange_inner_eq_moments A z f ψ hφ hψ₀]
  have he : f.component none =
      (weightedVelocityCutoff R w).compLpL 2 volume ((I u.val.val).component none) :=
    gaussianSpatialEmbedding_cutoff_component R hk (I u.val.val) none
  apply Finset.sum_congr rfl
  intro n _
  change (phaseMomentCLM w n _ (f.component none)).re = _
  rw [he]

end KineticTheory.Boltzmann.AMSY
