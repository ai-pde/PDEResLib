import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.FrozenCollisionTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.CutoffForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedEvolution
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedCutoffDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.CollisionProfiles
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.VelocityDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.WeakTimeEnergy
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

/-! # The forced polynomial summand in the splitting proof -/

open MeasureTheory Set PDEResLib
open scoped NNReal SchwartzMap InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open scoped PhaseReal ProjectedSpace

/-- The real trial space supported on the chosen finite Fourier set `realFiniteFourierSpace 1 m (k
+ 3 * m) A`. -/
local notation "Trial[" m "," k "," A "]" => realFiniteFourierSpace 1 m (k + 3 * m) A

/-- The continuous linear inclusion obtained by composing the projection `P` with `I`. -/
private def composePolynomialInclusion {E V Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
    (P : E →L[ℝ] V) (I : V →L[ℂ] Y)
    (hV : ∀ (r : ℝ) (v : V), r • v = (r : ℂ) • v)
    (hY : ∀ (r : ℝ) (y : Y), r • y = (r : ℂ) • y) : E →L[ℝ] Y where
  toFun := fun u => I (P u)
  map_add' := fun u v => (congrArg I (P.map_add u v)).trans (I.map_add (P u) (P v))
  map_smul' := fun r u => by
    change I (P (r • u)) = r • I (P u)
    rw [P.map_smul, hV, hY, I.map_smul]
  cont := I.continuous.comp P.continuous

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Include a projected viscous trajectory into the polynomial energy space. -/
def projectedPolynomialInput (m₀ : ℝ≥0) (k : ℝ) (A : Finset (Fin 3 → ℤ)) :
    Trial[m₀, k, A] →L[ℝ] WeightedJet 0 m₀ k := by
  let P := projectedViscousVal m₀ k A
  let I : WeightedJet 1 m₀ (k + 3 * m₀) →L[ℂ] WeightedJet 0 m₀ k :=
    WeightedJet.inclusion (by norm_num) (le_add_of_nonneg_right (by positivity))
  exact composePolynomialInclusion P I (fun _ _ => rfl) (fun _ _ => rfl)

/-- Restriction of a continuous real functional by precomposition with `P`. -/
private def restrictPolynomialDual {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : E →L[ℝ] V) : StrongDual ℝ V →L[ℝ] StrongDual ℝ E :=
  (ContinuousLinearMap.compL ℝ E V ℝ).flip P

set_option maxHeartbeats 625000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Restrict the restored Maxwellian source to the dual of the projected space. -/
def projectedPolynomialMaxwellian {K : CollisionKernel 3} {m₀ : ℝ≥0} {k : ℝ}
    (A : Finset (Fin 3 → ℤ)) (Q : ProjectedVelocityCollision K m₀ k) :
    WeightedJet 0 m₀ k →L[ℝ] StrongDual ℝ Trial[m₀, k, A] :=
  (restrictPolynomialDual (projectedViscousVal m₀ k A)).comp (projectedSource A Q)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The frozen projected equation with the Maxwellian slot restored to the
unknown and the velocity damping and prescribed source of (S1) added. -/
def projectedPolynomialRHS {K : CollisionKernel 3} {m₀ : ℝ≥0} {k : ℝ}
    (A : Finset (Fin 3 → ℤ)) (hr : 1 ≤ 2 * (3 * (m₀ : ℝ))) (κ lam M : ℝ)
    (Q : ProjectedVelocityCollision K m₀ k)
    (cut : Trial[m₀, k, A] →L[ℝ] StrongDual ℝ Trial[m₀, k, A])
    (g : WeightedJet 0 m₀ k) (u : Trial[m₀, k, A])
    (source : StrongDual ℝ Trial[m₀, k, A]) :
    StrongDual ℝ Trial[m₀, k, A] :=
  projectedEvolutionRHS A hr κ lam Q g u +
    projectedPolynomialMaxwellian A Q (projectedPolynomialInput m₀ k A u - g) -
    M • cut u + source

/-- The tested nonlinear collision splits into the two linearized tests,
the frozen collision with the polynomial summand, and the mixed forcing. -/
theorem split_collision_form {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Q : E →L[ℝ] E →L[ℝ] F)
    (μ u v : E) :
    Q (μ + (u + v)) (μ + (u + v)) =
      Q μ μ + (Q μ v + Q v μ) +
        (Q (μ + (u + v)) u + Q u μ + Q (u + v) v) := by
  simp only [map_add, add_apply]
  abel

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Eq. (S1) at the level of the continuous spatial Fourier collision test.
The Maxwellian input is an element of the same polynomial velocity space. -/
theorem collisionMoment_split_polynomial {K : CollisionKernel 3} {s γ w : ℝ}
    {B : ℝ≥0} (hK : NonCutoff.HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < w) (n : Fin 3 → ℤ) (φ : 𝓢(Vel 3, ℂ))
    (μ u v : PhaseL2 0 w) :
    let q (a b : PhaseL2 0 w) := collisionMoment K n φ
      (fun x z => (velocityRepresentative (a x) z).re)
      (fun x z => (velocityRepresentative (b x) z).re)
    q (μ + (u + v)) (μ + (u + v)) =
      q μ μ + (q μ v + q v μ) +
        (q (μ + (u + v)) u + q u μ + q (u + v) v) := by
  obtain ⟨Q, hQ⟩ := exists_continuous_frozen_collisionMoment hK hk hs hγ hγ₁ hkin hw n φ
  intro q
  have he (a b : PhaseL2 0 w) : Q a b = q a b := (hQ a b).2
  simpa only [he] using split_collision_form Q μ u v

end KineticTheory.Boltzmann.AMSY
