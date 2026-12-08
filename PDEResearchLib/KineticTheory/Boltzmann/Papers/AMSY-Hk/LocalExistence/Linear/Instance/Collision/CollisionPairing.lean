import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.Inclusions
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.Collision.VelocityTest
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.WeightedFourierTests
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.FiniteModeCollisionForm

/-! # Physical collision pairings for the polynomial forward problem -/

open PDEResLib MeasureTheory Set
open scoped NNReal ENNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY


/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)
local notation "W[" s "," γ "," m "," k "]" => RealPhaseSobolev s m (k + γ / 2)

/-- The collision part of (S1) as a bounded form on the dissipation and trial
spaces. Proposition 2.2 provides the velocity pairing after assigning the
surplus weight to the test. The spatial form must implement the zeroth and
second spatial energy tests and agree with their physical moments. -/
structure ForwardPolynomialCollision (K : CollisionKernel 3) (s γ k : ℝ) (m₀ : ℝ≥0)
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) where
  /-- Frozen-background dependence, with both arguments in the dissipation space. -/
  background : W[s, γ, m₀, k] →L[ℝ] W[s, γ, m₀, k] →L[ℝ] ForwardTrialSpace m₀ k →L[ℝ] ℝ
  /-- The two terms with a fixed Maxwellian background or partner. -/
  maxwellian : W[s, γ, m₀, k] →L[ℝ] ForwardTrialSpace m₀ k →L[ℝ] ℝ
  /-- The sum agrees with the physical weak collision form on smooth tests. -/
  eq_moments : ∀ (g u : W[s, γ, m₀, k]) (v : ForwardTrialSpace m₀ k)
    (A : Finset Modes) (ψ : Modes → S),
    HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).toComplex ψ →
    (∀ n ∉ A, ψ n = 0) →
    let I := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
    let f := (I u).toComplex
    let F := (I g).toComplex
    background g u v + maxwellian u v =
      ∑ n ∈ A, ((collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
          F.density f.perturbation) +
        collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
          f.perturbation (fun _ => stdMaxwellian 3)).re

/-- The remaining identification of the real spatial form with (S1).
The forms use one spatial integration by parts for the second-order energy tests. -/
def ForwardSpatialCollisionAgreement (K : CollisionKernel 3) {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ)
    (Q : W[s, γ, m₀, k] →L[ℝ] W[s, γ, m₀, k] →L[ℝ] ForwardTrialSpace m₀ k →L[ℝ] ℝ) :
    Prop :=
  let M : W[s, γ, m₀, k] :=
    RealPhaseSobolev.ofReal (maxwellianState s m₀ (k + γ / 2)) (maxwellianState_isReal _ _ _)
  ∀ (g u : W[s, γ, m₀, k]) (v : ForwardTrialSpace m₀ k) (A : Finset Modes) (ψ : Modes → S),
    HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).toComplex ψ →
    (∀ n ∉ A, ψ n = 0) →
    let I := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
    let f := (I u).toComplex
    let F := (I g).toComplex
    Q g u v + (Q M u v + Q u M v) =
      ∑ n ∈ A, ((collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
          F.density f.perturbation) +
        collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
          f.perturbation (fun _ => stdMaxwellian 3)).re

/-- The two placements of the fixed Maxwellian in the forward form. -/
def forwardMaxwellianPart {W V : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : W →L[ℝ] W →L[ℝ] V →L[ℝ] ℝ) (M : W) : W →L[ℝ] V →L[ℝ] ℝ :=
  Q M + Q.flip M

/-- Package the physical spatial form with its two Maxwellian specializations. -/
def ForwardSpatialCollisionAgreement.toForwardPolynomialCollision
    {K : CollisionKernel 3} {s γ k : ℝ} {m₀ : ℝ≥0}
    {hs : 0 ≤ s} {hγ : 0 ≤ γ}
    {Q : W[s, γ, m₀, k] →L[ℝ] W[s, γ, m₀, k] →L[ℝ] ForwardTrialSpace m₀ k →L[ℝ] ℝ}
    (hQ : ForwardSpatialCollisionAgreement K hs hγ Q) :
    ForwardPolynomialCollision K s γ k m₀ hs hγ where
  background := Q
  maxwellian := forwardMaxwellianPart Q
    (RealPhaseSobolev.ofReal (maxwellianState s m₀ (k + γ / 2)) (maxwellianState_isReal _ _ _))
  eq_moments := hQ

/-! The dual of the forward trial space and the collision form space carry their norms
through instances declared once, by name. -/

instance forwardTrialDualNorm (m₀ : ℝ≥0) (k : ℝ) :
    NormedAddCommGroup (ForwardTrialSpace m₀ k →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

instance forwardTrialDualScalar (m₀ : ℝ≥0) (k : ℝ) :
    NormedSpace ℝ (ForwardTrialSpace m₀ k →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

instance forwardCollisionFormNorm (s l k : ℝ) (m₀ : ℝ≥0) :
    NormedAddCommGroup (RealPhaseSobolev s m₀ l →L[ℝ] ForwardTrialSpace m₀ k →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

end KineticTheory.Boltzmann.AMSY
