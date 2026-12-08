import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.Profiles.Identification
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedCutoffDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.CollisionProfiles
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.VelocityDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.WeakTimeEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointCollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointTestModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointTestSpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.GlobalEnergyClosure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialLowerEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialLowerTrace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialUniqueness
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialWeakForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.NonNegativity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.PhaseSignPivot
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.ViscousExistence
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.LinearInstance.ForwardSolution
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

/-! # Identification of the polynomial profile in the forward framework -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open scoped ProjectedSpace ForwardProfileInstances

open NonCutoff

/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)
/-- Lebesgue measure on the open time interval `Ioo 0 T`. -/
local notation "ν[" T "]" => Measure.restrict (volume : Measure ℝ) (Ioo 0 T)
/-- The real weighted jet space `WeightedJet.realSubmodule s m (k + γ / 2)`. -/
local notation "W[" s "," γ "," m "," k "]" => WeightedJet.realSubmodule s m (k + γ / 2)
/-- The forward energy subspace `forwardEnergySubmodule 0 m k`. -/
local notation "H[" m "," k "]" => forwardEnergySubmodule 0 m k
/-- The weighted jet space `WeightedJet 0 m k`. -/
local notation "J[" m "," k "]" => WeightedJet 0 m k
/-- The space of square-integrable functions `Lp (WeightedBesselPotentialSpace.realSubmodule (Vel
3) s w) 2 μ`. -/
local notation "V₋[" s "," w "]" => Lp (WeightedBesselPotentialSpace.realSubmodule (Vel 3) s w) 2 μ
/-- The space of square-integrable functions `Lp (Lp ℝ 2 (volume : Measure (Vel 3))) 2 μ`. -/
local notation "H₋" => Lp (Lp ℝ 2 (volume : Measure (Vel 3))) 2 μ

open scoped ForwardFormInstances PDEResLib.TorusSobolev
attribute [local instance 4000] WeightedJet.realSubmoduleInnerProductSpace
  WeightedJet.realSubmoduleCompleteSpace

  WeightedJet.realSubmoduleCompleteSpace

open scoped InnerProductSpace RealInnerProductSpace

/-- Assume `∀ᵐ t ∂ν, ∀ u, U t u = F (G t) u`, `∀ᵐ t ∂ν, ∀ u, V t u = B (G t) u`, and `∀ g u, F g u
= B g u - shift u`. Then for almost every `t` with respect to `ν`, for every `u`, `U t u` equals
`V t u - shift u`. -/
private theorem garding_values_from_physical {X Y : Type*} {ν : Measure ℝ}
    {U V : ℝ → X → ℝ} {F B : Y → X → ℝ} {shift : X → ℝ} (G : ℝ → Y)
    (hU : ∀ᵐ t ∂ν, ∀ u, U t u = F (G t) u)
    (hV : ∀ᵐ t ∂ν, ∀ u, V t u = B (G t) u)
    (h : ∀ g u, F g u = B g u - shift u) :
    ∀ᵐ t ∂ν, ∀ u, U t u = V t u - shift u := by
  filter_upwards [hU, hV] with t hU' hV'
  intro u
  exact (hU' u).trans ((h (G t) u).trans (congrArg (· - shift u) (hV' u).symm))

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The shared physical test agrees on the actual Gårding forms after
subtracting the lower pivot contribution of the exponential weight. -/
theorem forwardGarding_eq_on_lift_of_physical_fields {K : CollisionKernel 3}
    {s γ k w M rate : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₀ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (Q : ForwardPolynomialCollision K s γ k m₀ hs hγ) (Q₀ : RealWeightedCollisionForm K s γ w)
    (hd : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (hw : w ≤ derivativeWeight m₀ k none) (hk : 0 ≤ k - 2 * m₀) (R : ℕ)
    (G : ℝ → W[s, γ, m₀, k]) (P : ForwardEvolutionData s γ k m₀)
    (L : WeakerTriple W[s, γ, m₀, k] V₋[s, w + γ / 2] H₋ P.T)
    (v : ForwardTrialSpace m₀ k) (φ₀ : V₋[s, w + γ / 2]) :
    let E := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
    let hr : w + γ / 2 ≤ derivativeWeight m₀ (k + γ / 2) none :=
      (show w + γ / 2 ≤ w + γ / 2 + 2 * s by linarith).trans he
    let H := phaseSignGelfandBetween μ hs (show w ≤ w + γ / 2 by linarith)
    let F (g u : W[s, γ, m₀, k]) := -(Q.background g u v + Q.maxwellian u v) +
      forwardLocalizedForm hs hs₁ hγ hγ₀ R hk M rate u v
    let B₀ (g u : W[s, γ, m₀, k]) :=
      forwardLowerCollision hs hγ Q₀ hd he hw hk R M (E g).val u φ₀
    let shift (u : W[s, γ, m₀, k]) := rate * ⟪H.ι (forwardLowerInclusion hr u), H.ι φ₀⟫_ℝ
    (∀ᵐ t ∂P.μ, ∀ u v, P.gardingForm t u v =
      -(Q.background (G t) u v + Q.maxwellian u v) +
        forwardLocalizedForm hs hs₁ hγ hγ₀ R hk M rate u v) →
    (∀ᵐ t ∂P.μ, ∀ u v, L.gardingForm t u v =
      forwardLowerCollision hs hγ Q₀ hd he hw hk R M (E (G t)).val u v) →
    (∀ g u, F g u = B₀ g u - shift u) →
    ∀ᵐ t ∂P.μ, ∀ u, P.gardingForm t u v = L.gardingForm t u φ₀ - shift u := by
  intro E hr H F B₀ shift hG hLG hForm
  have high : ∀ᵐ t ∂P.μ, ∀ u, P.gardingForm t u v = F (G t) u :=
    hG.mono fun t ht u => ht u v
  have low : ∀ᵐ t ∂P.μ, ∀ u, L.gardingForm t u φ₀ = B₀ (G t) u :=
    hLG.mono fun t ht u => ht u φ₀
  let compare := @garding_values_from_physical W[s, γ, m₀, k] W[s, γ, m₀, k] P.μ
    (fun t u => P.gardingForm t u v) (fun t u => L.gardingForm t u φ₀) F B₀ shift G
  exact compare high low hForm

end KineticTheory.Boltzmann.AMSY
