import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.SplittingClosure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.ForwardProblem
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.LowerInstance
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalPolynomialWeakForm

/-! # Finite-horizon inputs for the framework proof of AMSY Theorem 1.2 -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal ProjectedSpace ForwardFormInstances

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

attribute [local instance 4000] WeightedJet.realSubmoduleInnerProductSpace
  WeightedJet.realSubmoduleCompleteSpace

set_option synthInstance.maxHeartbeats 150000

namespace ForwardProfileInstances

/-- The action of `ℝ` by scalar multiplication on `WeightedJet.realSubmodule s m₀ k`. -/
scoped instance (priority := 5000) profileForwardSMul (s k : ℝ) (m₀ : ℝ≥0) :
    SMul ℝ (WeightedJet.realSubmodule s m₀ k) :=
  (ProjectedSpace.instProjectedRealScalar s m₀ k).toModule.toSMul

set_option synthInstance.maxHeartbeats 150000 in
/-- The normed additive group structure on `[s, w]`. -/
scoped instance (priority := 4000) profileLowerTrialNorm (s w : ℝ) :
    NormedAddCommGroup V₋[s, w] := Lp.instNormedAddCommGroup

set_option synthInstance.maxHeartbeats 150000 in
/-- The normed vector space structure over `ℝ` on `[s, w]`. -/
scoped instance (priority := 4000) profileLowerTrialScalar (s w : ℝ) :
    NormedSpace ℝ V₋[s, w] := Lp.instNormedSpace

end ForwardProfileInstances

open scoped ForwardProfileInstances

/-- Constants in the finite-horizon energy and absorption estimates. -/
structure FrameworkProfileConstants where
  /-- The allowed radius in the forward profile bounds. -/
  radius : ℝ
  /-- The exponential rate used to weight the profile in time. -/
  rate : ℝ
  /-- The error coefficient absorbed into the supremum and dissipation estimates. -/
  small : ℝ
  /-- The coefficient of the Gaussian energy in the absorption estimate. -/
  gaussianEnergy : ℝ
  /-- The available coercivity constant for the forward profile estimate. -/
  coercivity : ℝ
  /-- The constant controlling the contribution of the initial data. -/
  datum : ℝ
  /-- The coefficient of the Gaussian dissipation bound. -/
  gaussianDissipation : ℝ
  /-- The coefficient of the Gaussian supremum bound. -/
  gaussianSup : ℝ
  /-- The pivot-space comparison constant, at least one. -/
  pivot : ℝ
  /-- The growth constant in the profile estimate. -/
  growth : ℝ
  /-- `radius` is positive. -/
  radius_pos : 0 < radius
  /-- `rate` is positive. -/
  rate_pos : 0 < rate
  /-- `small` is nonnegative. -/
  small_nonneg : 0 ≤ small
  /-- `gaussianEnergy` is nonnegative. -/
  gaussianEnergy_nonneg : 0 ≤ gaussianEnergy
  /-- `coercivity` is positive. -/
  coercivity_pos : 0 < coercivity
  /-- `datum` is positive. -/
  datum_pos : 0 < datum
  /-- `gaussianDissipation` is nonnegative. -/
  gaussianDissipation_nonneg : 0 ≤ gaussianDissipation
  /-- `gaussianSup` is nonnegative. -/
  gaussianSup_nonneg : 0 ≤ gaussianSup
  /-- `1` is bounded above by `pivot`. -/
  pivot_ge_one : 1 ≤ pivot
  /-- `growth` is positive. -/
  growth_pos : 0 < growth
  /-- `4 * small` is bounded above by `1`. -/
  absorb_sup : 4 * small ≤ 1
  /-- `4 * small * gaussianEnergy` is bounded above by `coercivity`. -/
  absorb_diss : 4 * small * gaussianEnergy ≤ coercivity
  /-- The radius at which the velocity cutoff is applied. -/
  cutoffRadius : ℕ
  /-- The strength of the localized velocity damping. -/
  cutoffStrength : ℝ
  /-- `cutoffStrength` is positive. -/
  cutoffStrength_pos : 0 < cutoffStrength

/-- Weighted square dissipation of the polynomial trajectory on a finite horizon. -/
def forwardProfileDissipation {W : Type*} [Norm W] (T rate : ℝ) (p : ℝ → W) : ℝ :=
  ∫ t in Ioo 0 T, (Real.exp (rate * t) * ‖p t‖) ^ 2

/-- A physical trajectory has the indicated square bound on its weighted supremum. -/
def WeightedProfileBound {X : Type*} [Norm X] (T rate E : ℝ) (p : ℝ → X) : Prop :=
  ∀ᵐ t ∂ν[T], (Real.exp (rate * t) * ‖p t‖) ^ 2 ≤ E

/-- Square integrability after multiplication by the exponential time weight. -/
def WeightedProfileMemLp {X : Type*} [NormedAddCommGroup X] [SMul ℝ X]
    (ν : Measure ℝ) (rate : ℝ) (u : ℝ → X) : Prop :=
  MemLp (fun t => Real.exp (rate * t) • u t) 2 ν

set_option maxHeartbeats 700000 in
/-- The exponentially conjugated weak equation for the forward framework. -/
def ForwardWeightedEquation {V W H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : LinearEvolutionData V W H) (rate : ℝ) (u₀ : H)
    (F : ℝ → StrongDual ℝ W) (u : ℝ → W) : Prop :=
  A.IsWeakSolution u₀ (fun t => Real.exp (rate * t) • F t)
    (fun t => Real.exp (rate * t) • u t)

set_option maxHeartbeats 700000 in
/-- The dissipation-space trajectory represents the physical polynomial part. -/
def ForwardPhysicalLift {s γ k : ℝ} {m₀ : ℝ≥0} (hs : 0 ≤ s) (hγ : 0 ≤ γ)
    (T : ℝ) (u : ℝ → W[s, γ, m₀, k]) (p : ℝ → J[m₀, k]) : Prop :=
  let I := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
  (fun t => (I (u t)).val) =ᵐ[ν[T]] p

/-- Control the physical energy by the forward pivot on a local trajectory. -/
def ForwardPivotControl {X W H : Type*} [Norm X] [Norm H] (ν : Measure ℝ)
    (L : W → H) (C : ℝ) (u : ℝ → W) (p : ℝ → X) : Prop :=
  ∀ᵐ t ∂ν, ‖p t‖ ^ 2 ≤ C * ‖L (u t)‖ ^ 2

set_option maxHeartbeats 975000 in
/-- The forward operators agree with the localized physical equation. -/
def PhysicalForwardForms {K : CollisionKernel 3} {s γ k T : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (rate : ℝ) (f : ℝ → J[m₀, k]) (R : ℕ) (M : ℝ)
    (A : ForwardEvolutionData s γ k m₀) : Prop :=
  let I := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
  ∃ (hs₁ : s ≤ 1) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ)) (hm : 1 ≤ 2 * (m₀ : ℝ))
    (hk : 0 ≤ k - 2 * m₀) (Q : ForwardPolynomialCollision K s γ k m₀ hs hγ)
    (G : ℝ → W[s, γ, m₀, k]),
    (fun t => (I (G t)).val) =ᵐ[ν[T]] f ∧
    (∀ v, A.incVW v = forwardTrialToDissipation m₀ k hs₁ hγ₁ v) ∧
    (∀ v z, A.skewForm v z = forwardTransportForm (k := k) hm v z) ∧
    ∀ᵐ t ∂ν[T], ∀ p v, A.gardingForm t p v =
      -(Q.background (G t) p v + Q.maxwellian p v) +
        forwardLocalizedForm hs hs₁ hγ hγ₁ R hk M rate p v

set_option maxHeartbeats 975000 in
/-- The physical forward record, with the projections and budgets used in (E1). -/
def PhysicalForwardRecord {K : CollisionKernel 3} {s γ k T : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (C : FrameworkProfileConstants)
    (f : ℝ → J[m₀, k]) (f₀ : J[m₀, k]) (R : ℕ) (M : ℝ)
    (A : ForwardEvolutionData s γ k m₀) (u₀ : H[m₀, k]) : Prop :=
  let L := forwardDissipationToEnergy m₀ k hs hγ
  A.T = T ∧ A.skewConst = 0 ∧ A.gardingConst = C.coercivity ∧
  (∀ p : W[s, γ, m₀, k], A.incWH p = L p) ∧
  u₀.val = weightedEnergyToRange 0 m₀ k f₀ ∧
  (∀ u p, ForwardPhysicalLift hs hγ T u p → ForwardPivotControl ν[T] A.incWH C.pivot u p) ∧
  C.pivot * (‖u₀‖ ^ 2 * C.growth) ≤ C.datum * ‖f₀‖ ^ 2 ∧
  Real.exp (2 * ∫ t in Ioo 0 T, A.gardingCoeff t) ≤ C.growth ∧
  PhysicalForwardForms (K := K) (T := T) hs hγ C.rate f R M A

set_option maxHeartbeats 850000 in
/-- (b) The concrete forward record for each local trajectory, with uniform constants. -/
def FrameworkForwardRecord (K : CollisionKernel 3) {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (C : FrameworkProfileConstants) : Prop :=
  ∀ {T δ : ℝ} {f₀ : J[m₀, k]} {f : ℝ → J[m₀, k]},
    0 < T → 0 < δ → δ ≤ C.radius → f₀.HasZeroHydroMoments →
    IsLocalSolution K s γ T δ f₀ f →
    ∃ (A : ForwardEvolutionData s γ k m₀) (u₀ : H[m₀, k]),
      PhysicalForwardRecord (K := K) (T := T) hs hγ C f f₀ C.cutoffRadius C.cutoffStrength A u₀

set_option maxHeartbeats 750000 in
/-- Agreement of the forward source and the physical mixed collision on smooth tests. -/
def ForwardMixedForceAgreement {K : CollisionKernel 3} {s γ k T : ℝ} {m₀ : ℝ≥0}
    (A : ForwardEvolutionData s γ k m₀) (f q : ℝ → J[m₀, k])
    (F : ℝ → StrongDual ℝ W[s, γ, m₀, k]) : Prop :=
  ∀ᵐ t ∂ν[T], ∀ v (D : Finset (Fin 3 → ℤ)) (ψ : (Fin 3 → ℤ) → 𝓢(Vel 3, ℂ)),
          HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).val ψ →
          (∀ n ∉ D, ψ n = 0) →
          F t (A.incVW v) = (∑ n ∈ D, collisionMoment K n
            (weightedAdjointModeTest m₀ k n (ψ n)) (f t).perturbation (q t).perturbation).re

set_option maxHeartbeats 950000 in
/-- (a) The physical mixed force for the Gaussian summand. The Gaussian comparison and
(E2) travel with the summand so that the force estimate uses its actual profiles. -/
def FrameworkMixedSource (K : CollisionKernel 3) {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (C : FrameworkProfileConstants) : Prop :=
  ∀ {T δ : ℝ} {f₀ : J[m₀, k]} {f : ℝ → J[m₀, k]},
    0 < T → 0 < δ → δ ≤ C.radius → f₀.HasZeroHydroMoments →
    IsLocalSolution K s γ T δ f₀ f →
    ∀ (A : ForwardEvolutionData s γ k m₀) (u₀ : H[m₀, k]),
      PhysicalForwardRecord (K := K) (T := T) hs hγ C f f₀ C.cutoffRadius C.cutoffStrength A u₀ →
      ∃ (q : ℝ → J[m₀, k]) (F : ℝ → StrongDual ℝ W[s, γ, m₀, k]),
        let p (t : ℝ) := f t - q t
        PolynomialWeakEquation K T C.cutoffRadius C.cutoffStrength f p q f₀ ∧
        (∀ᵐ t ∂ν[T], (q t).IsReal) ∧ (∃ A, HasVelocityDissipation s γ T q A) ∧
        MemLp F 2 ν[T] ∧ WeightedProfileMemLp A.μ C.rate F ∧
        ForwardMixedForceAgreement (K := K) (T := T) A f q F ∧
        (∀ S ≥ 0, (∀ᵐ t ∂ν[T], ‖p t‖ ≤ Real.exp (-C.rate * t) * S) →
          ∀ᵐ t ∂ν[T], ‖q t‖ ≤ C.gaussianSup * (Real.exp (-C.rate * t) * S)) ∧
        ∀ u : ℝ → W[s, γ, m₀, k],
          ForwardPhysicalLift hs hγ T u p →
          WeightedProfileMemLp ν[T] C.rate u →
          ∃ G, G ≤ C.gaussianEnergy * forwardProfileDissipation T C.rate u ∧
            (∀ B > C.gaussianDissipation * G, HasVelocityDissipation s γ T q B) ∧
            ∀ E, WeightedProfileBound T C.rate E p →
              C.pivot * (forwardProfileDissipation T C.rate F / C.coercivity * C.growth) ≤
                C.small * (G + E)

set_option maxHeartbeats 950000 in
/-- The physical difference as a solution in the forward framework. -/
def IdentifiedForwardProfile {s γ k T : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (rate : ℝ)
    (A : ForwardEvolutionData s γ k m₀) (u₀ : H[m₀, k])
    (p : ℝ → J[m₀, k]) (F : ℝ → StrongDual ℝ W[s, γ, m₀, k]) : Prop :=
  ∃ (w : ℝ) (B : WeakerTriple W[s, γ, m₀, k] V₋[s, w] H₋ A.T)
    (D : Set V₋[s, w]) (u : ℝ → W[s, γ, m₀, k]),
    Dense (Submodule.span ℝ D : Set V₋[s, w]) ∧ ForwardWeakerTestRepresentation A B D ∧
    ForwardPhysicalLift hs hγ T u p ∧
    MemLp u 2 ν[T] ∧ WeightedProfileMemLp A.μ rate u ∧
    ForwardWeightedEquation A rate u₀ F u

set_option maxHeartbeats 975000 in
/-- (c) The lifted weak equation and lower test representation for the physical difference. -/
def FrameworkProfileIdentification (K : CollisionKernel 3) {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (C : FrameworkProfileConstants) : Prop :=
  ∀ {T δ : ℝ} {f₀ : J[m₀, k]} {f : ℝ → J[m₀, k]},
    0 < T → 0 < δ → δ ≤ C.radius → f₀.HasZeroHydroMoments →
    IsLocalSolution K s γ T δ f₀ f →
    ∀ (A : ForwardEvolutionData s γ k m₀) (u₀ : H[m₀, k]),
      PhysicalForwardRecord (K := K) (T := T) hs hγ C f f₀ C.cutoffRadius C.cutoffStrength A u₀ →
      ∀ (q : ℝ → J[m₀, k]) (F : ℝ → StrongDual ℝ W[s, γ, m₀, k]),
        let p (t : ℝ) := f t - q t
        PolynomialWeakEquation K T C.cutoffRadius C.cutoffStrength f p q f₀ →
        (∀ᵐ t ∂ν[T], (q t).IsReal) → (∃ A, HasVelocityDissipation s γ T q A) →
        MemLp F 2 ν[T] →
        ForwardMixedForceAgreement (K := K) (T := T) A f q F →
        IdentifiedForwardProfile (T := T) hs hγ C.rate A u₀ p F

/-- The hypotheses are required uniformly for all sufficiently large polynomial weights. -/
def AllLargeWeights (P : ℝ → Prop) : Prop := ∃ k₀ : ℝ, ∀ k ≥ k₀, P k

end KineticTheory.Boltzmann.AMSY
