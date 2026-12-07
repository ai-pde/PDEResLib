import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.ForwardPhysicalTests
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.ForwardTrialSequence
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.ProfileHypotheses

/-! # Upgrading the polynomial weak equation to the forward framework -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal SchwartzMap InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped ProjectedSpace ForwardFormInstances ForwardProfileInstances

/-- The real weighted jet space `WeightedJet.realSubmodule s m (k + γ / 2)`. -/
local notation "W[" s "," γ "," m "," k "]" => WeightedJet.realSubmodule s m (k + γ / 2)
/-- The forward trial space `ForwardTrialSpace m k`. -/
local notation "V[" m "," k "]" => ForwardTrialSpace m k
/-- The forward energy subspace `forwardEnergySubmodule 0 m k`. -/
local notation "H[" m "," k "]" => forwardEnergySubmodule 0 m k
/-- The weighted jet space `WeightedJet 0 m k`. -/
local notation "J[" m "," k "]" => WeightedJet 0 m k
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)

attribute [local instance 4000] WeightedJet.realSubmoduleInnerProductSpace
  WeightedJet.realSubmoduleCompleteSpace

section

variable {V W H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Turning each finite mode test into the conjugated weak identity gives a
framework solution by density in the trial space. -/
private theorem forward_weighted_equation_of_modes (P : LinearEvolutionData V W H)
    (z : H) (F : ℝ → StrongDual ℝ W) (u : ℝ → W) (rate : ℝ)
    (x : ℕ → V) (hx : DenseRange x) {ι : Type*}
    (A : ℕ → Finset ι) (m b c f : ℕ → ℝ → ι → ℝ) (d : ℕ → ι → ℝ)
    (hMass : ∀ j, ∀ᵐ t ∂P.μ, (∑ n ∈ A j, m j t n) = ⟪P.incWH (u t), P.ι (x j)⟫_ℝ)
    (hDatum : ∀ j, (∑ n ∈ A j, d j n) = ⟪z, P.ι (x j)⟫_ℝ)
    (hRhs : ∀ j, ∀ᵐ t ∂P.μ, forwardWeakRhs P F u t (x j) =
      (∑ n ∈ A j, (b j t n - c j t n + f j t n)) + rate * ⟪P.incWH (u t), P.ι (x j)⟫_ℝ)
    (hTests : ∀ j, ∀ n ∈ A j, ∀ (θ : 𝓢(ℝ, ℝ)), HasCompactSupport θ →
      tsupport θ ⊆ Iio P.T →
      let r t := -(deriv θ t * m j t n + θ t * b j t n) + θ t * c j t n
      let q t := θ t * f j t n
      IntegrableOn r (Ioo 0 P.T) ∧ IntegrableOn q (Ioo 0 P.T) ∧
        (∫ t in Ioo 0 P.T, r t) = θ 0 * d j n + ∫ t in Ioo 0 P.T, q t) :
    WeightedProfileMemLp P.μ rate u → WeightedProfileMemLp P.μ rate F →
    ForwardWeightedEquation P rate z F u := by
  intro hU hQ
  exact forward_weighted_weakSolution_of_modes P z F u rate x hx A m b c f d
    hMass hDatum hRhs hTests hU hQ

end

set_option maxHeartbeats 970000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The physical polynomial weak equation upgrades to the framework once the
moment representations hold on the Fourier–Schwartz trial core. -/
theorem forwardWeightedEquation_of_polynomial_modes {K : CollisionKernel 3}
    {s γ k M rate : ℝ} {B m₀ : ℝ≥0} (R : ℕ)
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none)
    (P : ForwardEvolutionData s γ k m₀) (z : H[m₀, k])
    (F : ℝ → StrongDual ℝ W[s, γ, m₀, k]) (u : ℝ → W[s, γ, m₀, k])
    (g p q : ℝ → J[m₀, k]) (f₀ : J[m₀, k])
    (hEq : PolynomialWeakEquation K P.T R M g p q f₀)
    (hg : MemLp g 2 P.μ) (hp : MemLp p 2 P.μ) (hq : MemLp q 2 P.μ)
    (hU : WeightedProfileMemLp P.μ rate u) (hF : WeightedProfileMemLp P.μ rate F) :
    let mass t n φ := ((p t).moment n φ).re
    let applyForm t n φ := ((p t).moment n (transportTest n φ) +
      collisionMoment K n φ (g t).density (p t).perturbation).re
    let correction t n φ := (polynomialPhaseCorrection K R M n φ ((p t).component none)).re
    let source t n φ := (collisionMoment K n φ (g t).perturbation (q t).perturbation).re
    let initial n φ := (f₀.moment n φ).re
    (∀ (v : V[m₀, k]) (D : Finset Modes) (ψ : Modes → S),
      HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).val ψ →
      (∀ n ∉ D, ψ n = 0) →
      let φ n := weightedAdjointModeTest m₀ k n (ψ n)
      (∀ᵐ t ∂P.μ, (∑ n ∈ D, mass t n (φ n)) = ⟪P.incWH (u t), P.ι v⟫_ℝ) ∧
      (∑ n ∈ D, initial n (φ n)) = ⟪z, P.ι v⟫_ℝ ∧
      ∀ᵐ t ∂P.μ, forwardWeakRhs P F u t v =
        (∑ n ∈ D, (applyForm t n (φ n) - correction t n (φ n) + source t n (φ n))) +
          rate * ⟪P.incWH (u t), P.ι v⟫_ℝ) →
    ForwardWeightedEquation P rate z F u := by
  intro mass applyForm correction source initial hForms
  obtain ⟨x, hx, hDense⟩ := exists_dense_forward_trial_sequence m₀ k
  choose D ψ hψ hD using hDense
  let φ j n := weightedAdjointModeTest m₀ k n (ψ j n)
  let tests := @forward_weighted_equation_of_modes V[m₀, k] W[s, γ, m₀, k] H[m₀, k]
    (forwardTrialNorm m₀ k) (forwardTrialInner m₀ k) inferInstance
    (ProjectedSpace.instProjectedRealNorm s m₀ (k + γ / 2))
    (WeightedJet.realSubmoduleInnerProductSpace s m₀ (k + γ / 2)) inferInstance
    (forwardEnergySubmoduleNorm 0 m₀ k) (forwardEnergySubmoduleInner 0 m₀ k) inferInstance
    P z F u rate x hx Modes D
  let chosen := tests (fun j t n => mass t n (φ j n)) (fun j t n => applyForm t n (φ j n))
    (fun j t n => correction t n (φ j n)) (fun j t n => source t n (φ j n))
    (fun j n => initial n (φ j n))
  let agree j := hForms (x j) (D j) (ψ j) (hψ j) (hD j)
  let physical := chosen (fun j => (agree j).1) (fun j => (agree j).2.1) (fun j => (agree j).2.2)
  let timeTests := @PolynomialWeakEquation.real_mode_test K s γ k P.T B m₀ hK hk hs
    hγ hγ₁ hkin hw R M g p q f₀ hEq hg hp hq
  let passed := physical (fun j n _ θ hθ hSupp => timeTests n (φ j n) θ hθ hSupp)
  let solutionMem := passed hU
  let solution := solutionMem hF
  exact solution

set_option maxHeartbeats 970000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The forward physical mass and datum agree with the pivot on every finite trial test. -/
theorem forward_record_pivot_agrees {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (P : ForwardEvolutionData s γ k m₀) (z : H[m₀, k])
    (u : ℝ → W[s, γ, m₀, k]) (p : ℝ → J[m₀, k]) (f₀ : J[m₀, k])
    (hI : ∀ v, P.incVW v = forwardTrialToDissipation m₀ k hs₁ hγ₁ v)
    (hL : ∀ v : W[s, γ, m₀, k], P.incWH v = forwardDissipationToEnergy m₀ k hs hγ v)
    (hz : z.val = weightedEnergyToRange 0 m₀ k f₀)
    (hp : ForwardPhysicalLift hs hγ P.T u p)
    (v : V[m₀, k]) (D : Finset Modes) (ψ : Modes → S)
    (hψ : HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).val ψ)
    (hD : ∀ n ∉ D, ψ n = 0) :
    let φ n := weightedAdjointModeTest m₀ k n (ψ n)
    (∀ᵐ t ∂P.μ, (∑ n ∈ D, ((p t).moment n (φ n)).re) = ⟪P.incWH (u t), P.ι v⟫_ℝ) ∧
    (∑ n ∈ D, (f₀.moment n (φ n)).re) = ⟪z, P.ι v⟫_ℝ := by
  intro φ
  let I := forwardTrialToDissipation m₀ k hs₁ hγ₁
  let L := forwardDissipationToEnergy m₀ k hs hγ
  have hι : P.ι v = L (I v) := (P.ι_apply v).trans
    ((congrArg (fun w => P.incWH w) (hI v)).trans (hL (I v)))
  refine ⟨?_, ?_⟩
  · let point := @forwardEnergy_inner_eq_moments s γ k m₀ hs hs₁ hγ hγ₁
    filter_upwards [hp] with t ht
    let massEq := point (u t) v D ψ hψ hD
    let left := congrArg (fun a : J[m₀, k] =>
      ∑ n ∈ D, (a.moment n (φ n)).re) ht
    exact (left.symm.trans massEq.symm).trans
      ((congrArg₂ (inner ℝ) (hL (u t)) hι).symm)
  · let datum := @forwardDatum_inner_eq_moments s γ k m₀ hs hs₁ hγ hγ₁
    have he := datum z f₀ hz v D ψ hψ hD
    exact he.symm.trans (congrArg (inner ℝ z) hι.symm)

/-- If `X = ∑ n ∈ D, f n` and `Y - Z = (∑ n ∈ D, (b n - c n)) + rate * E`, then `X + Y - Z` equals
`(∑ n ∈ D, (b n - c n + f n)) + rate * E`. -/
private theorem forward_rhs_combine {ι : Type*} (D : Finset ι) (b c f : ι → ℝ)
    {X Y Z E rate : ℝ} (hX : X = ∑ n ∈ D, f n)
    (hY : Y - Z = (∑ n ∈ D, (b n - c n)) + rate * E) :
    X + Y - Z = (∑ n ∈ D, (b n - c n + f n)) + rate * E := by
  rw [hX, Finset.sum_add_distrib]
  linarith

set_option maxHeartbeats 990000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The forward record's right-hand side equals the (S1) moments on a finite test. -/
theorem forward_record_rhs_agrees {K : CollisionKernel 3} {s γ k rate M : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (hm : 1 ≤ 2 * (m₀ : ℝ)) (hk : 0 ≤ k - 2 * m₀) (R : ℕ)
    (P : ForwardEvolutionData s γ k m₀) (Q : ForwardPolynomialCollision K s γ k m₀ hs hγ)
    (F : ℝ → StrongDual ℝ W[s, γ, m₀, k]) (G u : ℝ → W[s, γ, m₀, k])
    (g p q : ℝ → J[m₀, k])
    (hI : ∀ v, P.incVW v = forwardTrialToDissipation m₀ k hs₁ hγ₁ v)
    (hL : ∀ v : W[s, γ, m₀, k], P.incWH v = forwardDissipationToEnergy m₀ k hs hγ v)
    (hS : ∀ v z, P.skewForm v z = forwardTransportForm (k := k) hm v z)
    (hG : ∀ᵐ t ∂P.μ, ∀ p v, P.gardingForm t p v =
      -(Q.background (G t) p v + Q.maxwellian p v) +
        forwardLocalizedForm hs hs₁ hγ hγ₁ R hk M rate p v)
    (hg : ForwardPhysicalLift hs hγ P.T G g)
    (hp : ForwardPhysicalLift hs hγ P.T u p)
    (hF : ForwardMixedForceAgreement (K := K) (T := P.T) P g q F)
    (v : V[m₀, k]) (D : Finset Modes) (ψ : Modes → S)
    (hψ : HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).val ψ)
    (hD : ∀ n ∉ D, ψ n = 0) :
    let φ n := weightedAdjointModeTest m₀ k n (ψ n)
    let mass t n := ((p t).moment n (φ n)).re
    let applyForm t n := ((p t).moment n (transportTest n (φ n)) +
      collisionMoment K n (φ n) (g t).density (p t).perturbation).re
    let correction t n := (polynomialPhaseCorrection K R M n (φ n) ((p t).component none)).re
    let source t n := (collisionMoment K n (φ n) (g t).perturbation (q t).perturbation).re
    ∀ᵐ t ∂P.μ, forwardWeakRhs P F u t v =
      (∑ n ∈ D, (applyForm t n - correction t n + source t n)) +
        rate * ⟪P.incWH (u t), P.ι v⟫_ℝ := by
  intro φ mass applyForm correction source
  let I := forwardTrialToDissipation m₀ k hs₁ hγ₁
  let L := forwardDissipationToEnergy m₀ k hs hγ
  have hι : P.ι v = L (I v) := (P.ι_apply v).trans
    ((congrArg (fun w => P.incWH w) (hI v)).trans (hL (I v)))
  let hPhysical := @forward_physical_rhs_eq_moments K s γ k M rate m₀
    hs hs₁ hγ hγ₁ hm R hk Q
  have hSource₀ : ∀ᵐ t ∂P.μ, F t (P.incVW v) = ∑ n ∈ D, source t n := by
    filter_upwards [hF] with t ht
    have he := ht v D ψ hψ hD
    simpa only [source, Complex.re_sum] using he
  filter_upwards [hG, hg, hp, hSource₀] with t htG htBg htLift hSource
  have hSkew := (hS v (P.incWH (u t))).trans (congrArg (forwardTransportForm hm v) (hL (u t)))
  have hGarding := htG (u t) v
  let value := hPhysical (G t) (u t) v D ψ hψ hD
  have hPair := congrArg₂ (inner ℝ) (hL (u t)) hι
  have heq := (congrArg₂ (· - ·) hSkew hGarding).trans value
  let body (g p : J[m₀, k]) := ∑ n ∈ D,
    ((p.moment n (transportTest n (φ n)) +
       collisionMoment K n (φ n) g.density p.perturbation).re -
      (polynomialPhaseCorrection K R M n (φ n) (p.component none)).re)
  let hBody := congrArg₂ body htBg htLift
  let hPhysicalValue := congrArg₂ (fun x y : ℝ => x + rate * y) hBody hPair.symm
  let paired := heq.trans hPhysicalValue
  exact forward_rhs_combine D (applyForm t) (correction t) (source t) hSource paired

set_option maxHeartbeats 990000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- A physical polynomial weak solution with its real lift satisfies the
forward framework's exponentially conjugated equation on the same horizon. -/
theorem forwardWeightedEquation_of_physical_record {K : CollisionKernel 3}
    {s γ k M : ℝ} {B m₀ : ℝ≥0} (R : ℕ)
    (hK : NonCutoff.HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (C : FrameworkProfileConstants) (P : ForwardEvolutionData s γ k m₀) (z : H[m₀, k])
    (F : ℝ → StrongDual ℝ W[s, γ, m₀, k]) (u : ℝ → W[s, γ, m₀, k])
    (g p q : ℝ → J[m₀, k]) (f₀ : J[m₀, k])
    (hRecord : PhysicalForwardRecord (K := K) (T := P.T) hs₀ hγ C g f₀ R M P z)
    (hEq : PolynomialWeakEquation K P.T R M g p q f₀)
    (hg : MemLp g 2 P.μ) (hp : MemLp p 2 P.μ) (hq : MemLp q 2 P.μ)
    (hLift : ForwardPhysicalLift hs₀ hγ P.T u p)
    (hPhys : ForwardMixedForceAgreement (K := K) (T := P.T) P g q F)
    (hU : WeightedProfileMemLp P.μ C.rate u) (hF : WeightedProfileMemLp P.μ C.rate F) :
    ForwardWeightedEquation P C.rate z F u := by
  obtain ⟨_, _, _, hL, hz, _, _, _, hForms⟩ := hRecord
  obtain ⟨hs₁, hγ₀, hm, hk₀, Q, G, hBg, hI, hS, hG⟩ := hForms
  let eval := @forwardWeightedEquation_of_polynomial_modes K s γ k M C.rate B m₀ R
    hK hk hs hγ hγ₁ hkin hw P z F u g p q f₀
  let solve := eval hEq hg hp hq hU hF
  refine solve ?_
  intro v D ψ hψ hD
  let pivots := @forward_record_pivot_agrees s γ k m₀ hs₀ hs₁ hγ hγ₀ P z u p f₀
  let valid := pivots hI hL hz hLift
  let moment := valid v D ψ hψ hD
  let rhs := @forward_record_rhs_agrees K s γ k C.rate M m₀ hs₀ hs₁ hγ hγ₀ hm hk₀ R
    P Q F G u g p q
  let hTime := rhs hI hL hS hG hBg hLift hPhys
  exact ⟨moment.1, moment.2, hTime v D ψ hψ hD⟩

end KineticTheory.Boltzmann.AMSY
