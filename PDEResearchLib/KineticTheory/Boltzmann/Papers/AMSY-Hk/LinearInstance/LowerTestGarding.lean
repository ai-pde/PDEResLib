import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.CollisionPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointCollisionEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointResidualSum
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.SeparatedTests
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.LowerTestLift

/-! # Agreement of the Gårding forms on the lifted lower-weight test -/

open MeasureTheory PDEResLib
open scoped NNReal SchwartzMap InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Represent both physical collision tests by one complex-linear moment family. -/
private theorem exists_polynomialCollisionOnTest {K : CollisionKernel 3} {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (g f : WeightedJet 0 m₀ k) :
    ∃ L : (Fin 3 → ℤ) → S →ₗ[ℂ] ℂ, ∀ n φ,
      L n φ = collisionMoment K n φ g.density f.perturbation +
        collisionMoment K n φ f.perturbation (fun _ => stdMaxwellian 3) := by
  let G := g.component none + maxwellianPhase (derivativeWeight m₀ k none)
  let F := f.component none
  let M := maxwellianPhase (derivativeWeight m₀ k none)
  let Q (n : Fin 3 → ℤ) := collisionMomentPhaseTestₗ hK hk hs hγ hγ₁ hkin hw n
  refine ⟨fun n => Q n G F + Q n F M, fun n φ => ?_⟩
  change Q n G F φ + Q n F M φ = _
  have hG := adjointCollisionMoment_eq_of_density hK hk hkin hs hγ hγ₁ hw g f n φ
  have hM := collisionMoment_eq_Maxwellian_of_phase hK hk hs hγ hγ₁ hkin hw F n φ
  exact congrArg₂ (· + ·) hG hM

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The common test lift preserves the sum of the collision and cutoff moments. -/
private theorem polynomialGarding_moment_eq_of_lift {K : CollisionKernel 3}
    {s γ k w M : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (g p z : WeightedJet 0 m₀ k)
    (hz : z.IsReal)
    (n : Fin 3 → ℤ) (c : ℂ) (φ : 𝓢(Vel 3, ℝ))
    (D : Finset (Fin 3 → ℤ)) (ψ : (Fin 3 → ℤ) → S)
    (hM : ∀ L : (Fin 3 → ℤ) → S →ₗ[ℂ] ℂ,
      (∀ j ζ, L (-j) (SchwartzMap.conjCLM ζ) = star (L j ζ)) →
      (∑ j ∈ D, L j (weightedAdjointModeTest m₀ k j (ψ j))).re =
      (star c * L n ((weightedSchwartzCLM w (weightedSchwartzCLM w φ)).postcompCLM
        Complex.ofRealCLM)).re) :
    let χ := (weightedSchwartzCLM w (weightedSchwartzCLM w φ)).postcompCLM Complex.ofRealCLM
    let Cr := fun j ξ => collisionMoment K j ξ g.density p.perturbation +
      collisionMoment K j ξ p.perturbation (fun _ => stdMaxwellian 3)
    M * (∑ j ∈ D, (z.moment j (weightedAdjointModeTest m₀ k j (ψ j))).re) -
        (∑ j ∈ D, (Cr j (weightedAdjointModeTest m₀ k j (ψ j))).re) =
      (star c * ((M : ℂ) * z.moment n χ - Cr n χ)).re := by
  intro χ Cr
  obtain ⟨C, hC⟩ := @exists_polynomialCollisionOnTest K s γ k B m₀
    hK hk hs hγ hγ₁ hkin hw g p
  let A (j : Fin 3 → ℤ) := (M : ℂ) • (separatedMomentOnTest z j).toLinearMap - C j
  have hA (j : Fin 3 → ℤ) (ξ : S) : A j ξ = (M : ℂ) * z.moment j ξ - Cr j ξ := by
    change (M : ℂ) * z.moment j ξ - C j ξ = _
    rw [hC]
  have hconj (j : Fin 3 → ℤ) (ξ : S) :
      A (-j) (SchwartzMap.conjCLM ξ) = star (A j ξ) := by
    simp only [hA, Cr, WeightedJet.moment_neg_conj hz, collisionMoment_neg_conj,
      Complex.star_def, map_sub, map_mul, map_add, Complex.conj_ofReal]
  have hl := hM A hconj
  simpa only [hA, Complex.re_sum, Complex.sub_re, Complex.re_ofReal_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum] using hl

/-- Assume `U = X`, `V = Y - rate * Z`, `E = Z`, and `Y - X = L`. Then `-U + V` equals `L - rate *
E`. -/
private theorem pair_garding_from_moments {U V L X Y Z E rate : ℝ}
    (hu : U = X) (hv : V = Y - rate * Z) (hE : E = Z) (hL : Y - X = L) :
    -U + V = L - rate * E := by
  rw [hu, hv, hE, ← hL]
  ring

set_option maxHeartbeats 990000 in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
/-- The lifted lower test matches both collision terms and the cutoff.
The exponential shift is paired through the forward pivot. -/
theorem forwardGarding_eq_lower_of_lift {K : CollisionKernel 3}
    {s γ k w M rate : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hKmeas : Measurable K.kin)
    (hs : 0 ≤ s) (hs₁ : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hγ₀ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw₀ : 9 / 2 < w)
    (Q : ForwardPolynomialCollision K s γ k m₀ hs hγ)
    (Q₀ : RealWeightedCollisionForm K s γ w)
    (hd : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (hw : w ≤ derivativeWeight m₀ k none) (hk : 0 ≤ k - 2 * m₀)
    (R : ℕ) (g u : WeightedJet.realSubmodule s m₀ (k + γ / 2))
    (n : Fin 3 → ℤ) (c : ℂ) (φ : 𝓢(Vel 3, ℝ))
    (v : ForwardTrialSpace m₀ k) (D : Finset (Fin 3 → ℤ)) (ψ : (Fin 3 → ℤ) → S)
    (hψ : HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).val ψ) (hD : ∀ j ∉ D, ψ j = 0)
    (hM : ∀ L : (Fin 3 → ℤ) → S →ₗ[ℂ] ℂ,
      (∀ j z, L (-j) (SchwartzMap.conjCLM z) = star (L j z)) →
      (∑ j ∈ D, L j (weightedAdjointModeTest m₀ k j (ψ j))).re =
      (star c * L n ((weightedSchwartzCLM w (weightedSchwartzCLM w φ)).postcompCLM
        Complex.ofRealCLM)).re) :
    let E := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
    let L := forwardDissipationToEnergy m₀ k hs hγ
    let I := forwardTrialToDissipation m₀ k hs₁.le hγ₀
    (-(Q.background g u v + Q.maxwellian u v)) +
        forwardLocalizedForm hs hs₁.le hγ hγ₀ R hk M rate u v =
      forwardLowerCollision hs hγ Q₀ hd he hw hk R M (E g).val u
        (phaseEnergyTest s (w + γ / 2) n c φ) - rate * inner ℝ (L u) (L (I v)) := by
  intro E L I
  let p := (E u).val
  let z := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk p)
  let heq := @polynomialGarding_moment_eq_of_lift K s γ k w M B m₀
    hK hKmeas hs₁ hγ hγ₁ hkin
  let momentEq := heq (lt_of_lt_of_le hw₀ hw) (E g).val p z
  have hl := momentEq (gaussianEmbeddedCutoff_isReal R hk (E u).property) n c φ D ψ hM
  let collisionEq := Q.eq_moments g u v D ψ
  have hf := collisionEq hψ hD
  let pivotEq := @forwardEnergy_inner_eq_moments s γ k m₀ hs hs₁.le hγ hγ₀
  have hp := pivotEq u v D ψ hψ hD
  let localizedEq := @forwardLocalizedForm_eq_moments s γ k m₀ hs hs₁.le hγ hγ₀
    R hk M rate
  have hχ := localizedEq u v D ψ hψ hD
  have hq := forwardLowerCollision_eq_physical_moment hK hKmeas hs hs₁ hγ hγ₁ hkin hw₀
    Q₀ hd he hw hk R (E g).val (E g).property u n c φ (M := M)
  exact pair_garding_from_moments hf hχ hp (hl.trans hq.symm)

set_option maxHeartbeats 980000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- One forward test gives the pivot, transport and shifted Gårding agreements
for an arbitrary lower separated test and every value of the background. -/
theorem exists_forward_test_lift_agreements {K : CollisionKernel 3}
    {s γ k w M rate : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hKmeas : Measurable K.kin)
    (hs : 0 ≤ s) (hs₁ : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hγ₀ : γ / 2 ≤ 3 * (m₀ : ℝ)) (hm : 1 ≤ 2 * (m₀ : ℝ))
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw₀ : 9 / 2 < w)
    (Q : ForwardPolynomialCollision K s γ k m₀ hs hγ)
    (Q₀ : RealWeightedCollisionForm K s γ w)
    (hd : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (hw : w ≤ derivativeWeight m₀ k none) (hk : 0 ≤ k - 2 * m₀)
    (htr : ∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k (some (.inl i)))
    (R : ℕ) (n : Fin 3 → ℤ) (c : ℂ) (φ : 𝓢(Vel 3, ℝ)) :
    let E := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
    let L := forwardDissipationToEnergy m₀ k hs hγ
    let I := forwardTrialToDissipation m₀ k hs₁.le hγ₀
    let hwr : w ≤ w + γ / 2 := by linarith
    let hr : w + γ / 2 ≤ derivativeWeight m₀ (k + γ / 2) none :=
      (show w + γ / 2 ≤ w + γ / 2 + 2 * s by linarith).trans he
    let H := phaseSignGelfandBetween (volume : Measure Position) hs hwr
    let v₀ := phaseEnergyTest s (w + γ / 2) n c φ
    ∃ v : ForwardTrialSpace m₀ k,
      (∀ u, ⟪L u, L (I v)⟫_ℝ = ⟪H.ι (forwardLowerInclusion hr u), H.ι v₀⟫_ℝ) ∧
      (∀ u, forwardTransportForm hm v (L u) = forwardLowerSkew hs hγ htr v₀ u) ∧
      ∀ g u, -(Q.background g u v + Q.maxwellian u v) +
          forwardLocalizedForm hs hs₁.le hγ hγ₀ R hk M rate u v =
        forwardLowerCollision hs hγ Q₀ hd he hw hk R M (E g).val u v₀ -
          rate * ⟪H.ι (forwardLowerInclusion hr u), H.ι v₀⟫_ℝ := by
  intro E L I hwr hr H v₀
  let lift := exists_lowerTest_lift_for_moments m₀ k w
  let liftTest := lift n c φ
  obtain ⟨v, D, ψ, hψ, hD, hM⟩ := liftTest
  let pivot := @forwardEnergy_inner_eq_lowerPivot_of_lift s γ k w (w + γ / 2) m₀
    hs hs₁.le hγ hγ₀ hwr hw hr n c φ v D ψ
  let hPivot := pivot hψ hD hM
  let transport := @forwardTransportForm_eq_lowerSkew_of_lift s γ k w m₀
    hm hs hγ htr n c φ v D ψ
  let hTransport := transport hψ hD hM
  let garding := @forwardGarding_eq_lower_of_lift K s γ k w M rate B m₀
    hK hKmeas hs hs₁ hγ hγ₁ hγ₀ hkin hw₀ Q Q₀ hd he hw hk R
  refine ⟨v, hPivot, hTransport, fun g u => ?_⟩
  let hGarding := garding g u n c φ v D ψ hψ hD hM
  exact hGarding.trans (congrArg (fun x => _ - rate * x) (hPivot u))

end KineticTheory.Boltzmann.AMSY
