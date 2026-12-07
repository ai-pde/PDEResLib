import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.CollisionPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.Transport
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.SeparatedTimeTests
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.SeparatedTests
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalPolynomialWeakForm

/-! # Physical separated tests for the forward weak equation -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal SchwartzMap InnerProductSpace RealInnerProductSpace
  PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)
/-- The weighted jet space `WeightedJet 0 m k`. -/
local notation "J[" m "," k "]" => WeightedJet 0 m k

set_option maxHeartbeats 890000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The real component of a physical (S1) test has all integrability required
by the time-tested framework equation. -/
theorem PolynomialWeakEquation.real_mode_test {K : CollisionKernel 3}
    {s γ k T : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) {R : ℕ} {M : ℝ}
    {g p q : ℝ → J[m₀, k]} {f₀ : J[m₀, k]}
    (hEq : PolynomialWeakEquation K T R M g p q f₀)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) (hp : MemLp p 2 (volume.restrict (Ioo 0 T)))
    (hq : MemLp q 2 (volume.restrict (Ioo 0 T)))
    (n : Modes) (φ : S) (θ : 𝓢(ℝ, ℝ)) (hθ : HasCompactSupport θ) (hSupp : tsupport θ ⊆ Iio T) :
    let m t := ((p t).moment n φ).re
    let b t := ((p t).moment n (transportTest n φ) +
      collisionMoment K n φ (g t).density (p t).perturbation).re
    let c t := (polynomialPhaseCorrection K R M n φ ((p t).component none)).re
    let f t := (collisionMoment K n φ (g t).perturbation (q t).perturbation).re
    let r t := -(deriv θ t * m t + θ t * b t) + θ t * c t
    let v t := θ t * f t
    IntegrableOn r (Ioo 0 T) ∧ IntegrableOn v (Ioo 0 T) ∧
      (∫ t in Ioo 0 T, r t) = θ 0 * (f₀.moment n φ).re + ∫ t in Ioo 0 T, v t := by
  intro m b c f r v
  let ν := volume.restrict (Ioo 0 T)
  let P := WeightedJet.component (s := 0) (m₀ := m₀) (k := k) none
  let a t := frozenPhaseTestResidual K n φ θ (fun j => P (g j)) t (P (p t)) +
    (θ t : ℂ) * polynomialPhaseCorrection K R M n φ (P (p t))
  let w t := (θ t : ℂ) * collisionMoment K n φ (g t).perturbation (q t).perturbation
  have hA : Integrable a ν := by
    obtain ⟨L, hL, hL₀⟩ := exists_polynomial_test_memLp hK hk hs hγ hγ₁ hkin hw R M n φ θ
      (WeightedJet.memLp_top_component hg)
    refine (memLp_one_iff_integrable.mp ((ContinuousLinearMap.apply ℝ ℂ).memLp_of_bilin 1
      (WeightedJet.memLp_top_component hp) hL)).congr ?_
    exact ae_of_all _ fun t => hL₀ t (P (p t))
  have hW : Integrable w ν := by
    obtain ⟨Q, hQ⟩ := exists_continuous_frozen_collisionMoment hK hk hs hγ hγ₁ hkin hw n φ
    have h := Q.memLp_of_bilin 1 (WeightedJet.memLp_top_component hg)
      (WeightedJet.memLp_top_component hq)
    have hθb : MemLp θ ⊤ ν := memLp_top_of_bound θ.continuous.aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 θ) (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ θ))
    refine ((memLp_one_iff_integrable.mp h).mul_of_top_left hθb.ofReal).congr ?_
    exact ae_of_all _ fun t => (mul_comm _ _).trans (congrArg ((θ t : ℂ) * ·)
      (hQ (P (g t)) (P (q t))).2)
  have ha (t : ℝ) : (a t).re = r t := by
    simp only [a, r, m, b, c, P, frozenPhaseTestResidual, Complex.add_re, Complex.sub_re,
      Complex.neg_re, Complex.re_ofReal_mul, neg_mul]
    change -(deriv θ t * m t) - θ t * b t + θ t * c t = r t
    dsimp only [r]
    ring
  have hv (t : ℝ) : (w t).re = v t := Complex.re_ofReal_mul _ _
  have hr : Integrable r ν := hA.re.congr (ae_of_all _ ha)
  have hq' : Integrable v ν := hW.re.congr (ae_of_all _ hv)
  refine ⟨hr, hq', ?_⟩
  have h := congrArg Complex.re (hEq n φ θ hθ hSupp)
  change (∫ t, a t ∂ν).re = (((θ 0 : ℝ) : ℂ) * f₀.moment n φ + ∫ t, w t ∂ν).re at h
  have hAr : (∫ t, a t ∂ν).re = ∫ t, (a t).re ∂ν := (integral_re hA).symm
  have hWr : (∫ t, w t ∂ν).re = ∫ t, (w t).re ∂ν := (integral_re hW).symm
  rw [Complex.add_re, Complex.re_ofReal_mul, hAr, hWr] at h
  exact (integral_congr_ae (ae_of_all _ ha)).symm.trans
    (h.trans (congrArg (_ + ·) (integral_congr_ae (ae_of_all _ hv))))

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The initial energy pivot evaluates a finite physical test even when
the datum has only the energy regularity. -/
theorem forwardDatum_inner_eq_moments {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (z : forwardEnergySubmodule 0 m₀ k) (f₀ : WeightedJet 0 m₀ k)
    (hz : z.val = weightedEnergyToRange 0 m₀ k f₀)
    (v : ForwardTrialSpace m₀ k) (D : Finset (Fin 3 → ℤ)) (ψ : (Fin 3 → ℤ) → 𝓢(Vel 3, ℂ))
    (hψ : HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).val ψ)
    (hD : ∀ n ∉ D, ψ n = 0) :
    let L := forwardDissipationToEnergy m₀ k hs hγ
    let I := forwardTrialToDissipation m₀ k hs₁ hγ₁
    ⟪z, L (I v)⟫_ℝ = ∑ n ∈ D, (f₀.moment n (weightedAdjointModeTest m₀ k n (ψ n))).re := by
  intro L I
  let i := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
  let p := (i (I v)).val
  have hTop : HasSchwartzTopCoeffs p ψ :=
    hasSchwartzTopCoeffs_inclusion hs (show k ≤ k + γ / 2 by linarith)
      (hasSchwartzTopCoeffs_inclusion hs₁ (add_le_add (le_refl k) hγ₁) hψ)
  calc
    _ = ⟪L (I v), z⟫_ℝ := real_inner_comm _ _
    _ = ⟪weightedEnergyToRange 0 m₀ k p, z.val⟫_ℝ := rfl
    _ = ⟪weightedEnergyToRange 0 m₀ k p, weightedEnergyToRange 0 m₀ k f₀⟫_ℝ :=
      congrArg (inner ℝ (weightedEnergyToRange 0 m₀ k p)) hz
    _ = _ := weightedEnergyToRange_inner_eq_moments D p f₀ ψ hTop hD

section

variable {V W H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Turning each finite mode test into the conjugated weak identity gives a
framework solution by density in the trial space. -/
theorem forward_weighted_weakSolution_of_modes (P : LinearEvolutionData V W H)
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
    let U t := Real.exp (rate * t) • u t
    let Q t := Real.exp (rate * t) • F t
    MemLp U 2 P.μ → MemLp Q 2 P.μ → P.IsWeakSolution z Q U := by
  intro U Q hU hQ
  exact forward_isWeakSolution_of_separated_tests P z hU hQ x hx
    (fun j => forward_weighted_time_test_of_modes P z (x j) F u rate
      (A j) (m j) (b j) (c j) (f j) (d j) (hMass j) (hDatum j) (hRhs j) (hTests j) hU hQ)

end

/-- The real weighted jet space `WeightedJet.realSubmodule s m (k + γ / 2)`. -/
local notation "W[" s "," γ "," m "," k "]" => WeightedJet.realSubmodule s m (k + γ / 2)

/-- Assume `A = ∑ n ∈ D, t n`, `B = ∑ n ∈ D, (c n + m n)`, `C = M * (∑ n ∈ D, z n) - rate * (∑ n ∈
D, f n)`, and `E = ∑ n ∈ D, f n`. Then `A - (-B + C)` equals `(∑ n ∈ D, (t n + c n - (M * z n - m
n))) + rate * E`. -/
private theorem forward_rhs_sum {ι : Type*} (D : Finset ι) (t c m z f : ι → ℝ)
    (M rate : ℝ) (A B C E : ℝ)
    (hA : A = ∑ n ∈ D, t n) (hB : B = ∑ n ∈ D, (c n + m n))
    (hC : C = M * (∑ n ∈ D, z n) - rate * (∑ n ∈ D, f n))
    (hE : E = ∑ n ∈ D, f n) :
    A - (-B + C) = (∑ n ∈ D, (t n + c n - (M * z n - m n))) + rate * E := by
  rw [hA, hB, hC, hE]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  ring

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The polynomial correction equals the localization moment minus the collision moment against
the Maxwellian. -/
private theorem polynomial_correction_eq_cutoff_moment {K : CollisionKernel 3}
    {m₀ : ℝ≥0} {k M : ℝ} (R : ℕ) (hk : 0 ≤ k - 2 * m₀)
    (f : WeightedJet 0 m₀ k) (n : Modes) (φ : S) :
    let z := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk f)
    (polynomialPhaseCorrection K R M n φ (f.component none)).re =
      M * (z.moment n φ).re -
        (collisionMoment K n φ f.perturbation (fun _ => stdMaxwellian 3)).re := by
  intro z
  have hCut := congrArg (phaseMomentCLM (derivativeWeight m₀ k none) n φ)
    (gaussianSpatialEmbedding_cutoff_component R hk f none)
  have hZ : z.moment n φ =
      phaseMomentCLM (derivativeWeight m₀ k none) n φ
        ((weightedVelocityCutoff R (derivativeWeight m₀ k none)).compLpL 2
          (volume : Measure Position) (f.component none)) := hCut
  unfold polynomialPhaseCorrection WeightedJet.perturbation
  rw [Complex.sub_re, Complex.re_ofReal_mul, hZ]

/-- Assume `A = ∑ n ∈ D, t n`, `B = ∑ n ∈ D, (c n + m n)`, `C = M * (∑ n ∈ D, z n) - rate * (∑ n ∈
D, f n)`, `E = ∑ n ∈ D, f n`, and `∀ n ∈ D, q n = M * z n - m n`. Then `A - (-B + C)` equals `(∑ n
∈ D, (t n + c n - q n)) + rate * E`. -/
private theorem forward_rhs_sum_of_correction {ι : Type*} (D : Finset ι)
    (t c m z f q : ι → ℝ) (M rate : ℝ) (A B C E : ℝ)
    (hA : A = ∑ n ∈ D, t n) (hB : B = ∑ n ∈ D, (c n + m n))
    (hC : C = M * (∑ n ∈ D, z n) - rate * (∑ n ∈ D, f n))
    (hE : E = ∑ n ∈ D, f n)
    (hq : ∀ n ∈ D, q n = M * z n - m n) :
    A - (-B + C) = (∑ n ∈ D, (t n + c n - q n)) + rate * E := by
  refine (forward_rhs_sum D t c m z f M rate A B C E hA hB hC hE).trans ?_
  exact congrArg (· + rate * E) (Finset.sum_congr rfl fun n hn =>
    congrArg (t n + c n - ·) (hq n hn).symm)

set_option maxHeartbeats 990000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The unforced forward framework right-hand side has the physical transport,
collision and localization moments of (S1), plus the time-weight shift. -/
theorem forward_physical_rhs_eq_moments {K : CollisionKernel 3}
    {s γ k M rate : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (hm : 1 ≤ 2 * (m₀ : ℝ)) (R : ℕ) (hk : 0 ≤ k - 2 * m₀)
    (Q : ForwardPolynomialCollision K s γ k m₀ hs hγ)
    (g u : W[s, γ, m₀, k]) (v : ForwardTrialSpace m₀ k)
    (D : Finset Modes) (ψ : Modes → S)
    (hψ : HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).val ψ)
    (hD : ∀ n ∉ D, ψ n = 0) :
    let L := forwardDissipationToEnergy m₀ k hs hγ
    let I := forwardTrialToDissipation m₀ k hs₁ hγ₁
    let P := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
    let f := (P u).val
    let p := (P g).val
    let φ n := weightedAdjointModeTest m₀ k n (ψ n)
    forwardTransportForm hm v (L u) -
        (-(Q.background g u v + Q.maxwellian u v) +
          forwardLocalizedForm hs hs₁ hγ hγ₁ R hk M rate u v) =
      (∑ n ∈ D, ((f.moment n (transportTest n (φ n)) +
        collisionMoment K n (φ n) p.density f.perturbation).re -
          (polynomialPhaseCorrection K R M n (φ n) (f.component none)).re)) +
        rate * ⟪L u, L (I v)⟫_ℝ := by
  intro L I P f p φ
  let z := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk f)
  let ht := @forwardTransportForm_eq_moments s γ k m₀ hm hs hγ u v D ψ hψ hD
  let hQ := Q.eq_moments g u v D ψ hψ hD
  let hLoc := @forwardLocalizedForm_eq_moments s γ k m₀ hs hs₁ hγ hγ₁ R hk M rate
    u v D ψ hψ hD
  let hE := @forwardEnergy_inner_eq_moments s γ k m₀ hs hs₁ hγ hγ₁ u v D ψ hψ hD
  have hQ' : Q.background g u v + Q.maxwellian u v =
      ∑ n ∈ D, ((collisionMoment K n (φ n) p.density f.perturbation).re +
        (collisionMoment K n (φ n) f.perturbation (fun _ => stdMaxwellian 3)).re) :=
    hQ.trans (Finset.sum_congr rfl fun _ _ => Complex.add_re _ _)
  let correction n := (polynomialPhaseCorrection K R M n (φ n) (f.component none)).re
  let cutoff n := (z.moment n (φ n)).re
  let source n := (collisionMoment K n (φ n) f.perturbation (fun _ => stdMaxwellian 3)).re
  let hCorrection := @polynomial_correction_eq_cutoff_moment K m₀ k M R hk f
  have hc (n : Modes) (_ : n ∈ D) : correction n = M * cutoff n - source n :=
    hCorrection n (φ n)
  simpa only [Complex.add_re] using
    (forward_rhs_sum_of_correction D _ _ source cutoff _ correction M rate _ _ _ _
      ht hQ' hLoc hE hc)

end KineticTheory.Boltzmann.AMSY
