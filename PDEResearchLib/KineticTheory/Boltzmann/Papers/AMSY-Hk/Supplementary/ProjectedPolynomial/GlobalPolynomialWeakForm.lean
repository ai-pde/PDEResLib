import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.WeakForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialViscous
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
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.ViscousExistence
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

/-! # Lower-weight tests of the polynomial splitting equation -/

open Filter MeasureTheory Set PDEResLib Topology WeakConv
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- `(polynomialPhaseCorrection K R M n φ (f.component none)).re` equals
`polynomialViscousCorrection K R M f n φ`. -/
theorem polynomialPhaseCorrection_re {K : CollisionKernel 3}
    {m₀ : ℝ≥0} {k : ℝ} (R : ℕ) (M : ℝ) (n : Modes) (φ : S)
    (f : WeightedJet 0 m₀ k) :
    (polynomialPhaseCorrection K R M n φ (f.component none)).re =
      polynomialViscousCorrection K R M f n φ := by
  simp only [polynomialViscousCorrection, polynomialPhaseCorrection, Complex.sub_re,
    Complex.re_ofReal_mul]
  rfl

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Subtract two solutions of (S1) with the same datum and forcing.
The homogeneous weak equation retains both linear velocity terms. -/
theorem PolynomialWeakEquation.sub_same_data {K : CollisionKernel 3} {s γ k T : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (R : ℕ) (M : ℝ)
    {g p p' q : ℝ → WeightedJet 0 m₀ k} {f₀ : WeightedJet 0 m₀ k}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (hp : MemLp p 2 (volume.restrict (Ioo 0 T)))
    (hp' : MemLp p' 2 (volume.restrict (Ioo 0 T)))
    (h : PolynomialWeakEquation K T R M g p q f₀)
    (h' : PolynomialWeakEquation K T R M g p' q f₀) :
    PolynomialWeakEquation K T R M g (p - p') 0 0 := by
  intro n φ η hη hηT
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  let w := derivativeWeight m₀ k none
  let P := WeightedJet.component (s := 0) (m₀ := m₀) (k := k) none
  obtain ⟨L, hL, he⟩ := exists_polynomial_test_memLp hK hk hs hγ hγ₁ hkin hw R M n φ η
    (WeightedJet.memLp_top_component hg)
  have hi {u : ℝ → WeightedJet 0 m₀ k} (hu : MemLp u 2 ν) :
      Integrable (fun t => L t (P (u t))) ν :=
    memLp_one_iff_integrable.mp ((ContinuousLinearMap.apply ℝ ℂ).memLp_of_bilin 1
      (WeightedJet.memLp_top_component hu) hL)
  have hs₁ := hi hp
  have hs₂ := hi hp'
  have hu (u : ℝ → WeightedJet 0 m₀ k) :
      (∫ t, L t (P (u t)) ∂ν) = ∫ t, frozenPhaseTestResidual K n φ η
        (fun r => (g r).component none) t ((u t).component none) +
          (η t : ℂ) * polynomialPhaseCorrection K R M n φ ((u t).component none) ∂ν :=
    integral_congr_ae (ae_of_all _ fun t => he t (P (u t)))
  have hsub : (∫ t, L t (P ((p - p') t)) ∂ν) =
      (∫ t, L t (P (p t)) ∂ν) - ∫ t, L t (P (p' t)) ∂ν := by
    rw [← integral_sub hs₁ hs₂]
    apply integral_congr_ae
    exact ae_of_all _ fun t => by
      change L t (P (p t - p' t)) = L t (P (p t)) - L t (P (p' t))
      rw [map_sub, map_sub]
  have hzero : (∫ t, L t (P ((p - p') t)) ∂ν) = 0 := by
    rw [hsub, hu p, hu p', h n φ η hη hηT, h' n φ η hη hηT, sub_self]
  rw [hu] at hzero
  obtain ⟨Q, hQ⟩ := exists_continuous_frozen_collisionMoment hK hk hs hγ hγ₁ hkin hw n φ
  have hQ₀ (t : ℝ) : collisionMoment K n φ (g t).perturbation
      ((0 : WeightedJet 0 m₀ k).perturbation) = 0 := by
    have he : Q (P (g t)) (P 0) = collisionMoment K n φ (g t).perturbation
        ((0 : WeightedJet 0 m₀ k).perturbation) := (hQ (P (g t)) (P 0)).2
    rw [← he, map_zero, map_zero]
  have h₀ : (0 : WeightedJet 0 m₀ k).moment n φ = 0 := by
    change phaseMomentCLM w n φ (P 0) = 0
    rw [map_zero, map_zero]
  simpa only [Pi.zero_apply, h₀, mul_zero, hQ₀, integral_zero, zero_add] using hzero

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The weak tests for (S1) pass through the viscosity and projection limit.
Each fixed spatial mode only needs to be retained eventually. -/
theorem polynomial_test_eq_of_viscous_weakTendsto {K : CollisionKernel 3}
    {s γ w T m₀ lam : ℝ} {B : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < w)
    (R : ℕ) (M : ℝ) (n : Modes) (φ : S) (η : 𝓢(ℝ, ℝ))
    {g : ℝ → PhaseL2 0 w} (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0)) (b : ℂ) :
    let ν := volume.restrict (Ioo 0 T)
    let L t u := frozenPhaseTestResidual K n φ η g t u +
      (η t : ℂ) * polynomialPhaseCorrection K R M n φ u
    let D := viscousPhaseTestResidual m₀ lam n φ η
    ∀ {f : ℕ → Lp (PhaseL2 0 w) 2 ν} {u : Lp (PhaseL2 0 w) 2 ν},
      WeakTendsto f u →
      (∀ᶠ j in atTop, (∫ t, L t (f j t) ∂ν) + (κ j : ℂ) * (∫ t, D t (f j t) ∂ν) = b) →
      (∫ t, L t (u t) ∂ν) = b := by
  intro ν L D f u hlim heq
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  exact inviscid_test_eq_of_integral_functionals
    (exists_L2_time_residual_functional_of_eq
      (exists_polynomial_test_memLp hK hk hs hγ hγ₁ hkin hw R M n φ η hg))
    (exists_L2_viscosity_functional m₀ lam n φ η) hκ hlim heq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The weak limit of the projected polynomial trials satisfies (S1)
with its original datum and fixed mixed source. -/
theorem polynomialWeakEquation_of_projected_weak_limit {K : CollisionKernel 3}
    {s γ k T lam : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (R : ℕ) (M : ℝ)
    (g u q : ℝ → WeightedJet 0 m₀ k) (f₀ : WeightedJet 0 m₀ k)
    (f : ℕ → ℝ → WeightedJet 0 m₀ k)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hf : ∀ j, MemLp (f j) 2 (volume.restrict (Ioo 0 T)))
    {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0)) :
    let fₚ j := (WeightedJet.memLp_top_component (hf j)).toLp _
    let uₚ := (WeightedJet.memLp_top_component hu).toLp _
    WeakTendsto fₚ uₚ →
    (∀ n : Modes, ∀ᶠ j in atTop,
      ∀ (φ : S) (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio T →
        let fⱼ (r : ℝ) := (f j r).component none
        let L t v := frozenPhaseTestResidual K n φ η (fun r => (g r).component none) t v +
          (η t : ℂ) * polynomialPhaseCorrection K R M n φ v
        let D := viscousPhaseTestResidual (m₀ : ℝ) lam n φ η
        (∫ t in Ioo 0 T, L t (fⱼ t)) + (κ j : ℂ) * (∫ t in Ioo 0 T, D t (fⱼ t)) =
          (η 0 : ℂ) * f₀.moment n φ + ∫ t in Ioo 0 T, (η t : ℂ) *
            collisionMoment K n φ (g t).perturbation (q t).perturbation) →
    PolynomialWeakEquation K T R M g u q f₀ := by
  intro fₚ uₚ hlim hTrials n φ η hη hηT
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  let w := derivativeWeight m₀ k none
  let L t v := frozenPhaseTestResidual K n φ η (fun r => (g r).component none) t v +
    (η t : ℂ) * polynomialPhaseCorrection K R M n φ v
  let D := viscousPhaseTestResidual (w := w) (m₀ : ℝ) lam n φ η
  let b := (η 0 : ℂ) * f₀.moment n φ + ∫ t in Ioo 0 T, (η t : ℂ) *
    collisionMoment K n φ (g t).perturbation (q t).perturbation
  have hApprox : ∀ᶠ j in atTop,
      (∫ t, L t (fₚ j t) ∂ν) + (κ j : ℂ) * (∫ t, D t (fₚ j t) ∂ν) = b := by
    filter_upwards [hTrials n] with j hj
    have hRep : (fₚ j : ℝ → PhaseL2 0 w) =ᵐ[ν] fun r => (f j r).component none :=
      (WeightedJet.memLp_top_component (hf j)).coeFn_toLp
    rw [integral_congr_ae (hRep.mono fun r hr => congrArg (L r) hr),
      integral_congr_ae (hRep.mono fun r hr => congrArg (D r) hr)]
    exact hj φ η hη hηT
  have htest := polynomial_test_eq_of_viscous_weakTendsto hK hk hs hγ hγ₁ hkin hw R M n φ η
    (m₀ := (m₀ : ℝ)) (lam := lam) (WeightedJet.memLp_top_component hg) hκ b hlim hApprox
  have hRep : (uₚ : ℝ → PhaseL2 0 w) =ᵐ[ν] fun r => (u r).component none :=
    (WeightedJet.memLp_top_component hu).coeFn_toLp
  exact (integral_congr_ae (hRep.mono fun r hr => (congrArg (L r) hr).symm)).trans htest

end KineticTheory.Boltzmann.AMSY
