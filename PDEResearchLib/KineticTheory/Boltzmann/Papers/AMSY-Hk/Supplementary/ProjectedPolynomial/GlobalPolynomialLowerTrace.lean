import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalPolynomialLowerTrace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialUniqueness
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
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialWeakForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.NonNegativity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.PhaseSignPivot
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

/-! # Recovering the lower-weight trace of the homogeneous polynomial equation -/

open Filter MeasureTheory Set PDEResLib
open scoped NNReal ENNReal SchwartzMap InnerProductSpace RealInnerProductSpace
  PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal

/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)

set_option maxHeartbeats 575000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Projecting the lower phase energy component into the pivot space recovers the real phase pivot
representative. -/
private theorem polynomialLower_phase_pivot {s γ w k : ℝ} {m₀ : ℝ≥0}
    (hs₀ : 0 ≤ s) (hγ : 0 ≤ γ)
    (hw : w ≤ derivativeWeight m₀ k none)
    (he : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (p : WeightedJet 0 m₀ k) (P : WeightedJet s m₀ (k + γ / 2))
    (hp : p.IsReal) (hP : P.IsReal) (hSame : p.SameTopCoeffs P) :
    let H := phaseSignGelfandBetween μ hs₀ (show w ≤ w + γ / 2 by linarith)
    let D := (realVelocityInclusion (s := s) le_rfl
      (show w + γ / 2 ≤ w + γ / 2 + 2 * s by linarith)).compLpL 2 μ
    H.ι (D (lowerPhaseEnergyComponent he P)) = lowerRealPhasePivot hw p := by
  intro H D
  have hwd : w ≤ w + γ / 2 := by linarith
  have hde : w + γ / 2 ≤ w + γ / 2 + 2 * s := by linarith
  change H.ι ((realVelocityInclusion (s := s) le_rfl hde).compLpL 2 μ
    (lowerPhaseEnergyComponent he P)) = _
  rw [lowerPhaseEnergyComponent_weight_comp hde he P hP]
  exact phaseSignGelfand_lowerPhaseEnergyComponent hs₀ hwd hw (hde.trans he) hp hP hSame

/-- `(star c * (-((a : ℂ) * z) - (b : ℂ) * (y + q) + (b : ℂ) * d)).re` equals `-(a * (star c *
z).re + b * ((star c * q).re - (-(star c * y).re) + (-(star c * d).re)))`. -/
private theorem lowerPolynomial_real_test (a b : ℝ) (c z y q d : ℂ) :
    (star c * (-((a : ℂ) * z) - (b : ℂ) * (y + q) + (b : ℂ) * d)).re =
      -(a * (star c * z).re + b * ((star c * q).re - (-(star c * y).re) +
        (-(star c * d).re))) := by
  have hm (r : ℝ) (x : ℂ) : (star c * ((r : ℂ) * x)).re = r * (star c * x).re := by
    rw [mul_left_comm, Complex.re_ofReal_mul]
  rw [mul_add, mul_sub, mul_neg, Complex.add_re, Complex.sub_re, Complex.neg_re, hm, hm, hm,
    mul_add, Complex.add_re]
  ring

set_option maxHeartbeats 825000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The lower polynomial physical test identifies the corrected moment residual with the pivot and
weak-form pairings. -/
private theorem polynomialLower_physical_test {K : CollisionKernel 3}
    {s γ w k M : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < w)
    (Q : RealWeightedCollisionForm K s γ w)
    (hd : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (hwk : w ≤ derivativeWeight m₀ k none) (hk₀ : 0 ≤ k - 2 * m₀)
    (htr : ∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k (some (.inl i))) (R : ℕ)
    (g p : WeightedJet 0 m₀ k) (P : WeightedJet s m₀ (k + γ / 2))
    (hg : g.IsReal) (hp : p.IsReal) (hP : P.IsReal) (hSame : p.SameTopCoeffs P)
    (n : Modes) (c : ℂ) (φ : 𝓢(Vel 3, ℝ)) (η : 𝓢(ℝ, ℝ)) (t : ℝ) :
    let H := phaseSignGelfandBetween μ hs₀ (show w ≤ w + γ / 2 by linarith)
    let D := (realVelocityInclusion (s := s) le_rfl
      (show w + γ / 2 ≤ w + γ / 2 + 2 * s by linarith)).compLpL 2 μ
    let J := lowerPhaseEnergyComponent (s := s) he
    let G := lowerBackgroundComponent (s := 0) hd
    let L := phaseTransport m₀ k w htr
    let C := integrateVelocityForm μ Q.pairing
    let W := C (G (g + maxwellianState 0 m₀ k)) (J P) - H.j (L p) +
      polynomialLowerCorrection hs₀ hγ Q hd he hwk hk₀ R M p
    let x := phaseEnergyTest s (w + γ / 2) n c φ
    let ψ := SchwartzMap.postcompCLM Complex.ofRealCLM
      (weightedSchwartzCLM w (weightedSchwartzCLM w φ))
    (star c * (frozenPhaseTestResidual K n ψ η (fun _ => g.component none) t (p.component none) +
      (η t : ℂ) * polynomialPhaseCorrection K R M n ψ (p.component none))).re =
      -(deriv η t * H.jι (D (J P)) x + η t * W x) := by
  intro H D J G L C W x ψ
  have hwd : w ≤ w + γ / 2 := by linarith
  have hpiv : H.ι (D (J P)) = lowerRealPhasePivot hwk p :=
    polynomialLower_phase_pivot hs₀ hγ hwk he p P hp hP hSame
  have htime : H.jι (D (J P)) x = (star c * p.moment n ψ).re :=
    (GelfandTriple.jι_apply H (D (J P)) x).trans
      ((congrArg (fun z : Lp (Lp ℝ 2 (volume : Measure (Vel 3))) 2 μ =>
        ⟪z, H.ι x⟫_ℝ) hpiv).trans
        (lowerRealPhasePivot_inner_test hs₀ hwd hwk p hp n c φ))
  let y := p.moment n (transportTest n ψ)
  let q := collisionMoment K n ψ g.density p.perturbation
  let d := polynomialPhaseCorrection K R M n ψ (p.component none)
  have hq : C (G (g + maxwellianState 0 m₀ k)) (J P) x = (star c * q).re :=
    frozen_lowerCollision_eq_test hK hk hs₀ hs hγ hγ₁ hkin hw Q hd he g p P hg hP hSame n c φ
  have hy : H.j (L p) x = -(star c * y).re :=
    phaseTransport_inner_test hs₀ hwd htr p hp n c φ
  have hcor : polynomialLowerCorrection hs₀ hγ Q hd he hwk hk₀ R M p x = -(star c * d).re :=
    polynomialLowerCorrection_eq_test hK hk hs₀ hs hγ hγ₁ hkin hw Q hd he hwk hk₀ R M p hp n c φ
  have hW : W x = (star c * q).re - (-(star c * y).re) + (-(star c * d).re) :=
    congrArg₂ (· + ·) (congrArg₂ (· - ·) hq hy) hcor
  change (star c * (-((deriv η t : ℝ) : ℂ) * p.moment n ψ -
    (η t : ℂ) * (y + q) + (η t : ℂ) * d)).re = _
  simp only [neg_mul]
  exact (lowerPolynomial_real_test (deriv η t) (η t) c (p.moment n ψ) y q d).trans
    (congrArg Neg.neg (congrArg₂ (· + ·)
      (congrArg (deriv η t * ·) htime.symm) (congrArg (η t * ·) hW.symm)))

/-- Assume `a` belongs to $L^2$ with respect to `ν`, `b` belongs to $L^2$ with respect to `ν`, `r`
is integrable with respect to `ν`, `(∫ t, r t ∂ν) = 0`, and `∀ᵐ t ∂ν, (star c * r t).re = -(deriv
η t * a t + η t * b t)`. Then `(∫ t, deriv η t * a t ∂ν) + (∫ t, η t * b t ∂ν)` vanishes. -/
private theorem integrate_homogeneous_phase_test {ν : Measure ℝ} [IsFiniteMeasure ν]
    {a b : ℝ → ℝ} {r : ℝ → ℂ} (η : 𝓢(ℝ, ℝ)) (c : ℂ)
    (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) (hr : Integrable r ν)
    (hzero : (∫ t, r t ∂ν) = 0)
    (htest : ∀ᵐ t ∂ν, (star c * r t).re = -(deriv η t * a t + η t * b t)) :
    (∫ t, deriv η t * a t ∂ν) + (∫ t, η t * b t ∂ν) = 0 := by
  have hη : MemLp η ⊤ ν :=
    memLp_top_of_bound η.continuous.aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 η) (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))
  let χ := SchwartzMap.derivCLM ℝ ℝ η
  have hη' : MemLp (deriv (η : ℝ → ℝ)) ⊤ ν :=
    (memLp_top_of_bound χ.continuous.aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 χ) (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ χ))).ae_eq
      (ae_of_all _ (SchwartzMap.derivCLM_apply ℝ η))
  have ha' : Integrable (fun t => deriv η t * a t) ν :=
    (ha.integrable (by norm_num)).mul_of_top_right hη'
  have hb' : Integrable (fun t => η t * b t) ν :=
    (hb.integrable (by norm_num)).mul_of_top_right hη
  have hz : (star c * ∫ t, r t ∂ν).re = 0 := by rw [hzero, mul_zero, Complex.zero_re]
  change Complex.reCLM (star c * ∫ t, r t ∂ν) = 0 at hz
  rw [← integral_const_mul, ← Complex.reCLM.integral_comp_comm (hr.const_mul (star c))] at hz
  have he := (integral_congr_ae htest).symm.trans hz
  rw [integral_neg, integral_add ha' hb'] at he
  exact neg_eq_zero.mp he

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 650000 in
/-- The homogeneous polynomial residual is integrable in time and has integral zero. -/
private theorem homogeneous_polynomial_residual_integral
    {K : CollisionKernel 3} {s γ k T M : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (R : ℕ)
    (g p : ℝ → WeightedJet 0 m₀ k)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) (hp : MemLp p 2 (volume.restrict (Ioo 0 T)))
    (hEq : PolynomialWeakEquation K T R M g p 0 0)
    (n : Modes) (φ : S) (η : 𝓢(ℝ, ℝ)) (hη : HasCompactSupport η) (hηT : tsupport η ⊆ Iio T) :
    let ν := volume.restrict (Ioo 0 T)
    let r (t : ℝ) := frozenPhaseTestResidual K n φ η (fun a => (g a).component none)
      t ((p t).component none) +
        (η t : ℂ) * polynomialPhaseCorrection K R M n φ ((p t).component none)
    Integrable r ν ∧ (∫ t, r t ∂ν) = 0 := by
  intro ν r
  obtain ⟨A, hA, hEqA⟩ := exists_polynomial_test_memLp hK hk hs hγ hγ₁ hkin hw R M n φ η
    (WeightedJet.memLp_top_component hg)
  have hAp : Integrable (fun t => A t ((p t).component none)) ν :=
    memLp_one_iff_integrable.mp ((ContinuousLinearMap.apply ℝ ℂ).memLp_of_bilin 1
      (WeightedJet.memLp_top_component hp) hA)
  have hr : Integrable r ν := hAp.congr (ae_of_all _ fun t => hEqA t ((p t).component none))
  refine ⟨hr, ?_⟩
  have h := hEq n φ η hη hηT
  change (∫ t, r t ∂ν) = _ at h
  let P := WeightedJet.component (s := 0) (m₀ := m₀) (k := k) none
  obtain ⟨Q, hQ⟩ := exists_continuous_frozen_collisionMoment hK hk hs hγ hγ₁ hkin hw n φ
  have hQ₀ (t : ℝ) : collisionMoment K n φ (g t).perturbation
      ((0 : WeightedJet 0 m₀ k).perturbation) = 0 := by
    have he : Q (P (g t)) (P 0) = collisionMoment K n φ (g t).perturbation
        ((0 : WeightedJet 0 m₀ k).perturbation) := (hQ (P (g t)) (P 0)).2
    rw [← he, map_zero, map_zero]
  have h₀ : (0 : WeightedJet 0 m₀ k).moment n φ = 0 := by
    change phaseMomentCLM _ n φ (P 0) = 0
    rw [map_zero, map_zero]
  simpa only [Pi.zero_apply, h₀, mul_zero, hQ₀, integral_zero, zero_add] using h

set_option maxHeartbeats 825000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The homogeneous polynomial weak equation has a lower-weight Gelfand
derivative with the (Q(p,\mu)) and cutoff corrections, and zero initial trace. -/
theorem polynomialLowerDifferenceMemW_of_weakEquation {K : CollisionKernel 3}
    {s γ w k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < w)
    (Q : RealWeightedCollisionForm K s γ w)
    (hd : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (hwk : w ≤ derivativeWeight m₀ k none) (hk₀ : 0 ≤ k - 2 * m₀)
    (htr : ∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k (some (.inl i))) (R : ℕ) (M : ℝ) :
    PolynomialLowerDifferenceMemW hs₀ hγ Q hd he hwk hk₀ htr R M := by
  intro T hT g p P ν H D J G L C U W hEq hg hp hP hR
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  have hU : MemLp U 2 ν := (D.comp J).comp_memLp' hP
  have hgM : MemLp (fun t => g t + maxwellianState 0 m₀ k) ⊤ ν := hg.add (memLp_const _)
  have hBg := G.comp_memLp' hgM
  have hHigher := J.comp_memLp' hP
  let E := Lp (WeightedBesselPotentialSpace.realSubmodule (Vel 3) 0 (w + γ / 2)) ⊤ μ
  let F := Lp (WeightedBesselPotentialSpace.realSubmodule (Vel 3) s (w + γ / 2 + 2 * s)) 2 μ
  let Y := StrongDual ℝ
    (Lp (WeightedBesselPotentialSpace.realSubmodule (Vel 3) s (w + γ / 2)) 2 μ)
  letI : NormedAddCommGroup E := Lp.instNormedAddCommGroup
  letI : NormedSpace ℝ E := Lp.instNormedSpace
  letI : NormedAddCommGroup F := Lp.instNormedAddCommGroup
  letI : NormedSpace ℝ F := Lp.instNormedSpace
  letI : NormedAddCommGroup Y := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ Y := ContinuousLinearMap.toNormedSpace
  let CQ : E →L[ℝ] F →L[ℝ] Y := C
  have hCollision := CQ.memLp_of_bilin 2 hBg hHigher
  have hTr := (H.j.comp L).comp_memLp' hp
  have hCorrection := (polynomialLowerCorrection hs₀ hγ Q hd he hwk hk₀ R M).comp_memLp' hp
  have hW : MemLp W 2 ν := by
    refine MemLp.ae_eq ?_ ((hCollision.sub hTr).add hCorrection)
    exact ae_of_all ν fun _ => rfl
  have hwd : w ≤ w + γ / 2 := by linarith
  have h₂ := hg.mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ from le_top)
  have hwu : 9 / 2 < derivativeWeight m₀ k none := hw.trans_le hwk
  have hMem : H.MemW 0 T 2 2 U W ∧ H.continuousRep 0 T U 0 = 0 := by
    refine phaseEnergy_memW_and_trace hs₀ hwd hT 0 hU hW ?_
    intro n c φ η hη hηT x
    let ψ := SchwartzMap.postcompCLM Complex.ofRealCLM
      (weightedSchwartzCLM w (weightedSchwartzCLM w φ))
    let r (t : ℝ) := frozenPhaseTestResidual K n ψ η (fun a => (g a).component none)
      t ((p t).component none) +
        (η t : ℂ) * polynomialPhaseCorrection K R M n ψ ((p t).component none)
    have hr : Integrable r ν ∧ (∫ t, r t ∂ν) = 0 :=
      homogeneous_polynomial_residual_integral hK hk hs hγ hγ₁ hkin hwu R g p h₂ hp
        hEq n ψ η hη hηT
    let ev := ContinuousLinearMap.apply ℝ ℝ x
    have hin : (∫ t, deriv η t * H.jι (U t) x ∂ν) + (∫ t, η t * W t x ∂ν) = 0 := by
      refine integrate_homogeneous_phase_test η c ((ev.comp H.jι).comp_memLp' hU)
        (ev.comp_memLp' hW) hr.1 hr.2 ?_
      filter_upwards [hR] with t ht
      exact polynomialLower_physical_test (M := M) hK hk hs₀ hs hγ hγ₁ hkin hw Q
        hd he hwk hk₀ htr R (g t) (p t) (P t) ht.1 ht.2.1 ht.2.2.1 ht.2.2.2 n c φ η t
    simpa only [map_zero, zero_apply, mul_zero] using hin
  refine ⟨hMem.1, hMem.2, ?_⟩
  filter_upwards [hR] with t ht
  exact polynomialLower_phase_pivot hs₀ hγ hwk he (p t) (P t) ht.2.1 ht.2.2.1 ht.2.2.2

end KineticTheory.Boltzmann.AMSY
